use crate::{Bytes, Space, Step, Summary};
use alloc::collections::{BTreeMap, VecDeque};
#[cfg(not(target_has_atomic = "ptr"))]
pub(crate) use alloc::rc::Rc as Shared;
#[cfg(target_has_atomic = "ptr")]
pub(crate) use alloc::sync::Arc as Shared;
use core::{fmt, ops::Range};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HistoryError {
    IncompatibleSpace,
    StageOverflow,
    Reversed,
    OutOfBounds,
}

impl fmt::Display for HistoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::IncompatibleSpace => "intermediate version or length differs",
            Self::StageOverflow => "too many stage occurrences",
            Self::Reversed => "stage range is reversed",
            Self::OutOfBounds => "stage lies outside the history",
        })
    }
}
impl core::error::Error for HistoryError {}

pub(crate) fn check_space<U>(target: Space<U>, source: Space<U>) -> Result<(), HistoryError> {
    if target == source {
        Ok(())
    } else {
        Err(HistoryError::IncompatibleSpace)
    }
}

fn check_join<U>(
    target: Space<U>,
    source: Space<U>,
    left: usize,
    right: usize,
) -> Result<(), HistoryError> {
    check_space(target, source)?;
    match left.checked_add(right) {
        Some(_) => Ok(()),
        None => Err(HistoryError::StageOverflow),
    }
}

/// An immutable ordered tree of step occurrences. Cloning shares the tree.
/// Concatenation and slicing copy only paths along the joined or split edges.
pub struct History<U = Bytes>(Shared<Node<U>>);

enum Node<U> {
    Empty(Space<U>),
    Leaf(Step<U>),
    Pair {
        left: History<U>,
        right: History<U>,
        len: usize,
        height: u8,
    },
}

impl<U> Clone for History<U> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<U> fmt::Debug for History<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("History")
            .field("source", &self.source())
            .field("target", &self.target())
            .field("len", &self.len())
            .finish()
    }
}

impl<U> From<Step<U>> for History<U> {
    /// Even a step covering two empty versions is one real stage.
    fn from(step: Step<U>) -> Self {
        Self(Shared::new(Node::Leaf(step)))
    }
}

impl<U> History<U> {
    /// Zero steps at a named version.
    pub fn identity(space: Space<U>) -> Self {
        Self(Shared::new(Node::Empty(space)))
    }

    pub fn len(&self) -> usize {
        match self.0.as_ref() {
            Node::Empty(_) => 0,
            Node::Leaf(_) => 1,
            Node::Pair { len, .. } => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn source(&self) -> Space<U> {
        match self.0.as_ref() {
            Node::Empty(s) => *s,
            Node::Leaf(s) => s.source(),
            Node::Pair { left, .. } => left.source(),
        }
    }

    pub fn target(&self) -> Space<U> {
        match self.0.as_ref() {
            Node::Empty(s) => *s,
            Node::Leaf(s) => s.target(),
            Node::Pair { right, .. } => right.target(),
        }
    }

    /// Traverse every occurrence, including repeated uses of the same subtree.
    pub fn steps(&self) -> impl DoubleEndedIterator<Item = &Step<U>> + ExactSizeIterator {
        let mut pending = VecDeque::new();
        if !self.is_empty() {
            pending.push_back(self);
        }
        Steps {
            pending,
            remaining: self.len(),
        }
    }

    // The root keeps every node alive for this traversal. Only shared nodes
    // can appear along multiple branches, including non-sibling branches.
    fn fold<T: Clone>(
        &self,
        memo: &mut BTreeMap<*const Node<U>, T>,
        empty: fn(Space<U>) -> T,
        leaf: &mut impl FnMut(&Step<U>) -> T,
        join: fn(&T, &T) -> T,
    ) -> T {
        let key = (Shared::strong_count(&self.0) > 1).then_some(Shared::as_ptr(&self.0));
        let (_, result) = fold_cached(
            memo,
            key,
            |memo, key| memo.get(key).cloned(),
            {
                #[inline(always)]
                |memo, key, value| {
                    memo.insert(key, value);
                    memo
                }
            },
            {
                #[inline(always)]
                |memo| {
                    let result = match self.0.as_ref() {
                        Node::Empty(s) => empty(*s),
                        Node::Leaf(step) => leaf(step),
                        Node::Pair { left, right, .. } => join(
                            &left.fold(memo, empty, leaf, join),
                            &right.fold(memo, empty, leaf, join),
                        ),
                    };
                    (memo, result)
                }
            },
        );
        result
    }

    pub(crate) fn visit_keys(&self, visit: &mut impl FnMut(crate::EventRef)) {
        self.fold(
            &mut BTreeMap::new(),
            |_| (),
            &mut |step| {
                for event in step.events() {
                    visit(event.reference);
                }
            },
            |_, _| (),
        )
    }

    /// Materialize the five endpoint relations. Drop the original history
    /// separately when its steps are no longer needed.
    pub fn compact(&self) -> Summary<U> {
        self.fold(
            &mut BTreeMap::new(),
            Summary::identity,
            &mut Summary::step,
            Summary::compose,
        )
    }

    /// Check both intermediate endpoints before eliminating identities.
    pub fn then(&self, next: &Self) -> Result<Self, HistoryError> {
        check_join(self.target(), next.source(), self.len(), next.len())?;
        if self.is_empty() {
            return Ok(next.clone());
        }
        if next.is_empty() {
            return Ok(self.clone());
        }
        Ok(Self::join(self, next))
    }

    /// Retain the stages in a half-open index range. Equal bounds give the
    /// identity at that exact version, including the final endpoint.
    pub fn between(&self, range: Range<usize>) -> Result<Self, HistoryError> {
        if range.start > range.end {
            return Err(HistoryError::Reversed);
        }
        if range.end > self.len() {
            return Err(HistoryError::OutOfBounds);
        }
        Ok(self.slice(range.start, range.end))
    }

    fn slice(&self, lo: usize, hi: usize) -> Self {
        if lo == 0 && hi == self.len() {
            return self.clone();
        }
        if hi == 0 {
            return Self::identity(self.source());
        }
        if lo == self.len() {
            return Self::identity(self.target());
        }
        let (left, right) = self.children();
        let mid = left.len();
        if hi <= mid {
            left.slice(lo, hi)
        } else if lo >= mid {
            right.slice(lo - mid, hi - mid)
        } else {
            Self::join(&left.slice(lo, mid), &right.slice(0, hi - mid))
        }
    }

    fn height(&self) -> u8 {
        match self.0.as_ref() {
            Node::Empty(_) => 0,
            Node::Leaf(_) => 1,
            Node::Pair { height, .. } => *height,
        }
    }

    fn children(&self) -> (&Self, &Self) {
        let Node::Pair { left, right, .. } = self.0.as_ref() else {
            unreachable!("an internal node must have two children")
        };
        (left, right)
    }

    // AVL height is bounded by the stage count's bit width times two.
    // Every subtree fits the count checked in then or the original slice.
    fn pair(left: &Self, right: &Self) -> Self {
        debug_assert!(left.height().abs_diff(right.height()) <= 1);
        Self(Shared::new(Node::Pair {
            left: left.clone(),
            right: right.clone(),
            len: left.len() + right.len(),
            height: 1 + left.height().max(right.height()),
        }))
    }

    fn join(left: &Self, right: &Self) -> Self {
        if left.height() > right.height() + 1 {
            let (a, b) = left.children();
            Self::balance(a, &Self::join(b, right))
        } else if right.height() > left.height() + 1 {
            let (a, b) = right.children();
            Self::balance(&Self::join(left, a), b)
        } else {
            Self::pair(left, right)
        }
    }

    // Joining a spine can increase a child's height by at most one.
    fn balance(left: &Self, right: &Self) -> Self {
        if left.height() > right.height() + 1 {
            let (a, b) = left.children();
            if a.height() >= b.height() {
                return Self::pair(a, &Self::pair(b, right));
            }
            let (x, y) = b.children();
            Self::pair(&Self::pair(a, x), &Self::pair(y, right))
        } else if right.height() > left.height() + 1 {
            let (a, b) = right.children();
            if b.height() >= a.height() {
                return Self::pair(&Self::pair(left, a), b);
            }
            let (x, y) = a.children();
            Self::pair(&Self::pair(left, x), &Self::pair(y, b))
        } else {
            Self::pair(left, right)
        }
    }
}

// Aeneas can track writes to the memo when callbacks pass its borrow by value.
#[inline]
fn fold_cached<M, K, T: Clone>(
    memo: M,
    key: Option<K>,
    lookup: impl FnOnce(&M, &K) -> Option<T>,
    insert: impl FnOnce(M, K, T) -> M,
    fold: impl FnOnce(M) -> (M, T),
) -> (M, T) {
    let Some(key) = key else {
        return fold(memo);
    };
    if let Some(value) = lookup(&memo, &key) {
        return (memo, value);
    }
    let (memo, value) = fold(memo);
    (insert(memo, key, value.clone()), value)
}

struct Steps<'a, U> {
    pending: VecDeque<&'a History<U>>,
    remaining: usize,
}

impl<'a, U> Steps<'a, U> {
    fn take_leaf(&mut self, reverse: bool) -> Option<&'a Step<U>> {
        loop {
            let tree = if reverse {
                self.pending.pop_back()
            } else {
                self.pending.pop_front()
            }?;
            match tree.0.as_ref() {
                Node::Empty(_) => continue,
                Node::Leaf(step) => {
                    self.remaining -= 1;
                    return Some(step);
                }
                Node::Pair { left, right, .. } => {
                    if reverse {
                        self.pending.push_back(left);
                        self.pending.push_back(right);
                    } else {
                        self.pending.push_front(right);
                        self.pending.push_front(left);
                    }
                }
            }
        }
    }
}

impl<'a, U> Iterator for Steps<'a, U> {
    type Item = &'a Step<U>;
    fn next(&mut self) -> Option<Self::Item> {
        self.take_leaf(false)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}
impl<U> DoubleEndedIterator for Steps<'_, U> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.take_leaf(true)
    }
}
impl<U> ExactSizeIterator for Steps<'_, U> {}
