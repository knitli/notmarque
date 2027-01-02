use crate::{
    Bytes, CutSet, Evidence, HistoryError, Label, Link, OutOfBounds, Run, Space, Span, SpanError,
    Step, TraceDirection, span::overlap, trace::regions,
};
use alloc::{vec, vec::Vec};
use core::{fmt, ops::Range};

/// Exact endpoint relations without step keys, event keys or metadata.
/// The number of blocks may exceed the number of original edits.
///
/// ```compile_fail
/// use marque::{History, Space};
/// let h: History = History::identity(Space::new(0, 0));
/// h.compact().steps();
/// ```
pub struct Summary<U = Bytes> {
    source: Space<U>,
    target: Space<U>,
    forward: Vec<CutBlock>,
    reverse: Vec<CutBlock>,
    links: Vec<Link>,
    born: Vec<AnonymousTerminal>,
    lost: Vec<AnonymousTerminal>,
}

impl<U> Clone for Summary<U> {
    fn clone(&self) -> Self {
        Self {
            source: self.source,
            target: self.target,
            forward: self.forward.clone(),
            reverse: self.reverse.clone(),
            links: self.links.clone(),
            born: self.born.clone(),
            lost: self.lost.clone(),
        }
    }
}

impl<U> fmt::Debug for Summary<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Summary")
            .field("source", &self.source)
            .field("target", &self.target)
            .finish_non_exhaustive()
    }
}

/// A range of queried units sharing a path label to a loss or from an introduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousTerminal {
    pub query: Range<u64>,
    pub label: Label,
}

/// A span answer after compaction. Forward terminals are losses, reverse terminals are origins.
/// Block boundaries can differ between equivalent summaries. Read the
/// labelled relation as a set, independent of how it was partitioned.
pub struct SummaryTrace<U = Bytes> {
    pub query: Span<U>,
    pub opposite: Space<U>,
    pub direction: TraceDirection,
    pub links: Vec<Link>,
    pub terminals: Vec<AnonymousTerminal>,
}

impl<U> fmt::Debug for SummaryTrace<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SummaryTrace")
            .field("query", &self.query)
            .field("opposite", &self.opposite)
            .field("direction", &self.direction)
            .field("links", &self.links)
            .field("terminals", &self.terminals)
            .finish()
    }
}

impl<U> SummaryTrace<U> {
    pub fn regions(&self) -> Vec<Range<u64>> {
        regions(&self.links, self.direction)
    }
}

// Both endpoints are inclusive so the last cut can be u64::MAX.
type Closed = (u64, u64);
fn cells(r: &Range<u64>) -> Closed {
    (r.start, r.end - 1)
}

// Emit every overlapping pair once, using the later start as the witness.
// Ties belong to the first pass. Ends need not be monotone.
fn pairs<A, B>(
    left: &[A],
    right: &[B],
    a: impl Fn(&A) -> Closed,
    b: impl Fn(&B) -> Closed,
    mut emit: impl FnMut(&A, &B),
) {
    if left.is_empty() || right.is_empty() {
        return;
    }
    let mut xs: Vec<_> = left.iter().map(|x| (a(x), x)).collect();
    let mut ys: Vec<_> = right.iter().map(|y| (b(y), y)).collect();
    xs.sort_unstable_by_key(|((start, _), _)| *start);
    ys.sort_unstable_by_key(|((start, _), _)| *start);
    for &((lo, hi), x) in &xs {
        let first = ys.partition_point(|((start, _), _)| *start < lo);
        for &((start, _), y) in &ys[first..] {
            if start > hi {
                break;
            }
            emit(x, y);
        }
    }
    for &((lo, hi), y) in &ys {
        let first = xs.partition_point(|((start, _), _)| *start <= lo);
        for &((start, _), x) in &xs[first..] {
            if start > hi {
                break;
            }
            emit(x, y);
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
struct CutBlock {
    from: Closed,
    to: Closed,
    diagonal: bool,
}

fn common_cuts(a: u64, b: u64, c: u64, d: u64) -> Closed {
    let lo = if a > c { a } else { c };
    let hi = if b < d { b } else { d };
    (lo, hi)
}

impl CutBlock {
    fn step<U>(step: &Step<U>, reverse: bool) -> Vec<Self> {
        let mut blocks = Vec::new();
        if step.fine().is_empty() {
            return vec![Self::point(0, 0)];
        }
        for r in step.fine() {
            let (a, b) = r.axes(reverse);
            if r.run.diagonal() {
                blocks.push(Self {
                    from: (a.start, a.end),
                    to: (b.start, b.end),
                    diagonal: true,
                });
            } else {
                blocks.push(Self::point(a.start, b.start));
                if a.end - a.start > 1 {
                    blocks.push(Self {
                        from: (a.start + 1, a.end - 1),
                        to: (b.start, b.end),
                        diagonal: false,
                    });
                }
                blocks.push(Self::point(a.end, b.end));
            }
        }
        blocks.dedup();
        blocks
    }

    fn point(i: u64, j: u64) -> Self {
        Self {
            from: (i, i),
            to: (j, j),
            diagonal: true,
        }
    }

    fn project(self, common: Closed, back: bool) -> Closed {
        let (a, b) = if back {
            (self.to, self.from)
        } else {
            (self.from, self.to)
        };
        if self.diagonal {
            (b.0 + (common.0 - a.0), b.0 + (common.1 - a.0))
        } else {
            b
        }
    }

    fn compose(left: &[Self], right: &[Self]) -> Vec<Self> {
        let mut blocks = Vec::new();
        pairs(
            left,
            right,
            |x| x.to,
            |y| y.from,
            |x, y| {
                let common = common_cuts(x.to.0, x.to.1, y.from.0, y.from.1);
                blocks.push(Self {
                    from: x.project(common, true),
                    to: y.project(common, false),
                    diagonal: x.diagonal && y.diagonal,
                });
            },
        );
        blocks.sort_unstable();
        blocks.dedup();
        blocks
    }

    fn place<U>(
        blocks: &[Self],
        cut: u64,
        input: Space<U>,
        output: Space<U>,
    ) -> Result<CutSet<U>, OutOfBounds> {
        if cut > input.len {
            return Err(OutOfBounds);
        }
        let ranges = blocks
            .iter()
            .filter(|b| b.from.0 <= cut && cut <= b.from.1)
            .map(|b| b.project((cut, cut), false))
            .collect();
        Ok(CutSet::from_intervals(output, ranges))
    }
}

impl AnonymousTerminal {
    fn carry(existing: &[Self], middle: &[Self], links: &[Link], birth: bool) -> Vec<Self> {
        let mut out = existing.to_vec();
        pairs(
            middle,
            links,
            |t| cells(&t.query),
            |l| cells(l.middle(birth)),
            |t, l| {
                let r = l.middle(birth);
                let common = t.query.start.max(r.start)..t.query.end.min(r.end);
                out.push(Self {
                    query: l.project(birth, &common),
                    label: if birth {
                        t.label.follow(l.label)
                    } else {
                        l.label.follow(t.label)
                    },
                });
            },
        );
        Self::normalize(&mut out);
        out
    }

    fn normalize(out: &mut Vec<Self>) {
        out.sort_unstable_by_key(|t| (t.label.bit(), t.query.start));
        out.dedup_by(|next, prev| {
            if next.label != prev.label || next.query.start > prev.query.end {
                return false;
            }
            prev.query.end = next.query.end.max(prev.query.end);
            true
        });
    }

    fn evidence(entries: &[Self], unit: u64, length: u64) -> Result<Evidence, OutOfBounds> {
        if unit >= length {
            return Err(OutOfBounds);
        }
        Ok(entries
            .iter()
            .filter(|t| t.query.contains(&unit))
            .map(|t| t.label)
            .collect())
    }
}

impl<U> Summary<U> {
    pub fn identity(space: Space<U>) -> Self {
        let bounds = (0, space.len);
        let cuts = vec![CutBlock {
            from: bounds,
            to: bounds,
            diagonal: true,
        }];
        let mut links = Vec::new();
        if space.len > 0 {
            links.push(Link {
                source: 0..space.len,
                target: 0..space.len,
                label: Label::IDENTITY,
            });
        }
        Self {
            source: space,
            target: space,
            forward: cuts.clone(),
            reverse: cuts,
            links,
            born: Vec::new(),
            lost: Vec::new(),
        }
    }

    pub(crate) fn step(step: &Step<U>) -> Self {
        let mut s = Self {
            source: step.source(),
            target: step.target(),
            forward: CutBlock::step(step, false),
            reverse: CutBlock::step(step, true),
            links: Vec::new(),
            born: Vec::new(),
            lost: Vec::new(),
        };
        for r in step.fine() {
            let label = r.run.evidence();
            match r.run {
                Run::Insert(_) => s.born.push(AnonymousTerminal {
                    query: r.target.clone(),
                    label,
                }),
                Run::Delete(_) => s.lost.push(AnonymousTerminal {
                    query: r.source.clone(),
                    label,
                }),
                _ => s.links.push(Link {
                    source: r.source.clone(),
                    target: r.target.clone(),
                    label,
                }),
            }
        }
        AnonymousTerminal::normalize(&mut s.born);
        AnonymousTerminal::normalize(&mut s.lost);
        s
    }

    pub fn source(&self) -> Space<U> {
        self.source
    }
    pub fn target(&self) -> Space<U> {
        self.target
    }

    /// Compose through one shared version, preserving all five relations.
    pub fn then(&self, next: &Self) -> Result<Self, HistoryError> {
        if self.target != next.source {
            return Err(HistoryError::IncompatibleSpace);
        }
        Ok(self.compose(next))
    }

    pub(crate) fn compose(&self, next: &Self) -> Self {
        debug_assert_eq!(self.target, next.source);
        let mut links = Vec::new();
        pairs(
            &self.links,
            &next.links,
            |x| cells(&x.target),
            |y| cells(&y.source),
            |x, y| links.extend(x.join(y)),
        );
        Link::normalize(&mut links, false);
        Self {
            source: self.source,
            target: next.target,
            forward: CutBlock::compose(&self.forward, &next.forward),
            reverse: CutBlock::compose(&next.reverse, &self.reverse),
            links,
            born: AnonymousTerminal::carry(&next.born, &self.born, &next.links, true),
            lost: AnonymousTerminal::carry(&self.lost, &next.lost, &self.links, false),
        }
    }

    pub fn forward_cut(&self, i: u64) -> Result<CutSet<U>, OutOfBounds> {
        CutBlock::place(&self.forward, i, self.source, self.target)
    }
    pub fn reverse_cut(&self, j: u64) -> Result<CutSet<U>, OutOfBounds> {
        CutBlock::place(&self.reverse, j, self.target, self.source)
    }
    pub fn link(&self, i: u64, j: u64) -> Result<Evidence, OutOfBounds> {
        if i >= self.source.len || j >= self.target.len {
            return Err(OutOfBounds);
        }
        Ok(self
            .links
            .iter()
            .filter(|l| l.contains(i, j))
            .map(|l| l.label)
            .collect())
    }
    pub fn born(&self, j: u64) -> Result<Evidence, OutOfBounds> {
        AnonymousTerminal::evidence(&self.born, j, self.target.len)
    }
    pub fn lost(&self, i: u64) -> Result<Evidence, OutOfBounds> {
        AnonymousTerminal::evidence(&self.lost, i, self.source.len)
    }
    pub fn forward_span(&self, span: Span<U>) -> Result<SummaryTrace<U>, SpanError> {
        self.trace(span, TraceDirection::Forward)
    }
    pub fn reverse_span(&self, span: Span<U>) -> Result<SummaryTrace<U>, SpanError> {
        self.trace(span, TraceDirection::Reverse)
    }
    fn trace(
        &self,
        query: Span<U>,
        direction: TraceDirection,
    ) -> Result<SummaryTrace<U>, SpanError> {
        let (input, opposite, ends) = match direction {
            TraceDirection::Forward => (self.source, self.target, &self.lost),
            TraceDirection::Reverse => (self.target, self.source, &self.born),
        };
        if query.space() != input {
            return Err(SpanError::WrongSpace);
        }
        let reverse = direction == TraceDirection::Reverse;
        let range = query.range();
        let mask = Link {
            source: range.clone(),
            target: range.clone(),
            label: Label::IDENTITY,
        };
        let mut links = self
            .links
            .iter()
            .filter_map(|l| if reverse { l.join(&mask) } else { mask.join(l) })
            .collect();
        Link::normalize(&mut links, reverse);
        let terminals = ends
            .iter()
            .filter_map(|t| {
                let (lo, hi) = overlap(range.start, range.end, t.query.start, t.query.end)?;
                Some(AnonymousTerminal {
                    query: lo..hi,
                    label: t.label,
                })
            })
            .collect();
        Ok(SummaryTrace {
            query,
            opposite,
            direction,
            links,
            terminals,
        })
    }
}
