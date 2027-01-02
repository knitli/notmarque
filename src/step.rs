use crate::{Derivation, Lengths, Run};
use alloc::vec::Vec;
use core::{fmt, marker::PhantomData, ops::Range};

/// Byte offsets. Other units can use any caller-defined marker type.
pub enum Bytes {}

// Aeneas models this marker as a singleton without translating its function type.
struct UnitMarker<U>(PhantomData<fn() -> U>);

/// A version and its length in units of `U`.
pub struct Space<U = Bytes> {
    pub key: u64,
    pub len: u64,
    unit: PhantomData<UnitMarker<U>>,
}

impl<U> Space<U> {
    pub const fn new(key: u64, len: u64) -> Self {
        Self {
            key,
            len,
            unit: PhantomData,
        }
    }
}

impl<U> Copy for Space<U> {}
impl<U> Clone for Space<U> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<U> PartialEq for Space<U> {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.len == other.len
    }
}
impl<U> Eq for Space<U> {}
impl<U> fmt::Debug for Space<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Space")
            .field("key", &self.key)
            .field("len", &self.len)
            .finish()
    }
}

/// Producer keys. The caller controls key uniqueness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EventRef {
    pub step: u64,
    pub event: u64,
}

/// One logical operation. The claim applies only to the whole event.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub reference: EventRef,
    pub claim: Option<Derivation>,
    /// Nonempty range of indices in [`Step::fine`].
    pub records: Range<usize>,
}

/// A primitive with half-open ranges in the step's two spaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub run: Run,
    pub source: Range<u64>,
    pub target: Range<u64>,
    /// Index in [`Step::events`].
    pub event: usize,
    /// Width of changed output preceding this record, excluding keeps.
    pub changed_offset: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    EmptyEvent,
    Overflow,
    ExceedsSpace,
    LengthMismatch { expected: Lengths, actual: Lengths },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyEvent => f.write_str("event has no runs"),
            Self::Overflow => f.write_str("length overflow"),
            Self::ExceedsSpace => f.write_str("event exceeds the declared step lengths"),
            Self::LengthMismatch { expected, actual } => {
                write!(f, "expected {expected:?}, got {actual:?}")
            }
        }
    }
}
impl core::error::Error for BuildError {}

fn event_end(start: Lengths, delta: Lengths, limit: Lengths) -> Result<Lengths, BuildError> {
    match start.checked_add(delta) {
        None => Err(BuildError::Overflow),
        Some(end) if end.source > limit.source || end.target > limit.target => {
            Err(BuildError::ExceedsSpace)
        }
        Some(end) => Ok(end),
    }
}

/// Append whole events in order. A rejected event leaves the builder unchanged.
///
/// ```
/// use marque::{Builder, Space, Run};
/// let mut b: Builder = Builder::new(10, Space::new(1, 2), Space::new(2, 4));
/// b.push(21, Run::keep(2).unwrap()).unwrap();
/// b.insert_chunks(22, [1, 0, 1]).unwrap();
/// let step = b.finish().unwrap();
/// assert_eq!(step.fine()[1].target, 2..4);
/// assert_eq!(step.events()[1].records, 1..2);
/// ```
///
/// ```compile_fail
/// use marque::{Builder, Bytes, Space};
/// enum Utf16 {}
/// let _ = Builder::new(1, Space::<Bytes>::new(2, 2), Space::<Utf16>::new(3, 1));
/// ```
pub struct Builder<U = Bytes> {
    key: u64,
    source: Space<U>,
    target: Space<U>,
    records: Vec<Record>,
    events: Vec<Event>,
    changed: u64,
}

impl<U> Builder<U> {
    pub fn new(key: u64, source: Space<U>, target: Space<U>) -> Self {
        Self {
            key,
            source,
            target,
            records: Vec::new(),
            events: Vec::new(),
            changed: 0,
        }
    }

    fn declared(&self) -> Lengths {
        Lengths {
            source: self.source.len,
            target: self.target.len,
        }
    }

    pub fn lengths(&self) -> Lengths {
        if self.records.is_empty() {
            return Lengths::default();
        }
        let r = &self.records[self.records.len() - 1];
        Lengths {
            source: r.source.end,
            target: r.target.end,
        }
    }

    /// Record one primitive as its own event.
    pub fn push(&mut self, key: u64, run: Run) -> Result<(), BuildError> {
        self.group(key, run.lengths(), None, &[run])
    }

    /// Seal all chunks as one insertion. Zero chunks are inert. An event
    /// containing only zero chunks would be empty.
    pub fn insert_chunks(
        &mut self,
        key: u64,
        chunks: impl IntoIterator<Item = u64>,
    ) -> Result<(), BuildError> {
        let width = chunks
            .into_iter()
            .try_fold(0u64, u64::checked_add)
            .ok_or(BuildError::Overflow)?;
        self.push(key, Run::replace(0, width).ok_or(BuildError::EmptyEvent)?)
    }

    /// Append a structured operation covering exactly the declared widths.
    pub fn group(
        &mut self,
        key: u64,
        declared: Lengths,
        claim: Option<Derivation>,
        runs: &[Run],
    ) -> Result<(), BuildError> {
        self.group_with(key, declared, claim, runs, &Run::lengths)
    }

    fn group_with(
        &mut self,
        key: u64,
        declared: Lengths,
        claim: Option<Derivation>,
        runs: &[Run],
        widths: &impl Fn(Run) -> Lengths,
    ) -> Result<(), BuildError> {
        if runs.is_empty() {
            return Err(BuildError::EmptyEvent);
        }
        let mut actual = Lengths::default();
        for &r in runs {
            let Some(total) = actual.checked_add(widths(r)) else {
                return Err(BuildError::Overflow);
            };
            actual = total;
        }
        if actual != declared {
            return Err(BuildError::LengthMismatch {
                expected: declared,
                actual,
            });
        }
        let start = self.lengths();
        event_end(start, actual, self.declared())?;
        let first = self.records.len();
        // Every prefix fits the checked event ends. Changed output is a subset of target output.
        self.append_records(runs, start, widths);
        self.events.push(Event {
            reference: EventRef {
                step: self.key,
                event: key,
            },
            claim,
            records: first..self.records.len(),
        });
        Ok(())
    }

    fn append_records(
        &mut self,
        runs: &[Run],
        mut start: Lengths,
        widths: &impl Fn(Run) -> Lengths,
    ) {
        for &r in runs {
            let width = widths(r);
            let source = start.source..start.source + width.source;
            let target = start.target..start.target + width.target;
            start = Lengths {
                source: source.end,
                target: target.end,
            };
            self.records.push(Record {
                run: r,
                source,
                target,
                event: self.events.len(),
                changed_offset: self.changed,
            });
            if !matches!(r, Run::Keep(_)) {
                self.changed += width.target;
            }
        }
    }

    pub fn finish(self) -> Result<Step<U>, BuildError> {
        let expected = self.declared();
        let actual = self.lengths();
        if actual != expected {
            return Err(BuildError::LengthMismatch { expected, actual });
        }
        Ok(Step(self))
    }
}

/// Immutable, complete coverage of both declared spaces.
pub struct Step<U = Bytes>(Builder<U>);

impl<U> Step<U> {
    pub fn key(&self) -> u64 {
        self.0.key
    }
    pub fn source(&self) -> Space<U> {
        self.0.source
    }
    pub fn target(&self) -> Space<U> {
        self.0.target
    }
    /// Logical operations in producer order, including reused keys.
    pub fn events(&self) -> &[Event] {
        &self.0.events
    }
    /// One record per primitive, including adjacent changes at the same cut.
    pub fn fine(&self) -> &[Record] {
        &self.0.records
    }
    pub fn changed_len(&self) -> u64 {
        self.0.changed
    }
}
