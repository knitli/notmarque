use crate::{Bytes, EventRef, Label, Record, Run, Space, Step};
use core::{fmt, ops::Range};

/// A validated half-open range in one version.
pub struct Span<U = Bytes> {
    space: Space<U>,
    range: Range<u64>,
}

impl<U> Span<U> {
    pub fn space(&self) -> Space<U> {
        self.space
    }
    pub fn range(&self) -> Range<u64> {
        self.range.clone()
    }
}

impl<U> fmt::Debug for Span<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Span")
            .field("space", &self.space)
            .field("range", &self.range)
            .finish()
    }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum SpanError {
    Reversed,
    OutOfBounds,
    WrongSpace,
}

impl fmt::Display for SpanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Reversed => "span ends before it starts",
            Self::OutOfBounds => "span exceeds its space",
            Self::WrongSpace => "span version or length differs from the queried endpoint",
        })
    }
}
impl core::error::Error for SpanError {}

impl<U> Space<U> {
    pub fn span(self, range: Range<u64>) -> Result<Span<U>, SpanError> {
        if range.start > range.end {
            return Err(SpanError::Reversed);
        }
        if range.end > self.len {
            return Err(SpanError::OutOfBounds);
        }
        Ok(Span { space: self, range })
    }
}

/// One nonempty restriction of a fine record, always in the original step orientation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fragment {
    pub event: EventRef,
    /// Index in the complete fine stream, unique even when keys repeat.
    pub record: usize,
    /// Zero-based index within the event.
    pub primitive: usize,
    pub correspondence: Correspondence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Correspondence {
    /// Opaque links pair every source unit with every target unit.
    /// Copied and aligned links pair equal offsets within the two ranges.
    Link {
        source: Range<u64>,
        target: Range<u64>,
        label: Label,
    },
    /// Each local offset names a distinct origin in this insertion.
    Introduction {
        target: Range<u64>,
        local: Range<u64>,
    },
    /// Each local offset names a distinct endpoint in this deletion.
    Loss {
        source: Range<u64>,
        local: Range<u64>,
    },
}

pub(crate) fn overlap(start: u64, end: u64, lo: u64, hi: u64) -> Option<(u64, u64)> {
    let left = if lo > start { lo } else { start };
    let right = if hi < end { hi } else { end };
    if left < right {
        Some((left, right))
    } else {
        None
    }
}

pub(crate) fn project(
    diagonal: bool,
    input_start: u64,
    output: (u64, u64),
    common: (u64, u64),
) -> (u64, u64) {
    if diagonal {
        (
            output.0 + (common.0 - input_start),
            output.0 + (common.1 - input_start),
        )
    } else {
        output
    }
}

impl Record {
    fn restrict(&self, query: &Range<u64>, reverse: bool) -> Option<Correspondence> {
        let side = self.axes(reverse).0;
        let (left, right) = overlap(side.start, side.end, query.start, query.end)?;
        let (lo, hi) = (left - side.start, right - side.start);
        let clip = |start: u64| start + lo..start + hi;
        let source = || clip(self.source.start);
        let target = || clip(self.target.start);
        use Correspondence::*;
        Some(match self.run {
            Run::Insert(_) => Introduction {
                target: target(),
                local: lo..hi,
            },
            Run::Delete(_) => Loss {
                source: source(),
                local: lo..hi,
            },
            Run::Keep(_) | Run::Aligned(..) => Link {
                source: source(),
                target: target(),
                label: self.run.evidence(),
            },
            Run::Replace(..) => Link {
                source: if reverse {
                    self.source.clone()
                } else {
                    source()
                },
                target: if reverse {
                    target()
                } else {
                    self.target.clone()
                },
                label: self.run.evidence(),
            },
        })
    }
}

impl<U> Step<U> {
    /// Trace source content into its surviving links and explicit deletions.
    pub fn forward_span(
        &self,
        span: Span<U>,
    ) -> Result<impl Iterator<Item = Fragment> + '_, SpanError> {
        self.trace(span, false)
    }

    /// Trace target content to its sources and explicit insertions.
    pub fn reverse_span(
        &self,
        span: Span<U>,
    ) -> Result<impl Iterator<Item = Fragment> + '_, SpanError> {
        self.trace(span, true)
    }

    fn trace(
        &self,
        span: Span<U>,
        reverse: bool,
    ) -> Result<impl Iterator<Item = Fragment> + '_, SpanError> {
        let (expected, _) = self.spaces(reverse);
        if span.space != expected {
            return Err(SpanError::WrongSpace);
        }
        Ok(self.fragments(span.range, reverse))
    }

    pub(crate) fn fragments(
        &self,
        query: Range<u64>,
        reverse: bool,
    ) -> impl Iterator<Item = Fragment> + '_ {
        let first = self
            .fine()
            .partition_point(|r| r.axes(reverse).0.end <= query.start);
        self.fine()[first..]
            .iter()
            .enumerate()
            .take_while(move |(_, r)| r.axes(reverse).0.start < query.end)
            .filter_map(move |(offset, r)| {
                let correspondence = r.restrict(&query, reverse)?;
                let event = &self.events()[r.event];
                let record = first + offset;
                Some(Fragment {
                    event: event.reference,
                    record,
                    primitive: record - event.records.start,
                    correspondence,
                })
            })
    }
}
