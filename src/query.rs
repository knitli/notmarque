use crate::{Bytes, Label, OutOfBounds, Record, Run, Space, Step};
use alloc::vec::Vec;
use core::{
    fmt,
    ops::{Range, RangeInclusive},
};

/// All placements of one valid cut, in sorted, disjoint inclusive ranges.
pub struct CutSet<U = Bytes> {
    space: Space<U>,
    ranges: Vec<RangeInclusive<u64>>,
}

impl<U> fmt::Debug for CutSet<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CutSet")
            .field("space", &self.space)
            .field("ranges", &self.ranges)
            .finish()
    }
}

impl<U> CutSet<U> {
    pub fn space(&self) -> Space<U> {
        self.space
    }
    pub fn ranges(&self) -> &[RangeInclusive<u64>] {
        &self.ranges
    }
    pub fn earliest(&self) -> u64 {
        *self.ranges[0].start()
    }
    pub fn latest(&self) -> u64 {
        *self.ranges[self.ranges.len() - 1].end()
    }
    pub fn unique(&self) -> Option<u64> {
        (self.earliest() == self.latest()).then(|| self.earliest())
    }
    pub fn contains(&self, cut: u64) -> Result<bool, OutOfBounds> {
        if cut > self.space.len {
            return Err(OutOfBounds);
        }
        let index = self.ranges.partition_point(|r| *r.end() < cut);
        Ok(self.ranges.get(index).is_some_and(|r| r.contains(&cut)))
    }

    fn append(&mut self, lo: u64, hi: u64) {
        if let Some(last) = self.ranges.last_mut()
            && lo.saturating_sub(*last.end()) <= 1
        {
            *last = *last.start()..=hi;
        } else {
            self.ranges.push(lo..=hi);
        }
    }
}

/// A maximal stretch of consecutive changes or keeps. See [Step::fine] for evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Coarse {
    /// Range of indices in the original fine stream.
    pub records: Range<usize>,
    pub changed: bool,
    pub source: Range<u64>,
    pub target: Range<u64>,
    pub changed_offset: u64,
}

impl Record {
    pub fn changed(&self) -> bool {
        !matches!(self.run, Run::Keep(_))
    }
    fn axes(&self, reverse: bool) -> (&Range<u64>, &Range<u64>) {
        if reverse {
            (&self.target, &self.source)
        } else {
            (&self.source, &self.target)
        }
    }
}

enum Placement {
    At(u64),
    Ends,
    Full,
}

fn placement(old: u64, new: u64, diagonal: bool, i: u64) -> Placement {
    if old == 0 {
        Placement::Ends
    } else if i == 0 {
        Placement::At(0)
    } else if i == old {
        Placement::At(new)
    } else if diagonal {
        Placement::At(i)
    } else {
        Placement::Full
    }
}

impl<U> Step<U> {
    pub fn fine_changes(&self) -> impl Iterator<Item = &Record> {
        self.fine().iter().filter(|r| r.changed())
    }

    pub fn coarse(&self) -> impl Iterator<Item = Coarse> + '_ {
        let mut index = 0;
        self.fine()
            .chunk_by(|a, b| a.changed() == b.changed())
            .map(move |chunk| {
                let start = index;
                index += chunk.len();
                let first = &chunk[0];
                let last = &chunk[chunk.len() - 1];
                Coarse {
                    records: start..index,
                    changed: first.changed(),
                    source: first.source.start..last.source.end,
                    target: first.target.start..last.target.end,
                    changed_offset: first.changed_offset,
                }
            })
    }

    pub fn coarse_changes(&self) -> impl Iterator<Item = Coarse> + '_ {
        self.coarse().filter(|c| c.changed)
    }

    /// Query structural evidence for two units. An endpoint is only valid as a cut.
    pub fn link(&self, i: u64, j: u64) -> Result<Option<Label>, OutOfBounds> {
        if i >= self.source().len || j >= self.target().len {
            return Err(OutOfBounds);
        }
        let r = &self.fine()[self.fine().partition_point(|r| r.source.end <= i)];
        if !r.target.contains(&j) {
            return Ok(None);
        }
        r.run.link(i - r.source.start, j - r.target.start)
    }

    /// Place a source cut, including both sides of every incident insertion.
    pub fn forward_cut(&self, i: u64) -> Result<CutSet<U>, OutOfBounds> {
        self.place(i, false)
    }
    /// Place a target cut by applying the rules with the axes exchanged.
    pub fn reverse_cut(&self, j: u64) -> Result<CutSet<U>, OutOfBounds> {
        self.place(j, true)
    }

    fn spaces(&self, reverse: bool) -> (Space<U>, Space<U>) {
        if reverse {
            (self.target(), self.source())
        } else {
            (self.source(), self.target())
        }
    }

    fn place(&self, i: u64, reverse: bool) -> Result<CutSet<U>, OutOfBounds> {
        let (input, space) = self.spaces(reverse);
        if i > input.len {
            return Err(OutOfBounds);
        }
        let mut result = CutSet {
            space,
            ranges: Vec::new(),
        };
        let records = self.fine();
        if records.is_empty() {
            result.append(0, 0);
        }
        let first = records.partition_point(|r| r.axes(reverse).0.end < i);
        for r in &records[first..] {
            let (a, b) = r.axes(reverse);
            if i < a.start {
                break;
            }
            let diagonal = matches!(r.run, Run::Keep(_) | Run::Aligned(..));
            match placement(a.end - a.start, b.end - b.start, diagonal, i - a.start) {
                Placement::At(offset) => {
                    let cut = b.start + offset;
                    result.append(cut, cut);
                }
                Placement::Ends => {
                    result.append(b.start, b.start);
                    result.append(b.end, b.end);
                }
                Placement::Full => result.append(b.start, b.end),
            }
        }
        Ok(result)
    }

    /// ICU fine policy. Pass insertions before lookup, and map every changed
    /// interior to the end, even if the producer supplied alignment.
    pub fn icu_forward_index(&self, i: u64) -> Result<u64, OutOfBounds> {
        self.icu_index(i, false)
    }
    /// ICU fine policy with source and target exchanged.
    pub fn icu_reverse_index(&self, j: u64) -> Result<u64, OutOfBounds> {
        self.icu_index(j, true)
    }

    fn icu_index(&self, i: u64, reverse: bool) -> Result<u64, OutOfBounds> {
        let (input, output) = self.spaces(reverse);
        if i > input.len {
            return Err(OutOfBounds);
        }
        if i == input.len {
            return Ok(output.len);
        }
        let records = self.fine();
        let r = &records[records.partition_point(|r| r.axes(reverse).0.end <= i)];
        let (a, b) = r.axes(reverse);
        if r.changed() && i > a.start {
            Ok(b.end)
        } else {
            Ok(b.start + (i - a.start))
        }
    }
}
