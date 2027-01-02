use crate::{
    Bytes, CutSet, Evidence, HistoryError, Label, Link, OutOfBounds, Record, Space, Span,
    SpanError, Step, TraceDirection,
    span::{overlap, project},
    trace::regions,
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
    relations: Relations,
}

#[derive(Clone)]
struct Relations {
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
            relations: self.relations.clone(),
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

enum Pivot {
    Left(u64),
    Right(u64),
}

fn pivot(left: Closed, right: Closed) -> Pivot {
    if left.0 <= right.0 {
        Pivot::Left(left.1)
    } else {
        Pivot::Right(right.1)
    }
}

fn reached(start: u64, limit: u64) -> bool {
    start <= limit
}

fn indexed<A>(items: &[A], project: impl Fn(&A) -> Closed) -> Vec<(Closed, usize)> {
    let mut rows = Vec::with_capacity(items.len());
    let mut i = 0;
    while i < items.len() {
        rows.push((project(&items[i]), i));
        i += 1;
    }
    rows
}

fn pairs<A, B, T>(
    left: &[A],
    right: &[B],
    a: impl Fn(&A) -> Closed,
    b: impl Fn(&B) -> Closed,
    mut out: Vec<T>,
    join: impl Fn(&A, &B) -> Option<T>,
) -> Vec<T> {
    if left.is_empty() || right.is_empty() {
        return out;
    }
    let mut xs = indexed(left, a);
    let mut ys = indexed(right, b);
    xs.sort_unstable_by_key(|((start, _), _)| *start);
    ys.sort_unstable_by_key(|((start, _), _)| *start);
    traverse(&xs, &ys, &mut |x, y| {
        collect_pair(left, right, x, y, &join, &mut out)
    });
    out
}

fn collect_pair<A, B, T>(
    left: &[A],
    right: &[B],
    x: usize,
    y: usize,
    join: &impl Fn(&A, &B) -> Option<T>,
    out: &mut Vec<T>,
) {
    if let Some(value) = join(&left[x], &right[y]) {
        out.push(value);
    }
}

fn traverse(
    left: &[(Closed, usize)],
    right: &[(Closed, usize)],
    emit: &mut impl FnMut(usize, usize),
) {
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        let (a, x) = left[i];
        let (b, y) = right[j];
        let (rows, mut k, limit, from_left) = match pivot(a, b) {
            Pivot::Left(limit) => {
                i += 1;
                (right, j, limit, true)
            }
            Pivot::Right(limit) => {
                j += 1;
                (left, i, limit, false)
            }
        };
        while k < rows.len() {
            let ((start, _), other) = rows[k];
            if !reached(start, limit) {
                break;
            }
            if from_left {
                emit(x, other);
            } else {
                emit(other, y);
            }
            k += 1;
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
    fn push_record(
        blocks: &mut Vec<Self>,
        source: &Range<u64>,
        target: &Range<u64>,
        diagonal: bool,
        reverse: bool,
    ) {
        let (a, b) = crate::query::axes(source, target, reverse);
        if diagonal {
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

    fn point(i: u64, j: u64) -> Self {
        Self {
            from: (i, i),
            to: (j, j),
            diagonal: true,
        }
    }

    fn join(self, next: Self) -> Self {
        let common = common_cuts(self.to.0, self.to.1, next.from.0, next.from.1);
        Self {
            from: project(self.diagonal, self.to.0, self.from, common),
            to: project(next.diagonal, next.from.0, next.to, common),
            diagonal: self.diagonal && next.diagonal,
        }
    }

    fn compose(left: &[Self], right: &[Self]) -> Vec<Self> {
        let mut blocks = pairs(
            left,
            right,
            |x| x.to,
            |y| y.from,
            Vec::new(),
            |x, y| Some(x.join(*y)),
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
            .map(|b| project(b.diagonal, b.from.0, b.to, (cut, cut)))
            .collect();
        Ok(CutSet::from_intervals(output, ranges))
    }
}

impl AnonymousTerminal {
    fn carry_pair(&self, link: &Link, birth: bool) -> Self {
        let r = link.middle(birth);
        let (lo, hi) = common_cuts(self.query.start, self.query.end, r.start, r.end);
        Self {
            query: link.project(birth, &(lo..hi)),
            label: if birth {
                self.label.follow(link.label)
            } else {
                link.label.follow(self.label)
            },
        }
    }

    fn carry(existing: &[Self], middle: &[Self], links: &[Link], birth: bool) -> Vec<Self> {
        let mut out = pairs(
            middle,
            links,
            |t| cells(&t.query),
            |l| cells(l.middle(birth)),
            existing.to_vec(),
            |t, l| Some(t.carry_pair(l, birth)),
        );
        Self::normalize(&mut out);
        out
    }

    fn normalize(out: &mut Vec<Self>) {
        out.sort_unstable_by_key(|t| (t.label.bit(), t.query.start));
        let len = Self::compact(out);
        out.truncate(len);
    }

    fn compact(out: &mut [Self]) -> usize {
        if out.is_empty() {
            return 0;
        }
        let mut write = 0;
        let mut read = 1;
        while read < out.len() {
            let candidate = &out[read];
            let next = Self {
                query: candidate.query.start..candidate.query.end,
                label: candidate.label,
            };
            if !out[write].merge(&next) {
                write += 1;
                if write != read {
                    out[write] = next;
                }
            }
            read += 1;
        }
        write + 1
    }

    fn merge(&mut self, next: &Self) -> bool {
        if next.label != self.label || next.query.start > self.query.end {
            return false;
        }
        if next.query.end > self.query.end {
            self.query.end = next.query.end;
        }
        true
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

fn join_links(left: &[Link], right: &[Link]) -> Vec<Link> {
    let mut links = pairs(
        left,
        right,
        |x| cells(&x.target),
        |y| cells(&y.source),
        Vec::new(),
        Link::join,
    );
    Link::normalize(&mut links, false);
    links
}

impl Relations {
    fn from_records(records: &[Record]) -> Self {
        let mut out = Self::decode_records(records);
        out.forward.dedup();
        out.reverse.dedup();
        AnonymousTerminal::normalize(&mut out.born);
        AnonymousTerminal::normalize(&mut out.lost);
        out
    }

    fn decode_records(records: &[Record]) -> Self {
        if records.is_empty() {
            return Self::diagonal(0);
        }
        let mut out = Self {
            forward: Vec::new(),
            reverse: Vec::new(),
            links: Vec::new(),
            born: Vec::new(),
            lost: Vec::new(),
        };
        let mut i = 0;
        while i < records.len() {
            out.push_record(&records[i]);
            i += 1;
        }
        out
    }

    fn push_record(&mut self, r: &Record) {
        self.push_edit(
            r.source.start..r.source.end,
            r.target.start..r.target.end,
            r.run.diagonal(),
            r.run.evidence(),
        );
    }

    fn push_edit(&mut self, source: Range<u64>, target: Range<u64>, diagonal: bool, label: Label) {
        CutBlock::push_record(&mut self.forward, &source, &target, diagonal, false);
        CutBlock::push_record(&mut self.reverse, &source, &target, diagonal, true);
        if source.start == source.end {
            self.born.push(AnonymousTerminal {
                query: target,
                label,
            });
        } else if target.start == target.end {
            self.lost.push(AnonymousTerminal {
                query: source,
                label,
            });
        } else {
            self.links.push(Link {
                source,
                target,
                label,
            });
        }
    }

    fn diagonal(len: u64) -> Self {
        let bounds = (0, len);
        let cuts = vec![CutBlock {
            from: bounds,
            to: bounds,
            diagonal: true,
        }];
        let mut links = Vec::new();
        if len > 0 {
            links.push(Link {
                source: 0..len,
                target: 0..len,
                label: Label::IDENTITY,
            });
        }
        Self {
            forward: cuts.clone(),
            reverse: cuts,
            links,
            born: Vec::new(),
            lost: Vec::new(),
        }
    }
}

impl<U> Summary<U> {
    pub fn identity(space: Space<U>) -> Self {
        Self {
            source: space,
            target: space,
            relations: Relations::diagonal(space.len),
        }
    }

    pub(crate) fn step(step: &Step<U>) -> Self {
        Self {
            source: step.source(),
            target: step.target(),
            relations: Relations::from_records(step.fine()),
        }
    }

    pub fn source(&self) -> Space<U> {
        self.source
    }
    pub fn target(&self) -> Space<U> {
        self.target
    }

    /// Compose through one shared version, preserving all five relations.
    pub fn then(&self, next: &Self) -> Result<Self, HistoryError> {
        crate::history::check_space(self.target == next.source)?;
        Ok(self.compose(next))
    }

    pub(crate) fn compose(&self, next: &Self) -> Self {
        debug_assert_eq!(self.target, next.source);
        self.assemble(
            next,
            CutBlock::compose,
            join_links,
            AnonymousTerminal::carry,
        )
    }

    fn assemble(
        &self,
        next: &Self,
        cuts: impl Fn(&[CutBlock], &[CutBlock]) -> Vec<CutBlock>,
        join: impl Fn(&[Link], &[Link]) -> Vec<Link>,
        carry: impl Fn(
            &[AnonymousTerminal],
            &[AnonymousTerminal],
            &[Link],
            bool,
        ) -> Vec<AnonymousTerminal>,
    ) -> Self {
        let (left, right) = (&self.relations, &next.relations);
        Self {
            source: self.source,
            target: next.target,
            relations: Relations {
                links: join(&left.links, &right.links),
                forward: cuts(&left.forward, &right.forward),
                reverse: cuts(&right.reverse, &left.reverse),
                born: carry(&right.born, &left.born, &right.links, true),
                lost: carry(&left.lost, &right.lost, &left.links, false),
            },
        }
    }

    pub fn forward_cut(&self, i: u64) -> Result<CutSet<U>, OutOfBounds> {
        CutBlock::place(&self.relations.forward, i, self.source, self.target)
    }
    pub fn reverse_cut(&self, j: u64) -> Result<CutSet<U>, OutOfBounds> {
        CutBlock::place(&self.relations.reverse, j, self.target, self.source)
    }
    pub fn link(&self, i: u64, j: u64) -> Result<Evidence, OutOfBounds> {
        if i >= self.source.len || j >= self.target.len {
            return Err(OutOfBounds);
        }
        Ok(self
            .relations
            .links
            .iter()
            .filter(|l| l.contains(i, j))
            .map(|l| l.label)
            .collect())
    }
    pub fn born(&self, j: u64) -> Result<Evidence, OutOfBounds> {
        AnonymousTerminal::evidence(&self.relations.born, j, self.target.len)
    }
    pub fn lost(&self, i: u64) -> Result<Evidence, OutOfBounds> {
        AnonymousTerminal::evidence(&self.relations.lost, i, self.source.len)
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
            TraceDirection::Forward => (self.source, self.target, &self.relations.lost),
            TraceDirection::Reverse => (self.target, self.source, &self.relations.born),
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
            .relations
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalization_preserves_each_label_at_each_unit() {
        let known = Label::IDENTITY;
        let unknown = Label {
            derivation: crate::Derivation::Unknown,
            ..known
        };
        let t = |query, label| AnonymousTerminal { query, label };
        let entries = vec![
            t(3..5, known),
            t(1..3, known),
            t(1..2, known),
            t(4..7, known),
            t(2..6, unknown),
            t(8..9, known),
        ];
        let mut out = entries.clone();
        AnonymousTerminal::normalize(&mut out);
        assert_eq!(out, [t(1..7, known), t(8..9, known), t(2..6, unknown)]);
        for unit in 0..10 {
            assert_eq!(
                AnonymousTerminal::evidence(&out, unit, 10),
                AnonymousTerminal::evidence(&entries, unit, 10),
            );
        }
    }

    #[test]
    fn collecting_pairs_retains_existing_rows_and_skips_absent_joins() {
        let rows = [(0, 1), (1, 2)];
        let project = |r: &Closed| *r;
        let collect = |right: &[Closed]| {
            pairs(&rows, right, project, project, vec![9], |x, y| {
                (x == y).then_some(x.0)
            })
        };
        assert_eq!(collect(&[]), [9]);
        assert_eq!(collect(&rows), [9, 0, 1]);
    }

    fn check_pairs(left: &[Closed], right: &[Closed]) {
        let mut counts = vec![vec![0usize; right.len()]; left.len()];
        let xs: Vec<_> = left.iter().copied().enumerate().collect();
        let ys: Vec<_> = right.iter().copied().enumerate().collect();
        for (x, y) in pairs(
            &xs,
            &ys,
            |x| x.1,
            |y| y.1,
            Vec::new(),
            |x, y| Some((x.0, y.0)),
        ) {
            counts[x][y] += 1;
        }
        for (i, &(a, b)) in left.iter().enumerate() {
            for (j, &(c, d)) in right.iter().enumerate() {
                let overlap = a.max(c) <= b.min(d);
                assert_eq!(
                    counts[i][j],
                    usize::from(overlap),
                    "{i} × {j}: {a}..={b}, {c}..={d}"
                );
            }
        }
    }

    #[test]
    fn each_overlapping_pair_of_occurrences_is_emitted_once() {
        let max = u64::MAX;
        let xs = [(5, 7), (0, max), (1, 3), (5, 7), (5, 5), (max, max), (0, 0)];
        let ys = [(max - 1, max), (5, 5), (3, 5), (0, 0), (5, 5), (4, 4)];
        for i in 0..=xs.len() {
            for j in 0..=ys.len() {
                check_pairs(&xs[..i], &ys[..j]);
                check_pairs(&ys[..j], &xs[..i]);
            }
        }
    }
}
