use crate::{
    Alignment, Bytes, Correspondence, EventRef, Evidence, Fragment, History, Label, OutOfBounds,
    Space, Span, SpanError,
    span::{overlap, project},
};
use alloc::vec::Vec;
use core::{fmt, ops::Range};

/// One labelled part of the endpoint relation. Opaque labels pair every unit
/// in the two ranges. Other labels pair units at equal relative offsets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Link {
    pub source: Range<u64>,
    pub target: Range<u64>,
    pub label: Label,
}

impl Link {
    pub fn contains(&self, i: u64, j: u64) -> bool {
        self.source.contains(&i)
            && self.target.contains(&j)
            && (self.label.alignment == Alignment::Opaque
                || i - self.source.start == j - self.target.start)
    }

    pub(crate) fn project(&self, reverse: bool, common: &Range<u64>) -> Range<u64> {
        let input = self.middle(reverse);
        let output = self.middle(!reverse);
        let (start, end) = project(
            !matches!(self.label.alignment, Alignment::Opaque),
            input.start,
            (output.start, output.end),
            (common.start, common.end),
        );
        start..end
    }

    pub(crate) fn join(&self, next: &Self) -> Option<Self> {
        match overlap(
            self.target.start,
            self.target.end,
            next.source.start,
            next.source.end,
        ) {
            None => None,
            Some((lo, hi)) => {
                let common = lo..hi;
                Some(Self {
                    source: self.project(false, &common),
                    target: next.project(true, &common),
                    label: self.label.follow(next.label),
                })
            }
        }
    }

    pub(crate) fn middle(&self, reverse: bool) -> &Range<u64> {
        if reverse { &self.source } else { &self.target }
    }

    pub(crate) fn normalize(links: &mut Vec<Self>, reverse: bool) {
        links.sort_unstable_by_key(|p| {
            let a = p.middle(reverse);
            let b = p.middle(!reverse);
            (a.start, a.end, b.start, b.end, p.label.bit())
        });
        links.dedup();
    }
}

/// A reached primitive in its original stage coordinates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Visit {
    pub occurrence: usize,
    pub fragment: Fragment,
}

/// A deletion in a forward trace or an insertion in a reverse trace.
/// The label pairs query units with primitive-local offsets as in [Link].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Terminal {
    pub occurrence: usize,
    pub event: EventRef,
    pub record: usize,
    pub primitive: usize,
    pub query: Range<u64>,
    pub local: Range<u64>,
    pub label: Label,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceDirection {
    Forward,
    Reverse,
}

/// Original source-to-target links and paths ending at a reported edit.
/// Visits are grouped in traversal order. Their occurrence numbers always
/// count from the beginning of the queried history.
pub struct Trace<U = Bytes> {
    pub query: Span<U>,
    pub opposite: Space<U>,
    pub direction: TraceDirection,
    pub links: Vec<Link>,
    pub terminals: Vec<Terminal>,
    pub visits: Vec<Visit>,
}

impl<U> fmt::Debug for Trace<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Trace")
            .field("query", &self.query)
            .field("opposite", &self.opposite)
            .field("direction", &self.direction)
            .field("links", &self.links)
            .field("terminals", &self.terminals)
            .field("visits", &self.visits)
            .finish()
    }
}

impl<U> Trace<U> {
    /// Union of reached ranges in the opposite space, suitable for highlighting.
    pub fn regions(&self) -> Vec<Range<u64>> {
        regions(&self.links, self.direction)
    }
}

pub(crate) fn regions(links: &[Link], direction: TraceDirection) -> Vec<Range<u64>> {
    let mut ranges: Vec<_> = links
        .iter()
        .map(|p| p.middle(direction == TraceDirection::Reverse).clone())
        .collect();
    ranges.sort_unstable_by_key(|r| r.start);
    ranges.dedup_by(|next, prev| {
        if next.start > prev.end {
            return false;
        }
        prev.end = prev.end.max(next.end);
        true
    });
    ranges
}

impl<U> History<U> {
    /// Follow source units to surviving target units and explicit deletions.
    pub fn forward_span(&self, span: Span<U>) -> Result<Trace<U>, SpanError> {
        self.trace(span, TraceDirection::Forward)
    }
    /// Follow target units to source units and explicit insertions.
    pub fn reverse_span(&self, span: Span<U>) -> Result<Trace<U>, SpanError> {
        self.trace(span, TraceDirection::Reverse)
    }
    /// All joint labels on paths between two units.
    pub fn link(&self, i: u64, j: u64) -> Result<Evidence, OutOfBounds> {
        if j >= self.target().len {
            return Err(OutOfBounds);
        }
        let (links, _) = self.unit(i, false)?;
        Ok(links
            .into_iter()
            .filter(|l| l.contains(i, j))
            .map(|l| l.label)
            .collect())
    }
    /// Labels from explicit insertions to target unit j.
    pub fn born(&self, j: u64) -> Result<Evidence, OutOfBounds> {
        Ok(self.unit(j, true)?.1.into_iter().map(|t| t.label).collect())
    }
    /// Labels from source unit i to explicit deletions.
    pub fn lost(&self, i: u64) -> Result<Evidence, OutOfBounds> {
        Ok(self
            .unit(i, false)?
            .1
            .into_iter()
            .map(|t| t.label)
            .collect())
    }

    fn unit(&self, i: u64, reverse: bool) -> Result<(Vec<Link>, Vec<Terminal>), OutOfBounds> {
        let input = if reverse {
            self.target()
        } else {
            self.source()
        };
        if i >= input.len {
            return Err(OutOfBounds);
        }
        Ok(self.walk(i..i + 1, reverse, |_| {}))
    }

    fn trace(&self, query: Span<U>, direction: TraceDirection) -> Result<Trace<U>, SpanError> {
        let reverse = direction == TraceDirection::Reverse;
        let (input, opposite) = if reverse {
            (self.target(), self.source())
        } else {
            (self.source(), self.target())
        };
        if query.space() != input {
            return Err(SpanError::WrongSpace);
        }
        let mut visits = Vec::new();
        let (links, terminals) = self.walk(query.range(), reverse, |v| visits.push(v));
        Ok(Trace {
            query,
            opposite,
            direction,
            links,
            terminals,
            visits,
        })
    }

    fn walk(
        &self,
        query: Range<u64>,
        reverse: bool,
        mut visit: impl FnMut(Visit),
    ) -> (Vec<Link>, Vec<Terminal>) {
        let mut paths = Vec::new();
        let mut terminals = Vec::new();
        if !query.is_empty() {
            paths.push(Link {
                source: query.clone(),
                target: query,
                label: Label::IDENTITY,
            });
        }
        let mut steps = self.steps().enumerate();
        while !paths.is_empty() {
            let Some((occurrence, step)) = (if reverse {
                steps.next_back()
            } else {
                steps.next()
            }) else {
                break;
            };
            let mut next = Vec::new();
            // Equal middle ranges share their local fragments. Labels and
            // the other endpoint stay separate until after each join.
            for group in paths.chunk_by(|a, b| a.middle(reverse) == b.middle(reverse)) {
                let middle = group[0].middle(reverse).clone();
                for fragment in step.fragments(middle, reverse) {
                    match &fragment.correspondence {
                        Correspondence::Link {
                            source,
                            target,
                            label,
                        } => {
                            let edge = Link {
                                source: source.clone(),
                                target: target.clone(),
                                label: *label,
                            };
                            next.extend(group.iter().filter_map(|p| {
                                if reverse { edge.join(p) } else { p.join(&edge) }
                            }));
                        }
                        Correspondence::Introduction {
                            target: units,
                            local,
                        }
                        | Correspondence::Loss {
                            source: units,
                            local,
                        } => {
                            terminals.extend(group.iter().map(|p| Terminal {
                                occurrence,
                                event: fragment.event,
                                record: fragment.record,
                                primitive: fragment.primitive,
                                query: p.project(reverse, units),
                                local: local.clone(),
                                label: p.label,
                            }));
                        }
                    }
                    visit(Visit {
                        occurrence,
                        fragment,
                    });
                }
            }
            Link::normalize(&mut next, reverse);
            paths = next;
        }
        (paths, terminals)
    }
}
