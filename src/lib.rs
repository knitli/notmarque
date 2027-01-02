//! Evidence carried by paths through text transformations.
//!
//! A whole block can derive from another without certifying any particular
//! pair of units inside it. Retain the joint labels until the final query.
//!
//! ```
//! use marque::{Alignment::*, Derivation::*, Evidence, Label};
//!
//! let block = Label { alignment: Opaque, derivation: Known };
//! let aligned = Label { alignment: Aligned, derivation: Absent };
//! let routes: Evidence = [block, aligned].into_iter().collect();
//! assert_eq!(routes.report(), Some(Unknown));
//! assert_eq!(routes.iter().count(), 2);
//! assert_eq!(Evidence::default().report(), None);
//! ```
#![no_std]
#![forbid(unsafe_code)]

/// How precisely the path relates units at its two ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Alignment {
    /// A verbatim copy.
    Copied,
    /// Equal offsets correspond, even if their contents changed.
    Aligned,
    /// Only the blocks involved are identified.
    Opaque,
}

/// What a producer asserts about derivation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Derivation {
    /// The output derives from the input at the indicated alignment.
    Known,
    /// The producer cannot say whether the output derives from the input.
    Unknown,
    /// The producer explicitly rules out derivation.
    Absent,
}

/// Keep these coordinates together. Mixing coordinates from different
/// paths can create a claim that no producer made.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Label {
    pub alignment: Alignment,
    pub derivation: Derivation,
}

impl Label {
    /// Identity for path composition.
    pub const IDENTITY: Self = Self {
        alignment: Alignment::Copied,
        derivation: Derivation::Known,
    };

    /// Extend this path by one more path in reading order.
    #[must_use]
    pub const fn follow(self, next: Self) -> Self {
        use Alignment::*;
        use Derivation::*;
        let alignment = match self.alignment {
            Copied => next.alignment,
            Aligned => match next.alignment {
                Opaque => Opaque,
                _ => Aligned,
            },
            Opaque => Opaque,
        };
        let derivation = match self.derivation {
            Known => next.derivation,
            Unknown => match next.derivation {
                Absent => Absent,
                _ => Unknown,
            },
            Absent => Absent,
        };
        Self {
            alignment,
            derivation,
        }
    }

    /// Derivation supported for this pair of individual units.
    pub const fn unit_claim(self) -> Derivation {
        match (self.alignment, self.derivation) {
            (Alignment::Opaque, Derivation::Known) => Derivation::Unknown,
            (_, claim) => claim,
        }
    }

    const fn bit(self) -> u16 {
        1 << (3 * self.alignment as u16 + self.derivation as u16)
    }
}

/// Distinct path labels for a single pair of endpoints. Empty by default.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Evidence(u16);

impl Evidence {
    /// Record a path. Duplicate labels count once.
    pub fn insert(&mut self, label: Label) {
        self.0 |= label.bit();
    }

    /// Test for this exact combination of alignment and derivation.
    pub const fn contains(self, label: Label) -> bool {
        self.0 & label.bit() != 0
    }

    /// Iterate in the same order as the Lean table, with alignment first.
    pub fn iter(self) -> impl Iterator<Item = Label> {
        use Alignment::*;
        use Derivation::*;
        [Copied, Aligned, Opaque]
            .into_iter()
            .flat_map(|alignment| {
                [Known, Unknown, Absent].map(|derivation| Label {
                    alignment,
                    derivation,
                })
            })
            .filter(move |&label| self.contains(label))
    }

    /// Combine alternative paths for the same pair.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Compose across **one** shared intermediate unit. For multiple
    /// intermediates, compose each separately and union the results.
    #[must_use]
    pub fn join(self, next: Self) -> Self {
        let mut result = Self::default();
        for left in self.iter() {
            for right in next.iter() {
                result.insert(left.follow(right));
            }
        }
        result
    }

    /// A known witness wins, then uncertainty. Only an empty set returns
    /// `None`. If all routes deny derivation the answer is `Some(Absent)`.
    pub fn report(self) -> Option<Derivation> {
        use Derivation::*;
        let mut answer = None;
        for label in self.iter() {
            match label.unit_claim() {
                Known => return Some(Known),
                Unknown => answer = Some(Unknown),
                Absent => answer = answer.or(Some(Absent)),
            }
        }
        answer
    }
}

impl FromIterator<Label> for Evidence {
    fn from_iter<T: IntoIterator<Item = Label>>(labels: T) -> Self {
        let mut result = Self::default();
        for label in labels {
            result.insert(label);
        }
        result
    }
}

mod run;
pub use run::{Lengths, OutOfBounds, Run};

extern crate alloc;
mod step;
pub use step::{BuildError, Builder, Bytes, Event, EventRef, Record, Space, Step};

mod query;
pub use query::{Coarse, CutSet};

mod span;
pub use span::{Correspondence, Fragment, Span, SpanError};

mod history;
pub use history::{History, HistoryError};

mod trace;
pub use trace::{Link, Terminal, Trace, TraceDirection, Visit};

mod summary;
pub use summary::{AnonymousTerminal, Summary, SummaryTrace};

mod metadata;
pub use metadata::{Annotated, MetadataError};
