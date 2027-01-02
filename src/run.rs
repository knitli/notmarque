use crate::{Alignment, Derivation, Label};
use core::num::NonZeroU64;

/// A pair of widths or cumulative end offsets in the same unit.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash)]
pub struct Lengths {
    pub source: u64,
    pub target: u64,
}

impl Lengths {
    /// Return both new ends together, or neither if either sum overflows.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match (
            self.source.checked_add(rhs.source),
            self.target.checked_add(rhs.target),
        ) {
            (Some(source), Some(target)) => Some(Self { source, target }),
            _ => None,
        }
    }
}

/// At least one local coordinate lies outside the declared space.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutOfBounds;

impl core::fmt::Display for OutOfBounds {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("coordinate outside the declared space")
    }
}

impl core::error::Error for OutOfBounds {}

/// One primitive record. Positive widths rule out empty records.
///
/// ```
/// use marque::Run;
/// let insertion = Run::replace(0, 2).unwrap();
/// assert_eq!(insertion.permits_cut(0, 1), Ok(false));
/// assert_eq!(insertion.flip().permits_cut(1, 0), Ok(true));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Run {
    Keep(NonZeroU64),
    Aligned(NonZeroU64, Derivation),
    Replace(NonZeroU64, NonZeroU64, Derivation),
    Insert(NonZeroU64),
    Delete(NonZeroU64),
}

impl Run {
    /// Record an unchanged stretch, skipping zero width.
    pub fn keep(width: u64) -> Option<Self> {
        NonZeroU64::new(width).map(Self::Keep)
    }

    /// Record a change with explicit unit-for-unit correspondence.
    pub fn aligned(width: u64, claim: Derivation) -> Option<Self> {
        NonZeroU64::new(width).map(|n| Self::Aligned(n, claim))
    }

    /// Default to opaque correspondence with unknown derivation, even for equal lengths.
    pub const fn replace(source: u64, target: u64) -> Option<Self> {
        Self::replace_with(source, target, Derivation::Unknown)
    }

    /// An empty side gives an insertion or deletion with no unit pair to label.
    /// Two empty sides produce no run.
    pub const fn replace_with(source: u64, target: u64, claim: Derivation) -> Option<Self> {
        match (NonZeroU64::new(source), NonZeroU64::new(target)) {
            (None, None) => None,
            (None, Some(n)) => Some(Self::Insert(n)),
            (Some(m), None) => Some(Self::Delete(m)),
            (Some(m), Some(n)) => Some(Self::Replace(m, n, claim)),
        }
    }

    pub const fn lengths(self) -> Lengths {
        let (source, target) = match self {
            Self::Keep(k) | Self::Aligned(k, _) => (k.get(), k.get()),
            Self::Replace(m, n, _) => (m.get(), n.get()),
            Self::Insert(n) => (0, n.get()),
            Self::Delete(m) => (m.get(), 0),
        };
        Lengths { source, target }
    }

    /// Swap the axes to query reverse placement.
    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Insert(k) => Self::Delete(k),
            Self::Delete(k) => Self::Insert(k),
            Self::Replace(m, n, d) => Self::Replace(n, m, d),
            other => other,
        }
    }

    /// Test a directional cut pair, including either end of the run.
    pub const fn permits_cut(self, i: u64, j: u64) -> Result<bool, OutOfBounds> {
        let Lengths { source, target } = self.lengths();
        if i > source || j > target {
            return Err(OutOfBounds);
        }
        Ok(cut_matches(source, target, self.diagonal(), i, j))
    }

    /// Evidence between two individual units. Ends are valid cuts but never units.
    pub const fn link(self, i: u64, j: u64) -> Result<Option<Label>, OutOfBounds> {
        let Lengths { source, target } = self.lengths();
        if i >= source || j >= target {
            return Err(OutOfBounds);
        }
        Ok(if self.diagonal() && i != j {
            None
        } else {
            Some(self.evidence())
        })
    }

    pub(crate) const fn diagonal(self) -> bool {
        matches!(self, Self::Keep(_) | Self::Aligned(..))
    }

    /// Births and losses carry identity on their own side only.
    pub(crate) const fn evidence(self) -> Label {
        match self {
            Self::Keep(_) | Self::Insert(_) | Self::Delete(_) => Label::IDENTITY,
            Self::Aligned(_, derivation) => Label {
                alignment: Alignment::Aligned,
                derivation,
            },
            Self::Replace(_, _, derivation) => Label {
                alignment: Alignment::Opaque,
                derivation,
            },
        }
    }
}

const fn cut_matches(old: u64, new: u64, diagonal: bool, i: u64, j: u64) -> bool {
    i <= old
        && j <= new
        && ((i == 0 && j == 0)
            || (i == old && j == new)
            || (diagonal && i == j)
            || (!diagonal && 0 < i && i < old))
}
