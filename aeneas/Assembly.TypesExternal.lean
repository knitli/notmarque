module
public import Aeneas

@[expose] public section

open Aeneas.Std

@[rust_type "core::num::niche_types::NonZeroU64Inner"]
def core.num.niche_types.NonZeroU64Inner := { width : U64 // width.val ≠ 0 }

@[rust_type "core::num::nonzero::NonZero"]
abbrev core.num.nonzero.NonZero (_ : Type _) (Inner : Type) := Inner

namespace Extracted

def step.UnitMarker (_ : Type _) : Type := Unit

end Extracted
