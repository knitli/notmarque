import Marque.Recompose
import Marque.Repack
import Marque.Limits

/-!
# Executable synthesis checks
Small examples run as part of the build. The larger examples are in
Examples.lean at the project root. All numeric widths in 'Run' are predecessors.
-/
namespace Marque
namespace Cases
open Synthesis

/-- Only endpoint data is supplied here, with no reference to a history. -/
def raw : Table (v 100 1) (v 101 1) :=
  ⟨[(0,0),(1,1)],[(0,0),(1,1)],[(0,0,⟨.aligned,.absent⟩)],[],[]⟩

#guard (through raw 1).isNone
#guard ((through raw 2).map fun x => x.sequence.script) == some [[.aligned 0 .absent]]
#guard ((through raw 4).map fun x => x.sequence.script) == some [[.aligned 0 .absent]]
#guard (through { raw with fwd := [] } 4).isNone
#guard (through { raw with fwd := raw.fwd.reverse } 4).isNone
#guard (through { raw with links := raw.links ++ raw.links } 4).isNone

def reordered := { raw with fwd := raw.fwd.reverse, links := raw.links ++ raw.links }
#guard reordered.repack == raw
#guard ((through reordered.repack 2).map fun x => x.sequence.script) == some [[.aligned 0 .absent]]

theorem reordered_impossible : ¬ Realizable reordered :=
  fun h => (show reordered.repack ≠ reordered from by decide) ((realizable_literal reordered).mp h).1

/-- A direct existence proof also certifies this input for the total API. -/
theorem raw_ok : Realizable raw :=
  let t : Tree (v 100 1) (v 101 1) := .leaf ⟨7,[event 0 (.aligned 0 .absent)],rfl,rfl⟩
  ⟨t,rfl⟩

theorem reordered_has_meaning : ∃ x : Tree (v 100 1) (v 101 1), x.evaluate = reordered.read :=
  (realizable_repack reordered).mp ((show reordered.repack = raw from rfl).symm ▸ raw_ok)

#guard (byMeaning reordered reordered_has_meaning).sequence.script == [[.aligned 0 .absent]]
#guard (canonical ⟨raw,raw_ok⟩).sequence.script == [[.aligned 0 .absent]]
#guard (normalize empty).sequence.script == []
#guard (normalize temporary).sequence.script == [[]]
#guard (normalize silent).sequence.script == (normalize temporary).sequence.script
#guard (normalize fromScratch).sequence.script == [[del 1],[ins 1]]
#guard (normalize hole).sequence.script == [[rep 2 1],[rep 1 3]]
#guard (normalize (.leaf single)).sequence.script == [[rep 2 2]]
#guard (normalize (.leaf two)).sequence.script == [[rep 1 1,rep 1 1]]
#guard (normalize (.leaf structured)).sequence.script ==
  [[keep 1,.aligned 0 .absent,rep 1 1 .known]]

theorem temporary_collapses : normalize temporary = normalize silent :=
  congrArg canonical (Subtype.ext same_endpoints)

theorem regroup_normal : normalize left = normalize right :=
  (normalize_iff _ _).mpr both_orders

/-- The same named version can be revisited. A zero-stage solution then
beats even a single silent stage. -/
def restore : Step (v 32 1) (v 31 0) := ⟨38,[event 0 (del 1)],rfl,rfl⟩
#guard (normalize (.node (.leaf put) (.leaf restore))).sequence.script == []

end Cases
end Marque
