import Marque

/-!
# Larger synthesis checks

Run with lake env lean Examples.lean after building the project.
Each case uses the fast projection proved equal to materialize.
Expected scripts use ordinary lengths through keep, ins, del and rep.
-/
open Marque Marque.Cases Marque.Synthesis

private def describe : Run → String
  | .keep k => s!"keep({k+1})"
  | .insert k => s!"insert({k+1})"
  | .delete k => s!"delete({k+1})"
  | .aligned k d => s!"aligned({k+1},{repr d})"
  | .replace m n d => s!"replace({m+1},{n+1},{repr d})"

private def check {u : Type} {A B : Version u} (name : String)
    (x : Tree A B) (expected : List (List Run)) (cost : Nat) : IO Unit := do
  let t := fast x
  let y := canonical ⟨t,x,(fast_eq x).symm⟩
  unless fast y = t do throw (IO.userError s!"{name} failed exact table equality")
  unless weight y = cost do throw (IO.userError s!"{name} failed cost check")
  unless y.sequence.script = expected do throw (IO.userError s!"{name} failed tie order")
  IO.println s!"{name}    cost {weight x} → {weight y}"
  for rs in y.sequence.script do
    IO.println ("  " ++ String.intercalate "  " (rs.map describe))

#eval check "Overlapping replacements" overlap
  [[keep 1, rep 1 2], [rep 2 1, keep 1]] 9

#eval check "Deletion, insertion and replacement" left
  [[del 1, keep 1], [ins 1, keep 1], [rep 2 1]] 11

#eval check "PDF ligature and line break" office
  [[keep 2, rep 3 2 .known, del 2, keep 2]] 5

-- A tie can change an unobservable internal edit. The original middle
-- stage begins with aligned(1,known), while the first minimum uses a keep.
-- All three joint path labels are retained in the endpoint table.
#eval check "Three distinct routes" mixed
  [[rep 1 3 .known], [keep 1, .aligned 0 .unknown, .aligned 0 .absent],
   [rep 3 1 .known]] 14
