import Extracted
import Marque.Spans

open Aeneas.Std

private def clipped (a b lo hi : U64) (out : Option (U64 × U64)) : Prop :=
  let left := max a.val lo.val
  let right := min b.val hi.val
  match out with
  | none => right ≤ left
  | some (x, y) => x.val = left ∧ y.val = right ∧ left < right

theorem refines (a b lo hi : U64) :
    ∃ out, Extracted.span.overlap a b lo hi = .ok out ∧ clipped a b lo hi out := by
  simp [Extracted.span.overlap]
  split_ifs <;> simp <;> split <;> simp [clipped, Nat.max_def, Nat.min_def] <;> grind
