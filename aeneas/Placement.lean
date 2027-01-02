import Extracted
import Marque.Runs

open Aeneas.Std Extracted.query

private def contains (n : Nat) (p : Placement) (j : Nat) : Prop :=
  match p with
  | .At k => j = k.val
  | .Ends => j = 0 ∨ j = n
  | .Full => j ≤ n

set_option maxHeartbeats 1000000 in
theorem refines (r : Marque.Run) (m n i : U64)
    (hm : m.val = r.old) (hn : n.val = r.new) (hi : i.val ≤ r.old) :
    ∃ p, placement m n r.diagonal i = .ok p ∧
      ∀ j : Nat, contains r.new p j ↔ r.cuts i.val j := by
  have widths := r.equal_width
  simp [placement, UScalar.eq_equiv, hm]
  split_ifs <;> simp [contains, Marque.Run.cuts, hn] <;> grind
