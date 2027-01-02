import Extracted
import Marque.Runs

open Aeneas.Std Extracted.query

private def contains (n : Nat) (p : Placement) (j : Nat) : Prop :=
  match p with
  | .Interval x y => x.val ≤ j ∧ j ≤ y.val
  | .Ends => j = 0 ∨ j = n
  | .Full => j ≤ n

private theorem reaches (r : Marque.Run) (lo hi j : Nat)
    (h : lo ≤ hi) (h' : hi ≤ r.old) :
    (∃ i, lo ≤ i ∧ i ≤ hi ∧ r.cuts i j) ↔
      (r.diagonal = true ∧ lo ≤ j ∧ j ≤ hi) ∨
      (lo = 0 ∧ j = 0) ∨ (hi = r.old ∧ j = r.new) ∨
      (r.diagonal = false ∧ 1 < r.old ∧ lo < r.old ∧ 0 < hi ∧ j ≤ r.new) := by
  have widths := r.equal_width
  unfold Marque.Run.cuts
  constructor
  · rintro ⟨i, h₁, h₂, h₃, h₄, h₅⟩
    grind
  · rintro (h₁ | h₂ | h₃ | h₄)
    · exact ⟨j, by grind⟩
    · exact ⟨0, by grind⟩
    · exact ⟨r.old, by grind⟩
    · exact ⟨max lo 1, by grind⟩

set_option maxHeartbeats 1000000 in
theorem refines (r : Marque.Run) (m n lo hi : U64)
    (hm : m.val = r.old) (hn : n.val = r.new)
    (h : lo.val ≤ hi.val) (h' : hi.val ≤ r.old) :
    ∃ p, placement m n r.diagonal lo hi = .ok p ∧
      ∀ j : Nat, contains r.new p j ↔ ∃ i, lo.val ≤ i ∧ i ≤ hi.val ∧ r.cuts i j := by
  have widths := r.equal_width
  simp [placement, UScalar.eq_equiv, hm]
  split_ifs <;> simp [contains, reaches r lo.val hi.val _ h h', hn] <;> grind
