import Extracted
import Marque.Spans

open Aeneas.Std

private def clipped (a b lo hi : U64) (out : Option (U64 × U64)) : Prop :=
  let left := max a.val lo.val
  let right := min b.val hi.val
  match out with
  | none => right ≤ left
  | some (x, y) => x.val = left ∧ y.val = right ∧ left < right

private theorem intersection (a b lo hi : U64) :
    ∃ out, Extracted.span.overlap a b lo hi = .ok out ∧ clipped a b lo hi out := by
  simp [Extracted.span.overlap]
  split_ifs <;> simp <;> split <;> simp [clipped, Nat.max_def, Nat.min_def] <;> grind

private theorem shared_unit (a b lo hi : U64) :
    ∃ out, Extracted.span.overlap a b lo hi = .ok out ∧ clipped a b lo hi out ∧
      (out ≠ none ↔ ∃ i : Nat, a.val ≤ i ∧ i < b.val ∧ lo.val ≤ i ∧ i < hi.val) := by
  obtain ⟨out, h, c⟩ := intersection a b lo hi
  refine ⟨out, h, c, ?_⟩
  cases out with
  | none =>
    simp only [clipped] at c
    constructor
    · intro contra
      exact False.elim (contra rfl)
    · rintro ⟨i, h₁, h₂, h₃, h₄⟩
      omega
  | some pair =>
    obtain ⟨x, y⟩ := pair
    simp only [clipped] at c
    constructor
    · intro _
      exact ⟨x.val, by omega⟩
    · intro _
      simp

private def onBoth (a b c d : U64) (j : Nat) : Prop :=
  a.val ≤ j ∧ j ≤ b.val ∧ c.val ≤ j ∧ j ≤ d.val

theorem refines (a b c d : U64) :
    (∃ out, Extracted.span.overlap a b c d = .ok out ∧ clipped a b c d out ∧
      (out ≠ none ↔ ∃ i : Nat, a.val ≤ i ∧ i < b.val ∧ c.val ≤ i ∧ i < d.val)) ∧
    (∃ lo hi, Extracted.summary.common_cuts a b c d = .ok (lo, hi) ∧
      ∀ j : Nat, lo.val ≤ j ∧ j ≤ hi.val ↔ onBoth a b c d j) := by
  refine ⟨shared_unit a b c d, ?_⟩
  simp [Extracted.summary.common_cuts]
  split_ifs <;> simp [onBoth] <;> grind
