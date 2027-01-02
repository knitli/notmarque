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

private def closed (a b : U64) (r : U64 × U64) :=
  r.1 = a ∧ r.2.val + 1 = b.val ∧ r.1.val ≤ r.2.val ∧
    ∀ i : Nat, (r.1.val ≤ i ∧ i ≤ r.2.val) ↔ (a.val ≤ i ∧ i < b.val)

private theorem cells (a b : U64) (h : a.val < b.val) :
    ∃ r, Extracted.summary.cells ⟨a, b⟩ = .ok r ∧ closed a b r := by
  have sub := U64.sub_spec (x := b) (y := 1#u64) (by simp; omega)
  cases e : (b - 1#u64 : Result U64) <;> simp [e] at sub
  rename_i last
  refine ⟨(a, last), by simp [Extracted.summary.cells, e], ?_⟩
  simp [closed]
  exact ⟨by omega, by omega, fun i _ => by omega⟩

theorem refines (a b c d : U64) :
    (a.val < b.val → ∃ r, Extracted.summary.cells ⟨a, b⟩ = .ok r ∧ closed a b r) ∧
    (∃ out, Extracted.span.overlap a b c d = .ok out ∧ clipped a b c d out ∧
      (out ≠ none ↔ ∃ i : Nat, a.val ≤ i ∧ i < b.val ∧ c.val ≤ i ∧ i < d.val)) ∧
    (∃ lo hi, Extracted.summary.common_cuts a b c d = .ok (lo, hi) ∧
      ∀ j : Nat, lo.val ≤ j ∧ j ≤ hi.val ↔ onBoth a b c d j) := by
  refine ⟨cells a b, shared_unit a b c d, ?_⟩
  simp [Extracted.summary.common_cuts]
  split_ifs <;> simp [onBoth] <;> grind
