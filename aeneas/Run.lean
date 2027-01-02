import Extracted
import Marque.Runs

open Aeneas.Std Extracted.run

private def exactSum (a b : Lengths) (out : Option Lengths) : Prop :=
  let s := a.source.val + b.source.val
  let t := a.target.val + b.target.val
  match out with
  | some c => s ≤ U64.max ∧ t ≤ U64.max ∧ c.source.val = s ∧ c.target.val = t
  | none => U64.max < s ∨ U64.max < t

set_option maxHeartbeats 1000000 in
private theorem sum_correct (a b : Lengths) :
    ∃ out, a.checked_add b = .ok out ∧ exactSum a b out := by
  have hs := U64.checked_add_bv_spec a.source b.source
  have ht := U64.checked_add_bv_spec a.target b.target
  cases es : U64.checked_add a.source b.source <;>
    cases et : U64.checked_add a.target b.target <;>
    simp only [es] at hs <;> simp only [et] at ht <;>
    simp [Lengths.checked_add, Aeneas.Std.lift, es, et, exactSum] <;> grind

private def accepted (a b limit : Lengths)
    (out : core.result.Result Lengths Extracted.step.BuildError) : Prop :=
  let s := a.source.val + b.source.val
  let t := a.target.val + b.target.val
  match out with
  | .Ok c => exactSum a b (some c) ∧ s ≤ limit.source.val ∧ t ≤ limit.target.val
  | .Err .Overflow => exactSum a b none
  | .Err .ExceedsSpace => s ≤ U64.max ∧ t ≤ U64.max ∧
      (limit.source.val < s ∨ limit.target.val < t)
  | _ => False

set_option maxHeartbeats 1000000 in
theorem refines :
    (∀ a b : Lengths, ∃ out, a.checked_add b = .ok out ∧ exactSum a b out) ∧
    (∀ a b limit : Lengths,
      ∃ out, Extracted.step.event_end a b limit = .ok out ∧ accepted a b limit out) ∧
    (∀ (r : Marque.Run) (m n i j : U64), m.val = r.old → n.val = r.new →
      ∃ answer, cut_matches m n r.diagonal i j = .ok answer ∧
        (answer = true ↔ r.cuts i.val j.val)) := by
  refine ⟨sum_correct, ?_, ?_⟩
  · intro a b limit
    obtain ⟨out, ho, hsum⟩ := sum_correct a b
    cases out with
    | none => simpa [Extracted.step.event_end, ho, accepted] using hsum
    | some c =>
      simp [exactSum] at hsum
      simp [Extracted.step.event_end, ho]
      split_ifs <;> simp [accepted, exactSum] <;> grind
  · intro r m n i j hm hn
    simp [cut_matches, Marque.Run.cuts, ← hm, ← hn, UScalar.eq_equiv]
    split_ifs <;> simp_all
    grind
