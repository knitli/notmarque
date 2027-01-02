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
theorem refines :
    (∀ a b : Lengths, ∃ out, a.checked_add b = .ok out ∧ exactSum a b out) ∧
    (∀ (r : Marque.Run) (m n i j : U64), m.val = r.old → n.val = r.new →
      ∃ answer, cut_matches m n r.diagonal i j = .ok answer ∧
        (answer = true ↔ r.cuts i.val j.val)) := by
  constructor
  · intro a b
    have hs := U64.checked_add_bv_spec a.source b.source
    have ht := U64.checked_add_bv_spec a.target b.target
    cases es : U64.checked_add a.source b.source <;>
      cases et : U64.checked_add a.target b.target <;>
      simp only [es] at hs <;> simp only [et] at ht <;>
      simp [Lengths.checked_add, Aeneas.Std.lift, es, et, exactSum] <;> grind
  · intro r m n i j hm hn
    simp [cut_matches, Marque.Run.cuts, ← hm, ← hn, UScalar.eq_equiv]
    split_ifs <;> simp_all
    all_goals grind
