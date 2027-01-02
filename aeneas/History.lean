import Extracted

open Aeneas.Std Extracted.history

theorem refines :
    (∀ a b : U64 × U64, Extracted.step.same_space a b = .ok (decide (a = b))) ∧
    (∀ compatible : Bool, check_space compatible = .ok
      (if compatible then .Ok () else .Err .IncompatibleSpace)) ∧
    (∀ (compatible : Bool) (l r : Usize), check_join compatible l r = .ok
      (if compatible then
         if l.val + r.val ≤ Usize.max then .Ok () else .Err .StageOverflow
       else .Err .IncompatibleSpace)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c <;> simp [Extracted.step.same_space, h]
  · intro compatible
    cases compatible <;> rfl
  · intro compatible l r
    cases compatible with
    | false =>
      simp [check_join, check_space, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | true =>
      have h := Usize.checked_add_bv_spec l r
      cases e : Usize.checked_add l r <;> simp only [e] at h <;>
        simp [check_join, check_space, core.result.Result.Insts.CoreOpsTry.branch,
          Aeneas.Std.lift, e] <;> grind
