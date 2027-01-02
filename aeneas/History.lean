import Extracted

open Aeneas.Std Extracted.history

theorem refines (compatible : Bool) (l r : Usize) :
    check_join compatible l r = .ok
      (if compatible then
         if l.val + r.val ≤ Usize.max then .Ok () else .Err .StageOverflow
       else .Err .IncompatibleSpace) := by
  cases compatible with
  | false => rfl
  | true =>
    have h := Usize.checked_add_bv_spec l r
    cases e : Usize.checked_add l r <;> simp only [e] at h <;>
      simp [check_join, Aeneas.Std.lift, e] <;> grind
