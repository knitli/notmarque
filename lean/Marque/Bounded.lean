import Marque.Inverse

/-!
# Bounded inference on an untrusted table
A successful result is the canonical representative, regardless of budget.
Failure rules out every realization at or below the budget. It says nothing
about larger realizations.
-/
namespace Marque
open Synthesis
variable {u : Type} {A B : Version u}

def through (t : Table A B) : Nat → Option (Tree A B)
  | 0 => atCost t 0
  | n+1 => (through t n).orElse (fun _ => atCost t (n+1))

private theorem cost_miss (t : Table A B) (i : Nat) :
    atCost t i = none ↔ ∀ x, materialize x = t → weight x ≠ i :=
  ⟨fun h _ eq w => atCost_hit eq (w.symm ▸ h),
   fun h => match e : atCost t i with
    | none => rfl
    | some x => False.elim (h x (atCost_sound e).1 (atCost_sound e).2)⟩

private theorem or_none {α : Type} (x y : Option α) :
    x.orElse (fun _ => y) = none ↔ x = none ∧ y = none := by
  grind [cases Option,Option.orElse]

theorem through_none (t : Table A B) : ∀ n, through t n = none ↔
    ∀ x, materialize x = t → n < weight x
  | 0 => (cost_miss t 0).trans
    ⟨fun h x hx => Nat.pos_iff_ne_zero.mpr (h x hx),
     fun h x hx => Nat.pos_iff_ne_zero.mp (h x hx)⟩
  | n+1 => (or_none _ _).trans
    ((and_congr (through_none t n) (cost_miss t (n+1))).trans
      ⟨fun ⟨h,k⟩ x hx => Nat.lt_of_le_of_ne (h x hx) (Ne.symm (k x hx)),
       fun h => ⟨fun x hx => Nat.lt_trans (Nat.lt_succ_self n) (h x hx),
          fun x hx => Nat.ne_of_gt (h x hx)⟩⟩)

private theorem first_through (t : Table A B) (x : Tree A B) :
    ∀ n, through t n = some x → ∃ a : First (atCost t), a.value = x ∧ a.index ≤ n
  | 0, h => ⟨⟨0,x,h,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,rfl,Nat.le_refl _⟩
  | n+1, h =>
    match e : through t n with
    | some y =>
      have same : y = x := Option.some.inj (by simpa only [through,e,Option.orElse_some] using h)
      let ⟨a,eq,le⟩ := first_through t x n (e.trans (congrArg some same))
      ⟨a,eq,Nat.le_succ_of_le le⟩
    | none =>
      have hit : atCost t (n+1) = some x := by simpa only [through,e,Option.orElse] using h
      have no (i) (lt : i < n+1) : atCost t i = none :=
        (cost_miss t i).mpr (fun y hy =>
          Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ lt) ((through_none t n).mp e y hy)))
      ⟨⟨n+1,x,hit,no⟩,rfl,Nat.le_refl _⟩

/-- A raw success both certifies realizability and selects the canonical answer. -/
theorem through_sound {t : Table A B} {n} {x : Tree A B} (h : through t n = some x) :
    materialize x = t ∧ weight x ≤ n ∧ ∀ r : Realizable t, x = canonical ⟨t,r⟩ :=
  let ⟨a,eq,le⟩ := first_through t x n h
  let facts := atCost_sound a.found
  ⟨eq ▸ facts.1,eq ▸ Nat.le_trans (Nat.le_of_eq facts.2) le,
    fun r => eq.symm.trans (a.unique (solution ⟨t,r⟩))⟩

theorem threshold (t : Realized A B) (n : Nat) :
    through t.val n = some (canonical t) ↔ weight (canonical t) ≤ n :=
  ⟨fun h => (through_sound h).2.1,
   fun le => match h : through t.val n with
    | none => False.elim ((Nat.not_lt.mpr le) ((through_none _ _).mp h _ (round_trip t)))
    | some _ => congrArg some ((through_sound h).2.2 t.property)⟩

/-- A supplied history is a computable upper bound for the canonical search. -/
theorem normalize_bounded (x : Tree A B) :
    through (materialize x) (weight x) = some (normalize x) :=
  (threshold (project x) (weight x)).mpr (normalize_weight x)

theorem realizable_iff (t : Table A B) :
    Realizable t ↔ ∃ n x, through t n = some x :=
  ⟨fun ⟨x,eq⟩ => ⟨weight x,normalize x,eq ▸ normalize_bounded x⟩,
   fun ⟨_,x,h⟩ => ⟨x,(through_sound h).1⟩⟩

end Marque
