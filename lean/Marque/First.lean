import Std

/-!
# Constructive search under a termination proof
The bound is hidden in Prop. At runtime we inspect the buckets in increasing
order. No index, candidate or arbitrary witness is extracted from that proof.
-/
namespace Marque.Synthesis

variable {α : Type} {f : Nat → Option α}

structure First (f : Nat → Option α) where
  index : Nat
  value : α
  found : f index = some value
  earlier : ∀ i, i < index → f i = none

private def nextMiss (f : Nat → Option α) (k n : Nat) : Prop :=
  k = n+1 ∧ f n = none

private theorem advance {n : Nat} (before : ∀ i, i < n → f i = none) (miss : f n = none)
    (i : Nat) (lt : i < n+1) : f i = none :=
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (before i) (fun e => e.symm ▸ miss)

private structure Live (f : Nat → Option α) where
  index : Nat
  safe : Acc (nextMiss f) index

private def edge (a b : Live f) := nextMiss f a.index b.index

private theorem live_acc (n : Nat) (h : Acc (nextMiss f) n) :
    ∀ x : Live f, x.index = n → Acc edge x :=
  Acc.recOn h (fun _ _ ih x e => .intro x (fun y k => ih y.index (e ▸ (show nextMiss f y.index x.index from k)) y rfl))

private instance : WellFoundedRelation (Live f) :=
  ⟨edge,⟨fun x => live_acc x.index x.safe x rfl⟩⟩

private def scan (f : Nat → Option α) (n : Nat) (h : Acc (nextMiss f) n)
    (before : ∀ i, i < n → f i = none) : First f :=
  match eq : f n with
  | some x => ⟨n,x,eq,before⟩
  | none => scan f (n+1) (h.inv ⟨rfl,eq⟩) (advance before eq)
termination_by Live.mk (f := f) n h
decreasing_by exact ⟨rfl,eq⟩

private theorem bounded : ∀ (d n : Nat), f (n+d) ≠ none → Acc (nextMiss f) n
  | 0, n, hit => .intro n (fun _ k => False.elim (hit k.2))
  | d+1, n, hit => .intro n (fun _ k =>
    let step : Acc (nextMiss f) (n+1) :=
      bounded d (n+1) (fun h => hit ((congrArg f (Nat.succ_add n d)).symm.trans h))
    k.1.symm ▸ step)

private theorem starts (hit : ∃ i, f i ≠ none) : Acc (nextMiss f) 0 :=
  let ⟨i,h⟩ := hit
  bounded i 0 (fun e => h ((Nat.zero_add i) ▸ e))

def first (f : Nat → Option α) (hit : ∃ i, f i ≠ none) : First f :=
  scan f 0 (starts hit) (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem First.minimal (x : First f) (i : Nat) (hit : f i ≠ none) : x.index ≤ i :=
  Nat.le_of_not_gt (fun lt => hit (x.earlier i lt))

theorem First.unique (x y : First f) : x.value = y.value :=
  let e := Nat.le_antisymm (x.minimal _ (y.found ▸ Option.some_ne_none _))
      (y.minimal _ (x.found ▸ Option.some_ne_none _))
  Option.some.inj (x.found.symm.trans ((congrArg f e).trans y.found))

#guard (first (fun n => if n = 8 ∨ n = 11 then some (2*n) else none)
  (Exists.intro 11 (by decide))).value == 16

end Marque.Synthesis
