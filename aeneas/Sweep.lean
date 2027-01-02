import Extracted

open Aeneas.Std Extracted.summary

private abbrev Closed := U64 × U64

private def choose (a b : Closed) : Pivot :=
  if a.1.val ≤ b.1.val then .Left a.2 else .Right b.2

private def inside (start limit : U64) := decide (start.val ≤ limit.val)

private structure Row where
  occurrence : Nat
  span : Closed
  valid : span.1.val ≤ span.2.val

private def ordered : Nat → List Row → Prop
  | _, [] => True
  | lo, x :: xs => lo ≤ x.span.1.val ∧ ordered x.span.1.val xs

private def hit (x y : Row) : Prop :=
  x.span.1.val ≤ y.span.2.val ∧ y.span.1.val ≤ x.span.2.val

private instance (x y : Row) : Decidable (hit x y) := by unfold hit; infer_instance

private def total (f : Row → Nat) : List Row → Nat
  | [] => 0
  | x :: xs => f x + total f xs

private def visit (limit : U64) (f : Row → Nat) : List Row → Nat
  | [] => 0
  | x :: xs => if inside x.span.1 limit then f x + visit limit f xs else 0

private theorem beyond (x : Row) (f : Row → Nat) (lo : Nat) (xs : List Row)
    (h : x.span.2.val < lo) (hx : ordered lo xs) :
    total (fun y => if hit x y then f y else 0) xs = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hl, hs⟩ := hx
    have gt : x.span.2.val < y.span.1.val := Nat.lt_of_lt_of_le h hl
    have miss : ¬ hit x y := fun e => Nat.not_le.mpr gt e.2
    simp [total, miss, ih _ gt hs]

private theorem prefix_exact (x : Row) (f : Row → Nat) (lo : Nat) (ys : List Row)
    (h : x.span.1.val ≤ lo) (hy : ordered lo ys) :
    visit x.span.2 f ys = total (fun y => if hit x y then f y else 0) ys := by
  induction ys generalizing lo with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hl, hs⟩ := hy
    have le := Nat.le_trans h hl
    by_cases e : y.span.1.val ≤ x.span.2.val
    · have yes : hit x y := ⟨Nat.le_trans le y.valid, e⟩
      simp [visit, inside, total, e, yes, ih _ le hs]
    · have miss : ¬ hit x y := fun a => e a.2
      simp [visit, inside, total, e, miss, beyond x f _ ys (Nat.lt_of_not_le e) hs]

private def cartesian (w : Row → Row → Nat) (xs ys : List Row) :=
  total (fun x => total (fun y => if hit x y then w x y else 0) ys) xs

private theorem column (w : Row → Row → Nat) (xs : List Row) (y : Row) (ys : List Row) :
    cartesian w xs (y :: ys) =
      total (fun x => if hit y x then w x y else 0) xs + cartesian w xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have flip : hit x y ↔ hit y x := and_comm
    change ((if hit x y then w x y else 0) +
      total (fun z => if hit x z then w x z else 0) ys) + cartesian w xs (y :: ys) = _
    rw [ih]
    simp only [cartesian, total, flip]
    omega

private def sweep (w : Row → Row → Nat) : List Row → List Row → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    match choose x.span y.span with
    | .Left limit => visit limit (w x) (y :: ys) + sweep w xs (y :: ys)
    | .Right limit => visit limit (fun a => w a y) (x :: xs) + sweep w (x :: xs) ys
termination_by xs ys => xs.length + ys.length

private theorem lower {xs : List Row} {lo : Nat} (h : ordered lo xs) : ordered 0 xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.zero_le _, h.2⟩

-- Indicator weights count a particular pair of occurrences, even for identical spans.
private theorem exact_pairs (w : Row → Row → Nat) (xs ys : List Row)
    (hx : ordered 0 xs) (hy : ordered 0 ys) :
    sweep w xs ys = cartesian w xs ys := by
  cases xs with
  | nil => rw [sweep]; rfl
  | cons x xs =>
    cases ys with
    | nil =>
      rw [sweep]
      have zero : ∀ zs, cartesian w zs [] = 0 := by
        intro zs
        induction zs with
        | nil => rfl
        | cons z zs ih => exact (Nat.zero_add _).trans ih
      exact (zero _).symm
    | cons y ys =>
      rw [sweep]
      by_cases le : x.span.1.val ≤ y.span.1.val
      · simp only [choose, ite_eq_left le]
        have h : ordered x.span.1.val (y :: ys) := ⟨le, hy.2⟩
        exact congrArg₂ Nat.add (prefix_exact x (w x) _ _ (Nat.le_refl _) h)
          (exact_pairs w xs (y :: ys) (lower hx.2) hy)
      · simp only [choose, ite_eq_right le]
        have h : ordered y.span.1.val (x :: xs) := ⟨Nat.le_of_lt (Nat.lt_of_not_le le), hx.2⟩
        rw [column]
        exact congrArg₂ Nat.add (prefix_exact y (fun a => w a y) _ _ (Nat.le_refl _) h)
          (exact_pairs w (x :: xs) ys hx (lower hy.2))
termination_by xs.length + ys.length

theorem refines :
    (∀ a b : Closed, pivot a b = .ok (choose a b)) ∧
    (∀ start limit : U64, reached start limit = .ok (inside start limit)) ∧
    (∀ (w : Row → Row → Nat) (xs ys : List Row), ordered 0 xs → ordered 0 ys →
      sweep w xs ys = cartesian w xs ys) := by
  refine ⟨?_, ?_, exact_pairs⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp [pivot, choose]
    split_ifs <;> rfl
  · intro start limit
    simp [reached, inside]
