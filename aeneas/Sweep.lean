import Extracted

open Aeneas.Std Extracted.summary

private abbrev Closed := U64 × U64

private def choose (a b : Closed) : Pivot :=
  if a.1.val ≤ b.1.val then .Left a.2 else .Right b.2

private def inside (start limit : U64) := decide (start.val ≤ limit.val)

private structure Row where
  occurrence : Usize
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

private theorem total_perm (f : Row → Nat) {xs ys : List Row} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ ih ij => exact ih.trans ij

private theorem cartesian_perm (w : Row → Row → Nat) {xs ys us vs : List Row}
    (px : xs.Perm us) (py : ys.Perm vs) :
    cartesian w xs ys = cartesian w us vs := by
  unfold cartesian
  rw [total_perm _ px]
  exact congrArg (fun f => total f us) (funext fun _ => total_perm _ py)

private abbrev Rows := Slice (Closed × Usize)
private def encode (r : Row) := (r.span, r.occurrence)
private def suffix (s : Rows) (i : Usize) (xs : List Row) :=
  s.val.drop i.val = xs.map encode

private theorem exhausted {s : Rows} {i : Usize} (h : suffix s i []) :
    ¬ i < s.len := by
  have e := List.drop_eq_nil_iff.mp (show s.val.drop i.val = [] from h)
  change ¬ i.val < s.len.val
  rw [Slice.len_val]
  exact Nat.not_lt.mpr e

private theorem advance {s : Rows} {i : Usize} {x : Row} {xs : List Row}
    (h : suffix s i (x :: xs)) :
    i < s.len ∧ s.index_usize i = .ok (encode x) ∧
      ∃ j, (i + 1#usize : Result Usize) = .ok j ∧ suffix s j xs := by
  have lt : i.val < s.val.length := by
    by_contra! ge
    simp [suffix, List.drop_eq_nil_of_le ge] at h
  unfold suffix at h
  rw [List.drop_eq_getElem_cons lt, List.map_cons, List.cons.injEq] at h
  refine ⟨?_, ?_, ?_⟩
  · change i.val < s.len.val
    rw [Slice.len_val]
    exact lt
  · simp [Slice.index_usize, List.getElem?_eq_getElem lt, h.1]
  · have bound : i.val + (1#usize).val ≤ Usize.max :=
      Nat.le_trans (show i.val + 1 ≤ s.val.length from lt) s.length_ineq
    have add := Usize.add_spec bound
    cases e : (i + 1#usize : Result Usize) <;> simp [e] at add
    exact ⟨_, rfl, by unfold suffix; rw [add]; exact h.2⟩

private theorem choose_ok (a b : Closed) : pivot a b = .ok (choose a b) := by
  obtain ⟨u,v⟩ := a
  obtain ⟨c,d⟩ := b
  simp [pivot, choose]
  split_ifs <;> rfl

private theorem reached_ok (start limit : U64) : reached start limit = .ok (inside start limit) := by
  simp [reached, inside]

private abbrev Callback (S : Type) := core.ops.function.FnMut S (Usize × Usize) Unit

private def counts {S : Type} (cb : Callback S) (value : S → Nat) (w : Usize → Usize → Nat) :=
  ∀ s x y, ∃ t, cb.call_mut s (x, y) = .ok ((), t) ∧ value t = value s + w x y

private theorem scan {S : Type} {cb : Callback S} {value : S → Nat} {w : Usize → Usize → Nat}
    (hc : counts cb value w) (x y : Usize) (limit : U64) (side : Bool)
    (s : S) (rows : Rows) (k : Usize) (xs : List Row) (h : suffix rows k xs) :
    ∃ t, traverse_loop0_loop0 cb s x y rows k limit side = .ok t ∧
      value t = value s + visit limit
        (fun a => if side then w x a.occurrence else w a.occurrence y) xs := by
  induction xs generalizing s k with
  | nil =>
    refine ⟨s, ?_, rfl⟩
    unfold traverse_loop0_loop0
    rw [loop.eq_1]
    simp [traverse_loop0_loop0.body, exhausted h]
  | cons a rest ih =>
    obtain ⟨id, ⟨lo, hi⟩, valid⟩ := a
    obtain ⟨lt, idx, j, add, tail⟩ := advance h
    by_cases hit : inside lo limit = true
    · cases side
      · obtain ⟨t, call, val⟩ := hc s id y
        obtain ⟨u, recu, vu⟩ := ih t j tail
        refine ⟨u, ?_, by simp [vu, val, visit, hit, Nat.add_assoc]⟩
        unfold traverse_loop0_loop0 at recu ⊢
        rw [loop.eq_1]
        simpa [traverse_loop0_loop0.body, lt, idx, encode, reached_ok, hit, call, add] using recu
      · obtain ⟨t, call, val⟩ := hc s x id
        obtain ⟨u, recu, vu⟩ := ih t j tail
        refine ⟨u, ?_, by simp [vu, val, visit, hit, Nat.add_assoc]⟩
        unfold traverse_loop0_loop0 at recu ⊢
        rw [loop.eq_1]
        simpa [traverse_loop0_loop0.body, lt, idx, encode, reached_ok, hit, call, add] using recu
    · refine ⟨s, ?_, by simp [visit, hit]⟩
      unfold traverse_loop0_loop0
      rw [loop.eq_1]
      simp [traverse_loop0_loop0.body, lt, idx, encode, reached_ok, hit]

private def weight (w : Usize → Usize → Nat) (x y : Row) := w x.occurrence y.occurrence

private theorem run_sweep {S : Type} {cb : Callback S} {value : S → Nat} {w : Usize → Usize → Nat}
    (hc : counts cb value w) (left right : Rows) (s : S) (i j : Usize)
    (xs ys : List Row) (hx : suffix left i xs) (hy : suffix right j ys) :
    ∃ t, traverse_loop0 cb left right s i j = .ok t ∧
      value t = value s + sweep (weight w) xs ys := by
  cases xs with
  | nil =>
    refine ⟨s, ?_, by rw [sweep, Nat.add_zero]⟩
    unfold traverse_loop0
    rw [loop.eq_1]
    simp [traverse_loop0.body, exhausted hx]
  | cons x xs =>
    obtain ⟨li, xi, i', ai, tx⟩ := advance hx
    cases ys with
    | nil =>
      refine ⟨s, ?_, by rw [sweep, Nat.add_zero]⟩
      unfold traverse_loop0
      rw [loop.eq_1]
      simp [traverse_loop0.body, li, exhausted hy]
    | cons y ys =>
      obtain ⟨lj, yj, j', aj, ty⟩ := advance hy
      cases e : choose x.span y.span with
      | Left limit =>
        obtain ⟨t, prefixEq, vt⟩ := scan hc x.occurrence y.occurrence limit true s right j _ hy
        obtain ⟨u, recu, vu⟩ := run_sweep hc left right t i' j xs (y :: ys) tx hy
        refine ⟨u, ?_, ?_⟩
        · unfold traverse_loop0 at recu ⊢
          rw [loop.eq_1]
          simpa [traverse_loop0.body, li, lj, xi, yj, encode, choose_ok, e, ai, prefixEq] using recu
        · rw [sweep, e, vu, vt, Nat.add_assoc]
          rfl
      | Right limit =>
        obtain ⟨t, prefixEq, vt⟩ := scan hc x.occurrence y.occurrence limit false s left i _ hx
        obtain ⟨u, recu, vu⟩ := run_sweep hc left right t i j' (x :: xs) ys hx ty
        refine ⟨u, ?_, ?_⟩
        · unfold traverse_loop0 at recu ⊢
          rw [loop.eq_1]
          simpa [traverse_loop0.body, li, lj, xi, yj, encode, choose_ok, e, aj, prefixEq] using recu
        · rw [sweep, e, vu, vt, Nat.add_assoc]
          rfl
termination_by xs.length + ys.length

private def Weighted : Prop :=
    (∀ {S : Type} (cb : Callback S) (value : S → Nat) (w : Usize → Usize → Nat),
      counts cb value w → ∀ (left right : Rows) (s : S) (xs ys us vs : List Row),
      left.val = xs.map encode → right.val = ys.map encode →
      ordered 0 xs → ordered 0 ys → xs.Perm us → ys.Perm vs →
      ∃ t, traverse cb left right s = .ok t ∧
        value t = value s + cartesian (weight w) us vs)

private theorem weighted : Weighted := by
  intro S cb value w hc left right s xs ys us vs hl hr hx hy px py
  obtain ⟨t, run, vt⟩ := run_sweep hc left right s 0#usize 0#usize xs ys
    (by simpa [suffix] using hl) (by simpa [suffix] using hr)
  rw [exact_pairs _ xs ys hx hy, cartesian_perm _ px py] at vt
  exact ⟨t, run, vt⟩

private abbrev Pair := Usize × Usize

private def collectPairs : Callback (List Pair) :=
  ⟨⟨fun _ _ => .ok ()⟩, fun acc pair => .ok ((), pair :: acc)⟩

private def indicator (p : Pair) (i j : Usize) : Nat :=
  if (i, j) == p then 1 else 0

private def matchesFor (x : Row) (ys : List Row) :=
  ys.filterMap fun y => if hit x y then some (x.occurrence, y.occurrence) else none

private theorem count_matches (p : Pair) (x : Row) (ys : List Row) :
    (matchesFor x ys).count p =
      total (fun y => if hit x y then weight (indicator p) x y else 0) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : hit x y <;>
      simp [matchesFor, h, List.count_cons, total, weight, indicator, Nat.add_comm] at ih ⊢ <;>
      exact ih

private theorem count_pairs (p : Pair) (xs ys : List Row) :
    (xs.flatMap fun x => matchesFor x ys).count p = cartesian (weight (indicator p)) xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.count_append, ih, count_matches]
    rfl

theorem refines :
    (∀ a b : Closed, pivot a b = .ok (choose a b)) ∧
    (∀ start limit : U64, reached start limit = .ok (inside start limit)) ∧
    Weighted ∧
    (∀ (left right : Rows) (xs ys us vs : List Row),
      left.val = xs.map encode → right.val = ys.map encode →
      ordered 0 xs → ordered 0 ys → xs.Perm us → ys.Perm vs →
      ∃ out, traverse collectPairs left right [] = .ok out ∧
        out.Perm (us.flatMap fun x => matchesFor x vs)) := by
  refine ⟨choose_ok, reached_ok, weighted, ?_⟩
  intro left right xs ys us vs hl hr hx hy px py
  have applyWeight (p : Pair) := weighted collectPairs (List.count p) (indicator p)
    (by intro s x y; exact ⟨_, rfl, List.count_cons⟩) left right [] xs ys us vs hl hr hx hy px py
  obtain ⟨out, run, _⟩ := applyWeight (0#usize, 0#usize)
  refine ⟨out, run, List.perm_iff_count.mpr ?_⟩
  intro p
  obtain ⟨other, eq, val⟩ := applyWeight p
  rw [run] at eq
  have same : out = other := by simpa using eq
  rw [same]
  simpa only [List.count_nil, Nat.zero_add, count_pairs] using val
