import Extracted

open Aeneas.Std Extracted.summary

namespace Indexed

open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function

private abbrev Closed := U64 × U64
private abbrev Rows := Vec (Closed × Usize)
private def readRows (rows : Rows) := rows.val.map fun r => (r.1, r.2.val)

private theorem success {α : Type} {m : Result α} {p : WP.Post α} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

variable {A F : Type} (cb : Fn F A Closed) (items : Slice A) (project : F)
  (f : A → Closed) (total : ∀ x ∈ items.val, cb.call project x = .ok (f x))

include total

private theorem build (rows : Rows) (i : Usize) (xs : List A)
    (len : rows.val.length = i.val) (rest : items.val.drop i.val = xs) :
    ∃ out, indexed_loop cb items project rows i = .ok out ∧
      readRows out = readRows rows ++ (xs.map f).zipIdx i.val := by
  induction xs generalizing rows i with
  | nil =>
    have ge := List.drop_eq_nil_iff.mp rest
    have stop : ¬ i < items.len := by
      change ¬ i.val < items.len.val
      rw [Slice.len_val]
      exact Nat.not_lt.mpr ge
    refine ⟨rows, ?_, by simp⟩
    unfold indexed_loop
    rw [loop.eq_1]
    simp [indexed_loop.body, stop]
  | cons x xs ih =>
    have lt : i.val < items.val.length := by
      by_contra! ge
      simp [List.drop_eq_nil_of_le ge] at rest
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at rest
    have more : i < items.len := by
      change i.val < items.len.val
      rw [Slice.len_val]
      exact lt
    have idx : items.index_usize i = .ok x := by
      simp [Slice.index_usize, List.getElem?_eq_getElem lt, rest.1]
    have call := total x (rest.1 ▸ List.getElem_mem lt)
    have room := Nat.lt_of_lt_of_le lt items.length_ineq
    obtain ⟨next, push, appended⟩ := success (Vec.push_spec rows (f x, i) (len ▸ room))
    obtain ⟨j, add, inc⟩ := success (Usize.add_spec (x := i) (y := 1#usize) room)
    change j.val = i.val + 1 at inc
    obtain ⟨out, run, result⟩ := ih next j (by simp [appended, len, inc]) (by rw [inc]; exact rest.2)
    refine ⟨out, ?_, ?_⟩
    · unfold indexed_loop at run ⊢
      rw [loop.eq_1]
      simpa [indexed_loop.body, more, idx, call, push, add] using run
    · rw [result]
      simp [readRows, appended, inc]

theorem refines :
    ∃ out, indexed cb items project = .ok out ∧
      readRows out = (items.val.map f).zipIdx ∧
      ∀ sorted, out.val.Perm sorted → ∀ r ∈ sorted,
        ∃ h : r.2.val < items.val.length, r.1 = f (items.val[r.2.val]'h) := by
  obtain ⟨out, run, result⟩ := build cb items project f total
    (Vec.with_capacity _ items.len) 0#usize items.val rfl rfl
  have exactRows : readRows out = (items.val.map f).zipIdx := result
  refine ⟨out, run, exactRows, ?_⟩
  intro sorted perm r hr
  have mem : (r.1, r.2.val) ∈ readRows out := List.mem_map_of_mem (perm.mem_iff.mpr hr)
  rw [exactRows] at mem
  have bound : r.2.val < items.val.length := by simpa using (List.mem_zipIdx mem).2.1
  exact ⟨bound, by simpa using (List.mem_zipIdx mem).2.2⟩

end Indexed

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

private def overlaps (x y : Closed) : Prop :=
  x.1.val ≤ y.2.val ∧ y.1.val ≤ x.2.val

private instance (x y : Closed) : Decidable (overlaps x y) := by unfold overlaps; infer_instance

private def hit (x y : Row) : Prop := overlaps x.span y.span

private instance (x y : Row) : Decidable (hit x y) := inferInstanceAs (Decidable (overlaps _ _))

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

private abbrev Pair := Usize × Usize

private def replay {S : Type} (cb : Callback S) (s : S) : List Pair → Result S
  | [] => .ok s
  | p :: ps => do
    let (_, t) ← cb.call_mut s p
    replay cb t ps

private theorem replay_append {S : Type} (cb : Callback S) (s : S) (ps qs : List Pair) :
    replay cb s (ps ++ qs) = (do let t ← replay cb s ps; replay cb t qs) := by
  induction ps generalizing s with
  | nil => simp [replay]
  | cons p ps ih =>
    simp [replay]
    congr 1
    funext ⟨_, t⟩
    exact ih t

private def tally (w : Usize → Usize → Nat) (ps : List Pair) :=
  (ps.map fun p => w p.1 p.2).sum

private theorem scan (x y : Usize) (limit : U64) (side : Bool)
    (rows : Rows) (k : Usize) (xs : List Row) (h : suffix rows k xs) :
    ∃ ps, (∀ w, tally w ps = visit limit
        (fun a => if side then w x a.occurrence else w a.occurrence y) xs) ∧
      ∀ {S : Type} (cb : Callback S) (s : S),
        traverse_loop0_loop0 cb s x y rows k limit side = replay cb s ps := by
  induction xs generalizing k with
  | nil =>
    refine ⟨[], fun _ => rfl, ?_⟩
    intro S cb s
    unfold traverse_loop0_loop0
    rw [loop.eq_1]
    simp [traverse_loop0_loop0.body, exhausted h, replay]
  | cons a rest ih =>
    obtain ⟨id, ⟨lo, hi⟩, valid⟩ := a
    obtain ⟨lt, idx, j, add, tail⟩ := advance h
    by_cases hit : inside lo limit = true
    · obtain ⟨ps, count, run⟩ := ih j tail
      refine ⟨(if side then (x, id) else (id, y)) :: ps, ?_, ?_⟩
      · intro w
        have eq := count w
        unfold tally at eq
        cases side <;> simp [visit, hit, tally, eq]
      · intro S cb s
        unfold traverse_loop0_loop0 at run ⊢
        rw [loop.eq_1]
        simp only [traverse_loop0_loop0.body] at run ⊢
        cases side <;> simp [lt, idx, encode, reached_ok, hit, add, replay] <;>
          congr 1 <;> funext ⟨_, t⟩ <;> simpa [reached_ok] using run cb t
    · refine ⟨[], by simp [visit, hit, tally], ?_⟩
      intro S cb s
      unfold traverse_loop0_loop0
      rw [loop.eq_1]
      simp [traverse_loop0_loop0.body, lt, idx, encode, reached_ok, hit, replay]

private def weight (w : Usize → Usize → Nat) (x y : Row) := w x.occurrence y.occurrence

private theorem run_sweep (left right : Rows) (i j : Usize)
    (xs ys : List Row) (hx : suffix left i xs) (hy : suffix right j ys) :
    ∃ ps, (∀ w, tally w ps = sweep (weight w) xs ys) ∧
      ∀ {S : Type} (cb : Callback S) (s : S),
        traverse_loop0 cb left right s i j = replay cb s ps := by
  cases xs with
  | nil =>
    refine ⟨[], fun _ => by rw [sweep]; rfl, ?_⟩
    intro S cb s
    unfold traverse_loop0
    rw [loop.eq_1]
    simp [traverse_loop0.body, exhausted hx, replay]
  | cons x xs =>
    obtain ⟨li, xi, i', ai, tx⟩ := advance hx
    cases ys with
    | nil =>
      refine ⟨[], fun _ => by rw [sweep]; rfl, ?_⟩
      intro S cb s
      unfold traverse_loop0
      rw [loop.eq_1]
      simp [traverse_loop0.body, li, exhausted hy, replay]
    | cons y ys =>
      obtain ⟨lj, yj, j', aj, ty⟩ := advance hy
      cases e : choose x.span y.span with
      | Left limit =>
        obtain ⟨ps, vp, first⟩ := scan x.occurrence y.occurrence limit true right j _ hy
        obtain ⟨qs, vq, rest⟩ := run_sweep left right i' j xs (y :: ys) tx hy
        refine ⟨ps ++ qs, ?_, ?_⟩
        · intro w
          rw [sweep, e, ← vq]
          have eq := vp w
          unfold tally at eq
          simp only [tally, List.map_append, List.sum_append, eq]
          rfl
        · intro S cb s
          unfold traverse_loop0 at rest ⊢
          rw [loop.eq_1, replay_append]
          simp only [traverse_loop0.body] at rest ⊢
          simp [li, lj, xi, yj, encode, choose_ok, e, ai, first]
          congr 1
          funext t
          simpa [choose_ok] using rest cb t
      | Right limit =>
        obtain ⟨ps, vp, first⟩ := scan x.occurrence y.occurrence limit false left i _ hx
        obtain ⟨qs, vq, rest⟩ := run_sweep left right i j' (x :: xs) ys hx ty
        refine ⟨ps ++ qs, ?_, ?_⟩
        · intro w
          rw [sweep, e, ← vq]
          have eq := vp w
          unfold tally at eq
          simp only [tally, List.map_append, List.sum_append, eq]
          rfl
        · intro S cb s
          unfold traverse_loop0 at rest ⊢
          rw [loop.eq_1, replay_append]
          simp only [traverse_loop0.body] at rest ⊢
          simp [li, lj, xi, yj, encode, choose_ok, e, aj, first]
          congr 1
          funext t
          simpa [choose_ok] using rest cb t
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
  obtain ⟨ps, val, run⟩ := run_sweep left right 0#usize 0#usize xs ys
    (by simpa [suffix] using hl) (by simpa [suffix] using hr)
  rw [← cartesian_perm _ px py, ← exact_pairs _ xs ys hx hy, ← val, Extracted.summary.traverse, run]
  clear val run
  induction ps generalizing s with
  | nil => exact ⟨s, rfl, (Nat.add_zero _).symm⟩
  | cons p ps ih =>
    obtain ⟨t, call, vt⟩ := hc s p.1 p.2
    obtain ⟨u, recu, vu⟩ := ih t
    exact ⟨u, by simpa [replay, call] using recu, by simp [vu, vt, tally, Nat.add_assoc]⟩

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

private theorem reversed (ps acc : List Pair) :
    replay collectPairs acc ps = .ok (ps.reverse ++ acc) := by
  induction ps generalizing acc with
  | nil => simp [replay]
  | cons p ps ih =>
    simpa [replay, collectPairs] using ih (p :: acc)

private def collector {A B T O : Type} (J : core.ops.function.Fn O (A × B) (Option T))
    (j : O) (a : Slice A) (b : Slice B) : Callback (alloc.vec.Vec T) :=
  ⟨⟨fun _ _ => .ok ()⟩, fun out p => do
    let next ← collect_pair J a b p.1 p.2 j out
    .ok ((), next)⟩

private theorem append_matches
    {A B T O : Type} (J : core.ops.function.Fn O (A × B) (Option T))
    (j : O) (a : Slice A) (b : Slice B) (f : Pair → Option T)
    (ps : List Pair) (out : alloc.vec.Vec T)
    (join : ∀ p ∈ ps, ∃ (i : p.1.val < a.val.length) (k : p.2.val < b.val.length),
      J.call j (a.val[p.1.val]'i, b.val[p.2.val]'k) = .ok (f p))
    (room : out.val.length + (ps.filterMap f).length ≤ Usize.max) :
    ∃ final, replay (collector J j a b) out ps = .ok final ∧
      final.val = out.val ++ ps.filterMap f := by
  induction ps generalizing out with
  | nil => exact ⟨out, rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨i, k, call⟩ := join p (by simp)
    have step : collect_pair J a b p.1 p.2 j out =
        match f p with
        | none => .ok out
        | some x => alloc.vec.Vec.push out x := by
      simp [collect_pair, Slice.index_usize, List.getElem?_eq_getElem i,
        List.getElem?_eq_getElem k, call]
      cases f p <;> rfl
    have tail := fun q (hq : q ∈ ps) => join q (List.mem_cons_of_mem _ hq)
    cases h : f p with
    | none =>
      simp [h] at step room
      obtain ⟨v, run, val⟩ := ih out tail room
      exact ⟨v, by simpa [replay, collector, step] using run, by simpa [h] using val⟩
    | some x =>
      simp [h] at step room
      have fits : out.val.length + 1 ≤ Usize.max := by omega
      have push : ∃ next, alloc.vec.Vec.push out x = .ok next ∧
          next.val = out.val ++ [x] := by simp [alloc.vec.Vec.push, fits]
      obtain ⟨next, ok, eq⟩ := push
      obtain ⟨v, run, val⟩ := ih next tail (by simp [eq]; omega)
      exact ⟨v, by simpa [replay, collector, step, ok] using run, by simpa [eq, h] using val⟩

private def SweepPairs : Prop :=
    ∀ (left right : Rows) (xs ys us vs : List Row),
      left.val = xs.map encode → right.val = ys.map encode →
      ordered 0 xs → ordered 0 ys → xs.Perm us → ys.Perm vs →
      ∃ ps, ps.Perm (us.flatMap fun x => matchesFor x vs) ∧
        (∀ {S : Type} (cb : Callback S) (s : S), traverse cb left right s = replay cb s ps) ∧
        (∀ acc, traverse collectPairs left right acc = .ok (ps.reverse ++ acc)) ∧
        (∀ {A B T O : Type} (J : core.ops.function.Fn O (A × B) (Option T))
          (j : O) (a : Slice A) (b : Slice B) (f : Pair → Option T) (out : alloc.vec.Vec T),
          (∀ p ∈ us.flatMap (fun x => matchesFor x vs),
            ∃ (i : p.1.val < a.val.length) (k : p.2.val < b.val.length),
              J.call j (a.val[p.1.val]'i, b.val[p.2.val]'k) = .ok (f p)) →
          out.val.length + ((us.flatMap fun x => matchesFor x vs).filterMap f).length ≤ Usize.max →
          ∃ final, traverse (collector J j a b) left right out = .ok final ∧
            final.val = out.val ++ ps.filterMap f)

theorem sweep_pairs : SweepPairs := by
  intro left right xs ys us vs hl hr hx hy px py
  obtain ⟨ps, val, run⟩ := run_sweep left right 0#usize 0#usize xs ys
    (by simpa [suffix] using hl) (by simpa [suffix] using hr)
  have perm : ps.Perm (us.flatMap fun x => matchesFor x vs) := by
    apply List.perm_iff_count.mpr
    intro p
    rw [count_pairs, ← cartesian_perm _ px py, ← exact_pairs _ xs ys hx hy, ← val]
    clear val run
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      simp [List.count_cons, tally, indicator, Nat.add_comm] at ih ⊢
      exact ih
  refine ⟨ps, perm, fun cb s => run cb s,
    fun acc => (run collectPairs acc).trans (reversed ps acc), ?_⟩
  intro A B T O J j a b f out join room
  rw [Extracted.summary.traverse, run]
  exact append_matches J j a b f ps out
    (fun p hp => join p (perm.mem_iff.mp hp))
    (by rw [(perm.filterMap f).length_eq]; exact room)

private def liftRow (r : Closed × Usize) (h : r.1.1.val ≤ r.1.2.val) : Row :=
  ⟨r.2, r.1, h⟩

private def liftRows (rs : List (Closed × Usize)) (h : ∀ r ∈ rs, r.1.1.val ≤ r.1.2.val) :=
  rs.pmap liftRow h

private theorem encode_lift (rs : List (Closed × Usize))
    (h : ∀ r ∈ rs, r.1.1.val ≤ r.1.2.val) : (liftRows rs h).map encode = rs := by
  simp [liftRows, List.map_pmap, encode, liftRow]

private theorem ordered_of_pairwise (xs : List Row) (lo : Nat)
    (first : ∀ x ∈ xs, lo ≤ x.span.1.val)
    (sorted : xs.Pairwise (fun a b => a.span.1.val ≤ b.span.1.val)) :
    ordered lo xs := by
  induction xs generalizing lo with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    exact ⟨first x (by simp), ih _ head tail⟩

private theorem ordered_lift (rs : List (Closed × Usize))
    (h : ∀ r ∈ rs, r.1.1.val ≤ r.1.2.val)
    (sorted : rs.Pairwise (fun a b => a.1.1.val ≤ b.1.1.val)) :
    ordered 0 (liftRows rs h) := by
  apply ordered_of_pairwise _ _ (fun _ _ => Nat.zero_le _)
  rw [← encode_lift rs h, List.pairwise_map] at sorted
  exact sorted

private def payload {A : Type} (items : Slice A) (r : Row) :=
  (items.val[r.occurrence.val]?, r.span)

private theorem payload_lift {A : Type} (items : Slice A) (f : A → Closed)
    (rs : List (Closed × Usize)) (h : ∀ r ∈ rs, r.1.1.val ≤ r.1.2.val)
    (exactRows : rs.map (fun r => (r.1, r.2.val)) = (items.val.map f).zipIdx) :
    (liftRows rs h).map (payload items) = items.val.map (fun x => (some x, f x)) := by
  let read (r : Closed × Nat) := (items.val[r.2]?, r.1)
  have lifted : (liftRows rs h).map (payload items) =
      (rs.map (fun r => (r.1, r.2.val))).map read := by
    rw [List.map_map]
    have eq : (liftRows rs h).map (payload items) =
        ((liftRows rs h).map encode).map (fun r => read (r.1, r.2.val)) := by
      rw [List.map_map]
      rfl
    rw [eq, encode_lift]
    rfl
  rw [lifted, exactRows, List.zipIdx_map, List.map_map]
  calc
    _ = items.val.zipIdx.map (fun r => (some r.1, f r.1)) := by
      apply List.map_congr_left
      intro r hr
      simp [read, List.mem_zipIdx_iff_getElem?.mp hr]
    _ = _ := by
      calc
        _ = (items.val.zipIdx.map Prod.fst).map (fun x => (some x, f x)) := by rw [List.map_map]; rfl
        _ = _ := by rw [List.zipIdx_map_fst]

private def product {A B T : Type} (xs : List A) (ys : List B)
    (f : A → Closed) (g : B → Closed) (join : A → B → Option T) :=
  xs.flatMap fun x => ys.filterMap fun y => if overlaps (f x) (g y) then join x y else none

private def atPair {A B T : Type} (a : Slice A) (b : Slice B)
    (join : A → B → Option T) (p : Pair) : Option T := do
  let x ← a.val[p.1.val]?
  let y ← b.val[p.2.val]?
  join x y

private theorem collect_product {A B T : Type} (a : Slice A) (b : Slice B)
    (join : A → B → Option T) (f : A → Closed) (g : B → Closed) (xs ys : List Row)
    (px : xs.map (payload a) = a.val.map (fun x => (some x, f x)))
    (py : ys.map (payload b) = b.val.map (fun y => (some y, g y))) :
    (xs.flatMap fun x => matchesFor x ys).filterMap (atPair a b join) =
      product a.val b.val f g join := by
  let read (x : Option A × Closed) (y : Option B × Closed) : Option T := do
    let u ← x.1
    let v ← y.1
    join u v
  have eq : (xs.flatMap fun x => matchesFor x ys).filterMap (atPair a b join) =
      product (xs.map (payload a)) (ys.map (payload b)) Prod.snd Prod.snd read := by
    simp only [product, List.flatMap_map, List.filterMap_map, Function.comp_apply,
      List.filterMap_flatMap]
    congr 1
    funext x
    simp only [matchesFor, List.filterMap_filterMap]
    congr 1
    funext y
    change (if hit x y then some (x.occurrence, y.occurrence) else none).bind
        (atPair a b join) = if overlaps x.span y.span then read (payload a x) (payload b y) else none
    by_cases h : overlaps x.span y.span <;> simp [hit, h, read, atPair, payload]
  rw [eq, px, py]
  simp [product, List.flatMap_map, List.filterMap_map, read]

theorem refines :
    (∀ a b : Closed, pivot a b = .ok (choose a b)) ∧
    (∀ start limit : U64, reached start limit = .ok (inside start limit)) ∧
    Weighted ∧
    (∀ {A B T O : Type} (J : core.ops.function.Fn O (A × B) (Option T)) (j : O)
        (a : Slice A) (b : Slice B) (i k : Usize) (out : alloc.vec.Vec T)
        (x : i.val < a.val.length) (y : k.val < b.val.length),
      collect_pair J a b i k j out = do
        let r ← J.call j (a.val[i.val], b.val[k.val])
        match r with
        | none => .ok out
        | some v => alloc.vec.Vec.push out v) ∧
    SweepPairs ∧
    (∀ {A B T F G O : Type} (P : core.ops.function.Fn F A Closed)
      (Q : core.ops.function.Fn G B Closed) (J : core.ops.function.Fn O (A × B) (Option T))
      (a : Slice A) (b : Slice B) (p : F) (q : G) (j : O)
      (f : A → Closed) (g : B → Closed) (join : A → B → Option T) (out : alloc.vec.Vec T),
      (∀ x ∈ a.val, P.call p x = .ok (f x)) →
      (∀ y ∈ b.val, Q.call q y = .ok (g y)) →
      (∀ x ∈ a.val, (f x).1.val ≤ (f x).2.val) →
      (∀ y ∈ b.val, (g y).1.val ≤ (g y).2.val) →
      (∀ x ∈ a.val, ∀ y ∈ b.val, overlaps (f x) (g y) → J.call j (x, y) = .ok (join x y)) →
      out.val.length + (product a.val b.val f g join).length ≤ Usize.max →
      ∃ left right, indexed P a p = .ok left ∧ indexed Q b q = .ok right ∧
        ∀ (ls rs : Rows), left.val.Perm ls.val → right.val.Perm rs.val →
          ls.val.Pairwise (fun x y => x.1.1.val ≤ y.1.1.val) →
          rs.val.Pairwise (fun x y => x.1.1.val ≤ y.1.1.val) →
          ∃ final added, traverse (collector J j a b) ls rs out = .ok final ∧
            final.val = out.val ++ added ∧ added.Perm (product a.val b.val f g join)) := by
  refine ⟨choose_ok, reached_ok, weighted, ?_, sweep_pairs, ?_⟩
  · intro A B T O J j a b i k out x y
    simp [collect_pair, Slice.index_usize, List.getElem?_eq_getElem x, List.getElem?_eq_getElem y]
    congr 1
  intro A B T F G O P Q J a b p q j f g join out projectA projectB validA validB call room
  obtain ⟨left, runA, exactA, getA⟩ := Indexed.refines P a p f projectA
  obtain ⟨right, runB, exactB, getB⟩ := Indexed.refines Q b q g projectB
  refine ⟨left, right, runA, runB, ?_⟩
  intro ls rs permA permB sortA sortB
  have boundsA : ∀ r ∈ ls.val, r.1.1.val ≤ r.1.2.val := by
    intro r hr
    obtain ⟨k, span⟩ := getA ls.val permA r hr
    rw [span]
    exact validA _ (List.getElem_mem k)
  have boundsB : ∀ r ∈ rs.val, r.1.1.val ≤ r.1.2.val := by
    intro r hr
    obtain ⟨k, span⟩ := getB rs.val permB r hr
    rw [span]
    exact validB _ (List.getElem_mem k)
  let xs := liftRows ls.val boundsA
  let ys := liftRows rs.val boundsB
  let us := liftRows left.val (fun r hr => boundsA r (permA.mem_iff.mp hr))
  let vs := liftRows right.val (fun r hr => boundsB r (permB.mem_iff.mp hr))
  obtain ⟨ps, perm, _, _, collect⟩ := sweep_pairs ls rs xs ys us vs
    (encode_lift ..).symm (encode_lift ..).symm
    (ordered_lift _ _ sortA) (ordered_lift _ _ sortB)
    (permA.symm.pmap liftRow) (permB.symm.pmap liftRow)
  have expected := collect_product a b join f g us vs
    (payload_lift _ _ _ _ exactA) (payload_lift _ _ _ _ exactB)
  have joinOk : ∀ r ∈ us.flatMap (fun x => matchesFor x vs),
      ∃ (i : r.1.val < a.val.length) (k : r.2.val < b.val.length),
        J.call j (a.val[r.1.val]'i, b.val[r.2.val]'k) = .ok (atPair a b join r) := by
    intro r hr
    obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨y, hy, hitPair⟩ := List.mem_filterMap.mp hr
    obtain ⟨intersects, rfl⟩ : hit x y ∧ r = (x.occurrence, y.occurrence) := by
      split at hitPair
      · rename_i yes
        exact ⟨yes, (Option.some.inj hitPair).symm⟩
      · contradiction
    have mx : encode x ∈ left.val :=
      (show us.map encode = left.val from encode_lift ..) ▸ List.mem_map_of_mem hx
    have my : encode y ∈ right.val :=
      (show vs.map encode = right.val from encode_lift ..) ▸ List.mem_map_of_mem hy
    obtain ⟨i, spanA⟩ := getA left.val List.Perm.rfl (encode x) mx
    obtain ⟨k, spanB⟩ := getB right.val List.Perm.rfl (encode y) my
    change x.occurrence.val < a.val.length at i
    change y.occurrence.val < b.val.length at k
    change x.span = f (a.val[x.occurrence.val]'i) at spanA
    change y.span = g (b.val[y.occurrence.val]'k) at spanB
    have overlap : overlaps (f a.val[x.occurrence.val]) (g b.val[y.occurrence.val]) := by
      rw [← spanA, ← spanB]
      exact intersects
    exact ⟨i, k, by
      simpa [atPair, List.getElem?_eq_getElem i, List.getElem?_eq_getElem k] using
        call _ (List.getElem_mem i) _ (List.getElem_mem k) overlap⟩
  obtain ⟨final, run, value⟩ := collect J j a b (atPair a b join) out joinOk
    (by rw [expected]; exact room)
  refine ⟨final, ps.filterMap _, run, value, ?_⟩
  rw [← expected]
  exact perm.filterMap _
