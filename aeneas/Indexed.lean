import Extracted

open Aeneas.Std Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function Extracted.summary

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
    (∀ {B S : Type} (emit : FnMut S (A × B) Unit) (right : Slice B) (x y : Usize) (s : S)
      (hx : x.val < items.val.length) (hy : y.val < right.val.length),
      emit_at emit items right x y s = do
        let (_, t) ← emit.call_mut s (items.val[x.val], right.val[y.val])
        .ok t) ∧
    (∃ out, indexed cb items project = .ok out ∧
      readRows out = (items.val.map f).zipIdx ∧
      ∀ sorted, out.val.Perm sorted → ∀ r ∈ sorted,
        ∃ h : r.2.val < items.val.length, r.1 = f (items.val[r.2.val]'h)) := by
  constructor
  · intro B S emit right x y s hx hy
    simp [emit_at, Slice.index_usize, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
  obtain ⟨out, run, result⟩ := build cb items project f total
    (Vec.with_capacity _ items.len) 0#usize items.val rfl rfl
  have exactRows : readRows out = (items.val.map f).zipIdx := result
  refine ⟨out, run, exactRows, ?_⟩
  intro sorted perm r hr
  have mem : (r.1, r.2.val) ∈ readRows out := List.mem_map_of_mem (perm.mem_iff.mpr hr)
  rw [exactRows] at mem
  have bound : r.2.val < items.val.length := by simpa using (List.mem_zipIdx mem).2.1
  exact ⟨bound, by simpa using (List.mem_zipIdx mem).2.2⟩
