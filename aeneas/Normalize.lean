import Extracted

open Aeneas Aeneas.Std Extracted Extracted.summary

private abbrev Terminal := AnonymousTerminal

private def hits (a : Terminal) (label : Label) (unit : Nat) : Prop :=
  a.label = label ∧ a.query.start.val ≤ unit ∧ unit < a.query.«end».val

private def precedes (a b : Terminal) : Prop :=
  a.label = b.label → a.query.start.val ≤ b.query.start.val

private theorem compare_labels (a b : Label) :
    let test := core.cmp.PartialEq.ne.trait_default Label.Insts.CoreCmpPartialEqLabel b a
    (a = b ∧ test = .ok false) ∨ (a ≠ b ∧ test = .ok true) := by
  obtain ⟨x, d⟩ := a
  obtain ⟨y, e⟩ := b
  cases x <;> cases y <;> cases d <;> cases e <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Label.Insts.CoreCmpPartialEqLabel.eq, Alignment.read_discriminant, Derivation.read_discriminant,
      Alignment.Insts.CoreCmpPartialEqAlignment.eq, Derivation.Insts.CoreCmpPartialEqDerivation.eq]

private def step (a b : Terminal) (merged : Bool) (kept : Terminal) : Prop :=
  (merged = true ↔ a.label = b.label ∧ b.query.start.val ≤ a.query.«end».val) ∧
  (merged = false → kept = a) ∧
  kept.label = a.label ∧ kept.query.start = a.query.start ∧
  (merged = true → ∀ e i, hits kept e i ↔ hits a e i ∨ hits b e i)

private theorem merge_exact (a b : Terminal) (h : precedes a b) :
    ∃ merged kept, a.merge b = .ok (merged, kept) ∧ step a b merged kept := by
  rcases compare_labels a.label b.label with ⟨eq, same⟩ | ⟨ne, diff⟩
  · specialize h eq
    simp [AnonymousTerminal.merge, same]
    split_ifs <;> simp [step, hits, eq] <;> grind
  · simp [AnonymousTerminal.merge, diff, step, ne]

-- The candidate is merged into the last retained row.
private def scan : Terminal → List Terminal → Result (List Terminal)
  | a, [] => .ok [a]
  | a, b :: bs => do
    let (merged, kept) ← a.merge b
    if merged then scan kept bs
    else
      let rest ← scan b bs
      .ok (kept :: rest)

private def covers (xs : List Terminal) (e : Label) (i : Nat) : Prop :=
  ∃ a ∈ xs, hits a e i

private theorem covers_cons (a : Terminal) (xs : List Terminal) (e : Label) (i : Nat) :
    covers (a :: xs) e i ↔ hits a e i ∨ covers xs e i := by
  simp [covers]

private theorem scan_exact (a : Terminal) (xs : List Terminal)
    (h : (a :: xs).Pairwise precedes) :
    ∃ out, scan a xs = .ok out ∧ ∀ e i, covers out e i ↔ covers (a :: xs) e i := by
  induction xs generalizing a with
  | nil => exact ⟨[a], rfl, fun _ _ => Iff.rfl⟩
  | cons b bs ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp h
    obtain ⟨merged, kept, hm, _, refused, label, start, union⟩ :=
      merge_exact a b (ha b (by simp))
    cases merged with
    | false =>
      obtain ⟨out, ho, exactOut⟩ := ih b hb
      refine ⟨a :: out, by simp [scan, hm, refused rfl, ho], ?_⟩
      intro e i
      rw [covers_cons, covers_cons a, exactOut]
    | true =>
      have sorted : (kept :: bs).Pairwise precedes := by
        refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hb).2⟩
        intro c hc
        unfold precedes
        rw [label, start]
        exact ha c (List.mem_cons_of_mem _ hc)
      obtain ⟨out, ho, exactOut⟩ := ih kept sorted
      refine ⟨out, by simp [scan, hm, ho], ?_⟩
      intro e i
      rw [exactOut, covers_cons, union rfl, covers_cons, covers_cons, or_assoc]

private def dedup : List Terminal → Result (List Terminal)
  | [] => .ok []
  | a :: xs => scan a xs

private theorem success {α : Type} {m : Result α} {p : WP.Post α} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

private theorem compact_loop_exact (out : Slice Terminal) (write read : Usize)
    (a : Terminal) (xs : List Terminal)
    (before : write.val < read.val) (room : read.val ≤ out.val.length)
    (atWrite : out.val[write.val]? = some a) (unread : out.val.drop read.val = xs)
    (order : (a :: xs).Pairwise precedes) :
    ∃ rows last retained,
      AnonymousTerminal.compact_loop out write read = .ok (rows, last) ∧
      last.val < rows.val.length ∧
      rows.val.take (last.val + 1) = out.val.take write.val ++ retained ∧
      scan a xs = .ok retained := by
  induction xs generalizing out write read a with
  | nil =>
    have wBound : write.val < out.val.length := by omega
    have wa : out.val[write.val] = a := by
      simpa [List.getElem?_eq_getElem wBound] using atWrite
    have endOfRows := List.drop_eq_nil_iff.mp unread
    have stop : ¬ read < out.len := by
      change ¬ read.val < out.len.val
      rw [Slice.len_val]
      change ¬ read.val < out.val.length
      omega
    refine ⟨out, write, [a], ?_, wBound, ?_, rfl⟩
    · unfold AnonymousTerminal.compact_loop
      rw [loop.eq_1]
      simp [AnonymousTerminal.compact_loop.body, stop]
    · rw [List.take_succ_eq_append_getElem wBound, wa]
  | cons b bs ih =>
    have wBound : write.val < out.val.length := by omega
    have wa : out.val[write.val] = a := by
      simpa [List.getElem?_eq_getElem wBound] using atWrite
    have rBound : read.val < out.val.length := by
      by_contra! ge
      simp [List.drop_eq_nil_of_le ge] at unread
    have more : read < out.len := by
      change read.val < out.len.val
      rwa [Slice.len_val]
    rw [List.drop_eq_getElem_cons rBound, List.cons.injEq] at unread
    have load (i : Usize) (x : Terminal) (h : out.val[i.val]? = some x) :
        out.index_usize i = .ok x := by simp [Slice.index_usize, h]
    have readNext := load read b (by simp [List.getElem?_eq_getElem rBound, unread.1])
    have readPrev := load write a atWrite
    have ⟨read', incRead, rVal⟩ := success (Usize.add_spec (x := read) (y := 1#usize)
      (by change _ + 1 ≤ Usize.max; have := out.length_ineq; omega))
    change read'.val = read.val + 1 at rVal
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp order
    obtain ⟨merged, kept, hm, _, refused, label, start, _⟩ :=
      merge_exact a b (ha b (by simp))
    cases merged with
    | false =>
      have same := refused rfl
      have unchanged : out.set write a = out := by
        apply Slice.ext
        simp [Slice.set_val_eq, ← wa, List.set_getElem_self wBound]
      have ⟨write', incWrite, wVal⟩ := success (Usize.add_spec (x := write) (y := 1#usize)
        (by change _ + 1 ≤ Usize.max; have := out.length_ineq; omega))
      change write'.val = write.val + 1 at wVal
      have w'Bound : write'.val < out.val.length := by omega
      let next := out.set write' b
      have nextLen : next.val.length = out.val.length := by simp [next, Slice.set_val_eq]
      have nextAt : next.val[write'.val]? = some b := by
        have bound : write'.val < next.val.length := by omega
        rw [List.getElem?_eq_getElem bound]
        simp [next, Slice.set_val_eq]
      have nextRest : next.val.drop read'.val = bs := by
        simp only [next, Slice.set_val_eq, List.drop_set, rVal,
          ite_eq_left (show write'.val < read.val + 1 by omega), unread.2]
      obtain ⟨rows, last, retained, run, bound, exactRows, scanRun⟩ :=
        ih next write' read' b (by omega) (by omega) nextAt nextRest hb
      refine ⟨rows, last, a :: retained, ?_, bound, ?_, by simp [scan, hm, same, scanRun]⟩
      · unfold AnonymousTerminal.compact_loop at run ⊢
        rw [loop.eq_1]
        by_cases indices : write'.val = read.val
        · have eq : write' = read := by scalar_tac
          have nextEq : next = out := by
            dsimp [next]
            apply Slice.ext
            simp [eq, Slice.set_val_eq, ← unread.1, List.set_getElem_self rBound]
          simpa [AnonymousTerminal.compact_loop.body, more, Slice.index_mut_usize, readNext,
            readPrev, hm, same, unchanged, incRead, incWrite, indices, nextEq] using run
        · have atNext := load write' out.val[write'.val] (List.getElem?_eq_getElem w'Bound)
          obtain ⟨_, update, rfl⟩ := success (Slice.update_spec out write' b w'Bound)
          simpa [AnonymousTerminal.compact_loop.body, more, Slice.index_mut_usize, readNext,
            readPrev, hm, same, unchanged, incRead, incWrite, indices, atNext, update, next] using run
      · rw [exactRows]
        have taken : next.val.take write'.val = out.val.take write'.val := by
          simp [next, Slice.set_val_eq, List.take_set, List.set_eq_of_length_le]
        rw [taken, wVal, List.take_succ_eq_append_getElem wBound, wa, List.append_assoc]
        rfl
    | true =>
      let next := out.set write kept
      have nextLen : next.val.length = out.val.length := by simp [next, Slice.set_val_eq]
      have nextAt : next.val[write.val]? = some kept := by
        have bound : write.val < next.val.length := by omega
        rw [List.getElem?_eq_getElem bound]
        simp [next, Slice.set_val_eq]
      have nextRest : next.val.drop read'.val = bs := by
        simp only [next, Slice.set_val_eq, List.drop_set, rVal,
          ite_eq_left (show write.val < read.val + 1 by omega), unread.2]
      have sorted : (kept :: bs).Pairwise precedes := by
        refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hb).2⟩
        intro c hc
        unfold precedes
        rw [label, start]
        exact ha c (List.mem_cons_of_mem _ hc)
      obtain ⟨rows, last, retained, run, bound, exactRows, scanRun⟩ :=
        ih next write read' kept (by omega) (by omega) nextAt nextRest sorted
      refine ⟨rows, last, retained, ?_, bound, ?_, by simp [scan, hm, scanRun]⟩
      · unfold AnonymousTerminal.compact_loop at run ⊢
        rw [loop.eq_1]
        simpa [AnonymousTerminal.compact_loop.body, more, Slice.index_mut_usize, readNext,
          readPrev, hm, incRead, next] using run
      · rw [exactRows]
        simp [next, Slice.set_val_eq, List.take_set, List.set_eq_of_length_le]

private theorem compact_exact (xs : Slice Terminal) (order : xs.val.Pairwise precedes) :
    ∃ len ys, AnonymousTerminal.compact xs = .ok (len, ys) ∧
      len.val ≤ ys.val.length ∧ dedup xs.val = .ok (ys.val.take len.val) := by
  cases shape : xs.val with
  | nil => exact ⟨0#usize, xs, by simp [AnonymousTerminal.compact, core.slice.Slice.is_empty, shape],
      by simp, by simp [shape, dedup]⟩
  | cons a xs' =>
    have room : 1 ≤ xs.val.length := by simp [shape]
    obtain ⟨rows, last, retained, run, bound, exactRows, scanRun⟩ :=
      compact_loop_exact xs 0#usize 1#usize a xs' (by decide) room
        (by simp [shape]) (by simp [shape]) (shape ▸ order)
    obtain ⟨len, inc, hlen⟩ := success (Usize.add_spec (x := last) (y := 1#usize)
      (by change _ + 1 ≤ Usize.max; have := rows.length_ineq; omega))
    change len.val = last.val + 1 at hlen
    refine ⟨len, rows, ?_, by omega, ?_⟩
    · simp [AnonymousTerminal.compact, core.slice.Slice.is_empty, shape, run, inc]
    · simp [shape, dedup, scanRun, hlen, exactRows]

theorem refines :
    (∀ a b : Terminal, precedes a b →
      ∃ merged kept, a.merge b = .ok (merged, kept) ∧ step a b merged kept) ∧
    (∀ (xs : List Terminal) (sorted : Slice Terminal), xs.Perm sorted.val →
      sorted.val.Pairwise precedes →
      ∃ len rows, AnonymousTerminal.compact sorted = .ok (len, rows) ∧
        len.val ≤ rows.val.length ∧ dedup sorted.val = .ok (rows.val.take len.val) ∧
        ∀ e i, covers (rows.val.take len.val) e i ↔ covers xs e i) := by
  refine ⟨merge_exact, ?_⟩
  intro xs sorted perm order
  obtain ⟨len, rows, run, bound, exactPrefix⟩ := compact_exact sorted order
  refine ⟨len, rows, run, bound, exactPrefix, ?_⟩
  suffices ∀ e i, covers (rows.val.take len.val) e i ↔ covers sorted.val e i by
    simpa only [covers, perm.mem_iff] using this
  cases shape : sorted.val with
  | nil =>
    have : rows.val.take len.val = [] := by simpa [shape, dedup] using exactPrefix.symm
    simp [this]
  | cons a bs =>
    obtain ⟨retained, scanned, coversOut⟩ := scan_exact a bs (shape ▸ order)
    have : rows.val.take len.val = retained := by
      simpa [shape, dedup, scanned] using exactPrefix.symm
    simpa [this] using coversOut
