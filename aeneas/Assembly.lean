import Extracted
import Marque.Blocks
import Marque.Runs
import Marque.Summary

open Aeneas.Std Extracted.trace Extracted.history
open Extracted.summary hiding Summary
open Marque hiding cuts links
open Aeneas.Std.alloc.vec Aeneas.Std.core.ops.function

variable {u : Type} (A B C D : Version u)

private def label (e : Extracted.Label) : Label :=
  ⟨match e.alignment with
   | .Copied => .copied
   | .Aligned => .aligned
   | .Opaque => .opaque,
   match e.derivation with
   | .Known => .known
   | .Absent => .absent
   | .Unknown => .unknown⟩

private abbrev Range64 := core.ops.range.Range U64

private def block (b : CutBlock) : Block :=
  ⟨(b.from.1.val, b.from.2.val), (b.to.1.val, b.to.2.val), b.diagonal⟩

private def count (r : Run) : Nat :=
  if r.diagonal then 1 else if 1 < r.old then 3 else 2

private def appended (v out : Vec CutBlock) (a b : Range64) (r : Run) : Prop :=
  ∃ tail, out.val = v.val ++ tail ∧ tail.length = count r ∧
    (∀ x ∈ tail, (block x).Valid 0) ∧
    ∀ i j, (∃ x ∈ tail, (block x).denote 0 i j) ↔
      a.start.val ≤ i ∧ b.start.val ≤ j ∧ r.cuts (i - a.start.val) (j - b.start.val)

private theorem success {α : Type} {m : Result α} {p : WP.Post α} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem forward (v : Vec CutBlock) (a b : Range64) (r : Run)
    (ha : a.end.val = a.start.val + r.old) (hb : b.end.val = b.start.val + r.new)
    (room : v.val.length + count r ≤ Usize.max) :
    ∃ out, CutBlock.push_record v a b r.diagonal false = .ok out ∧ appended v out a b r := by
  cases hd : r.diagonal with
  | true =>
    have same := r.equal_width hd
    simp [count, hd] at room
    obtain ⟨out, ho, eo⟩ := success (Vec.push_spec v
      ⟨(a.start, a.end), (b.start, b.end), true⟩ (by omega))
    refine ⟨out, by simp [CutBlock.push_record, Extracted.query.axes, ho], [_], eo, ?_, ?_, ?_⟩
    · simp [count, hd]
    · simp [block, Block.Valid]; omega
    · intro i j
      simp [block, Block.denote, Run.cuts, hd]
      omega
  | false =>
    have hroom : v.val.length + 2 ≤ Usize.max := by
      simp [count, hd] at room
      split at room <;> omega
    obtain ⟨first, hf, ef⟩ := success (Vec.push_spec v
      ⟨(a.start, a.start), (b.start, b.start), true⟩ (by omega))
    obtain ⟨w, hw, ew, _⟩ := success (UScalar.sub_spec (x := a.end) (y := a.start) (by omega))
    by_cases thick : 1 < r.old
    · have gt : 1 < w.val := by omega
      have bound := a.end.hrBounds
      simp [UScalar.rMax_eq_max] at bound
      obtain ⟨lo, hl, el⟩ := success (UScalar.add_spec (x := a.start) (y := 1#u64) (by simp; omega))
      obtain ⟨hi, hh, eh, _⟩ := success (UScalar.sub_spec (x := a.end) (y := 1#u64) (by simp; omega))
      simp at el eh
      simp [count, hd, thick] at room
      obtain ⟨mid, hm, em⟩ := success (Vec.push_spec first
        ⟨(lo, hi), (b.start, b.end), false⟩ (by rw [ef]; simp; omega))
      obtain ⟨out, ho, eo⟩ := success (Vec.push_spec mid
        ⟨(a.end, a.end), (b.end, b.end), true⟩ (by rw [em, ef]; simp; omega))
      simp only [em, ef, List.append_assoc, List.cons_append, List.nil_append] at eo
      refine ⟨out, by simp [CutBlock.push_record, Extracted.query.axes, CutBlock.point, hf, hw, gt, hl, hh, hm, ho],
        [_, _, _], eo, ?_, ?_, ?_⟩
      · simp [count, hd, thick]
      · simp [block, Block.Valid]; omega
      · intro i j
        simp [block, Block.denote, Run.cuts, hd]
        omega
    · have le : ¬ 1 < w.val := by omega
      obtain ⟨out, ho, eo⟩ := success (Vec.push_spec first
        ⟨(a.end, a.end), (b.end, b.end), true⟩ (by rw [ef]; simp; omega))
      simp only [ef, List.append_assoc, List.cons_append, List.nil_append] at eo
      refine ⟨out, by simp [CutBlock.push_record, Extracted.query.axes, CutBlock.point, hf, hw, le, ho],
        [_, _], eo, ?_, ?_, ?_⟩
      · simp [count, hd, thick]
      · simp [block, Block.Valid]
      · intro i j
        simp [block, Block.denote, Run.cuts, hd]
        omega

private theorem push_cuts (v : Vec CutBlock) (source target : Range64) (r : Run) (reverse : Bool)
    (hs : source.end.val = source.start.val + r.old)
    (ht : target.end.val = target.start.val + r.new)
    (room : v.val.length + count (if reverse then r.flip else r) ≤ Usize.max) :
    ∃ out, CutBlock.push_record v source target r.diagonal reverse = .ok out ∧
      if reverse then appended v out target source r.flip else appended v out source target r := by
  cases reverse
  · exact forward v source target r hs ht room
  · have hd : r.flip.diagonal = r.diagonal := by cases r <;> rfl
    have hn : r.flip.new = r.old := by rw [Run.new, Run.flip_flip]
    simpa [CutBlock.push_record, Extracted.query.axes, hd] using forward v target source r.flip ht (by rw [hn]; exact hs) room

private def cuts (v : Vec CutBlock) : Relation (Cut A) (Cut B) :=
  fun i j => ∃ b ∈ v.val,
    (block b).denote 0 i.val j.val

private def linked (xs : List Link) (i j : Nat) (e : Label) :=
  ∃ x ∈ xs, label x.label = e ∧
    Block.denote ⟨(x.source.start.val, x.source.end.val), (x.target.start.val, x.target.end.val),
      (label x.label).alignment != .opaque⟩ 1 i j

private def terminal (xs : List AnonymousTerminal) (i : Nat) (e : Label) :=
  ∃ t ∈ xs, label t.label = e ∧ t.query.start.val ≤ i ∧ i < t.query.end.val

private def links (v : Vec Link) : Paths (Cell A) (Cell B) :=
  fun i j => linked v.val i.val j.val

private def born (v : Vec AnonymousTerminal) : Paths Unit (Cell A) :=
  fun _ j => terminal v.val j.val

private def lost (v : Vec AnonymousTerminal) : Paths (Cell A) Unit :=
  fun i _ => terminal v.val i.val

private def readRelations (x : Relations) : Summary A B :=
  ⟨cuts A B x.forward, cuts B A x.reverse, links A B x.links, born B x.born, lost A x.lost⟩

private def adds (before after : Relations) (r : Run) (source target : Range64) : Prop :=
  let s := source.start.val
  let t := target.start.val
  appended before.forward after.forward source target r ∧
  appended before.reverse after.reverse target source r.flip ∧
  (∀ i j e, linked after.links.val i j e ↔ linked before.links.val i j e ∨
    (s ≤ i ∧ t ≤ j ∧ r.links (i - s) (j - t) e)) ∧
  (∀ j e, terminal after.born.val j e ↔ terminal before.born.val j e ∨
    (t ≤ j ∧ fresh [r] (j - t) ∧ e = .one)) ∧
  (∀ i e, terminal after.lost.val i e ↔ terminal before.lost.val i e ∨
    (s ≤ i ∧ fresh [r.flip] (i - s) ∧ e = .one)) ∧
  after.links.val.length ≤ before.links.val.length + 1 ∧
  after.born.val.length ≤ before.born.val.length + 1 ∧
  after.lost.val.length ≤ before.lost.val.length + 1

set_option maxHeartbeats 1000000 in
private theorem push_edit (a : Relations) (r : Run) (s t : Range64) (e : Extracted.Label)
    (hs : s.end.val = s.start.val + r.old) (ht : t.end.val = t.start.val + r.new)
    (he : label e = r.evidence)
    (hf : a.forward.val.length + count r ≤ Usize.max)
    (hr : a.reverse.val.length + count r.flip ≤ Usize.max)
    (hl : a.links.val.length < Usize.max) (hb : a.born.val.length < Usize.max)
    (hd : a.lost.val.length < Usize.max) :
    WP.spec (a.push_edit s t r.diagonal e) (fun b => adds a b r s t) := by
  obtain ⟨f, ef, af⟩ := push_cuts a.forward s t r false hs ht hf
  obtain ⟨v, ev, av⟩ := push_cuts a.reverse s t r true hs ht hr
  simp only [Bool.false_eq_true, ite_false, ite_true] at af av
  simp [Relations.push_edit, ef, ev]
  split_ifs <;> apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by assumption)) <;>
    intro v hv <;> rw [WP.spec_ok] <;>
    simp only [adds, af, av, true_and, hv, linked, terminal, List.mem_append, or_and_right, exists_or,
      List.mem_singleton, exists_eq_left, he, Block.denote, List.length_append, List.length_cons, List.length_nil] <;>
    cases r <;> simp [Run.old, Run.new, Run.flip, Run.evidence, Run.links, Run.diagonal,
      fresh, Label.one] at * <;> grind

private def decodeClaim : Extracted.Derivation → Derivation
  | .Known => .known
  | .Absent => .absent
  | .Unknown => .unknown

private def decodeRun : Extracted.run.Run → Run
  | .Keep w => .keep (w.val.val - 1)
  | .Aligned w d => .aligned (w.val.val - 1) (decodeClaim d)
  | .Replace s t d => .replace (s.val.val - 1) (t.val.val - 1) (decodeClaim d)
  | .Insert w => .insert (w.val.val - 1)
  | .Delete w => .delete (w.val.val - 1)

private theorem decode_diagonal (r : Extracted.run.Run) :
    r.diagonal = .ok (decodeRun r).diagonal := by
  cases r <;> rfl

private theorem decode_evidence (r : Extracted.run.Run) :
    ∃ e, r.evidence = .ok e ∧ label e = (decodeRun r).evidence := by
  cases r <;> refine ⟨_, rfl, ?_⟩ <;> simp [label, Extracted.Label.IDENTITY, decodeRun, Run.evidence, Label.one] <;> rfl

private def recordFits (r : Extracted.step.Record) : Prop :=
  r.source.end.val = r.source.start.val + (decodeRun r.run).old ∧
  r.target.end.val = r.target.start.val + (decodeRun r.run).new

private def singleRecord (r : Extracted.step.Record) : Summary A B :=
  let run := decodeRun r.run
  let s := r.source.start.val
  let t := r.target.start.val
  ⟨fun i j => s ≤ i.val ∧ t ≤ j.val ∧ run.cuts (i.val - s) (j.val - t),
   fun j i => t ≤ j.val ∧ s ≤ i.val ∧ run.flip.cuts (j.val - t) (i.val - s),
   fun i j e => s ≤ i.val ∧ t ≤ j.val ∧ run.links (i.val - s) (j.val - t) e,
   fun _ j e => t ≤ j.val ∧ fresh [run] (j.val - t) ∧ e = .one,
   fun i _ e => s ≤ i.val ∧ fresh [run.flip] (i.val - s) ∧ e = .one⟩

private def union (p q : Summary A B) : Summary A B :=
  ⟨fun i j => p.fwd i j ∨ q.fwd i j, fun i j => p.rev i j ∨ q.rev i j,
    p.links.union q.links, p.born.union q.born, p.lost.union q.lost⟩

private theorem union_assoc (p q r : Summary A B) :
    union A B (union A B p q) r = union A B p (union A B q r) := by
  simp [union, or_assoc, Paths.union_assoc]

private def recordsModel (rs : List Extracted.step.Record) : Summary A B :=
  rs.foldr (fun r acc => union A B (singleRecord A B r) acc)
    ⟨fun _ _ => False, fun _ _ => False, Paths.empty, Paths.empty, Paths.empty⟩

private def recordsPacked (sourceEnd targetEnd : Nat) : Nat → Nat → List Extracted.step.Record → Prop
  | s, t, [] => s = sourceEnd ∧ t = targetEnd
  | s, t, r :: rs => r.source.start.val = s ∧ r.target.start.val = t ∧ recordFits r ∧
      recordsPacked sourceEnd targetEnd (s + (decodeRun r.run).old) (t + (decodeRun r.run).new) rs

private theorem recordsPacked_fits {sourceEnd targetEnd s t : Nat}
    {rs : List Extracted.step.Record} (packed : recordsPacked sourceEnd targetEnd s t rs) :
    ∀ r ∈ rs, recordFits r := by
  induction rs generalizing s t with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, fit, tail⟩ := packed
    simpa only [List.forall_mem_cons] using And.intro fit (ih tail)

private def runsAt (s t : Nat) (rs : List Run) : Summary A B :=
  ⟨fun i j => s ≤ i.val ∧ t ≤ j.val ∧ Marque.cuts rs (i.val - s) (j.val - t),
   fun j i => t ≤ j.val ∧ s ≤ i.val ∧ Marque.cuts (rs.map Run.flip) (j.val - t) (i.val - s),
   fun i j e => s ≤ i.val ∧ t ≤ j.val ∧ Marque.links rs (i.val - s) (j.val - t) e,
   fun _ j e => t ≤ j.val ∧ fresh rs (j.val - t) ∧ e = .one,
   fun i _ e => s ≤ i.val ∧ fresh (rs.map Run.flip) (i.val - s) ∧ e = .one⟩

private theorem singletonCuts (r : Run) (i j : Nat) :
    Marque.cuts [r] i j ↔ r.cuts i j := by
  simp only [Marque.cuts]
  refine ⟨?_, Or.inl⟩
  rintro (cut | ⟨hi, hj, ei, ej⟩)
  · exact cut
  have source : i = r.old := by omega
  have target : j = r.new := by omega
  subst i
  subst j
  exact ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem shifted_cons₂ (s t i j m n : Nat) (p : Prop) (q : Nat → Nat → Prop) :
    (s ≤ i ∧ t ≤ j ∧ (p ∨ (m ≤ i - s ∧ n ≤ j - t ∧ q (i - s - m) (j - t - n)))) ↔
      (s ≤ i ∧ t ≤ j ∧ p) ∨ (s + m ≤ i ∧ t + n ≤ j ∧ q (i - (s + m)) (j - (t + n))) := by
  simp only [Nat.sub_sub]
  constructor
  · rintro ⟨hs, ht, hp | ⟨hm, hn, hq⟩⟩
    · exact Or.inl ⟨hs, ht, hp⟩
    · exact Or.inr ⟨by omega, by omega, hq⟩
  · rintro (⟨hs, ht, hp⟩ | ⟨hm, hn, hq⟩)
    · exact ⟨hs, ht, Or.inl hp⟩
    · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega, hq⟩⟩

private theorem shifted_cons₁ (t j n : Nat) (p e : Prop) (q : Nat → Prop) :
    (t ≤ j ∧ (p ∨ (n ≤ j - t ∧ q (j - t - n))) ∧ e) ↔
      (t ≤ j ∧ p ∧ e) ∨ (t + n ≤ j ∧ q (j - (t + n)) ∧ e) := by
  simp only [Nat.sub_sub]
  constructor
  · rintro ⟨ht, hp | ⟨hn, hq⟩, he⟩
    · exact Or.inl ⟨ht, hp, he⟩
    · exact Or.inr ⟨by omega, hq, he⟩
  · rintro (⟨ht, hp, he⟩ | ⟨hn, hq, he⟩)
    · exact ⟨ht, Or.inl hp, he⟩
    · exact ⟨by omega, Or.inr ⟨by omega, hq⟩, he⟩

private theorem runsAt_cons (s t : Nat) (r : Run) (rs : List Run) :
    runsAt A B s t (r :: rs) =
      union A B (runsAt A B s t [r]) (runsAt A B (s + r.old) (t + r.new) rs) := by
  have flipNew : r.flip.new = r.old := congrArg Run.old (Run.flip_flip r)
  simp only [runsAt, union, Marque.Summary.mk.injEq, List.map_cons, List.map_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    apply propext
    rw [singletonCuts, Marque.cuts]
    exact shifted_cons₂ _ _ _ _ _ _ _ _
  · funext j i
    apply propext
    rw [singletonCuts, Marque.cuts, ← flipNew]
    exact shifted_cons₂ _ _ _ _ _ _ _ _
  · apply Paths.ext
    intro i j e
    simp only [Paths.union, Marque.links, and_false, or_false]
    exact shifted_cons₂ s t i.val j.val r.old r.new _ (fun x y => Marque.links rs x y e)
  · apply Paths.ext
    intro _ j e
    simp only [Paths.union, fresh, and_false, or_false]
    exact shifted_cons₁ _ _ _ _ _ _
  · apply Paths.ext
    intro i _ e
    simp only [Paths.union, fresh, and_false, or_false, flipNew]
    exact shifted_cons₁ _ _ _ _ _ _
private theorem recordsModel_runsAt {rs : List Extracted.step.Record} {s t : Nat}
    (packed : recordsPacked A.size B.size s t rs) (nonempty : rs ≠ []) :
    recordsModel A B rs = runsAt A B s t (rs.map fun r => decodeRun r.run) := by
  induction rs generalizing s t with
  | nil => exact (nonempty rfl).elim
  | cons r rs ih =>
    obtain ⟨hs, ht, _, tail⟩ := packed
    have head : singleRecord A B r = runsAt A B s t [decodeRun r.run] := by
      simp [singleRecord, runsAt, hs, ht, singletonCuts, Marque.links]
    change union A B (singleRecord A B r) (recordsModel A B rs) = _
    rw [head]
    cases rs with
    | nil => simp [recordsModel, union, runsAt]
    | cons r' rs =>
      rw [ih tail (by simp)]
      exact (runsAt_cons A B s t (decodeRun r.run) ((r' :: rs).map fun r => decodeRun r.run)).symm

private theorem recordsModel_read (records : List Extracted.step.Record) (p : Step A B)
    (packed : recordsPacked A.size B.size 0 0 records) (nonempty : records ≠ [])
    (runs : p.runs = records.map fun r => decodeRun r.run) :
    recordsModel A B records = p.read := by
  rw [recordsModel_runsAt A B packed nonempty, ← runs]
  simp [runsAt, Step.read]


private theorem adds_union (a b : Relations) (r : Extracted.step.Record)
    (h : adds a b (decodeRun r.run) r.source r.target) :
    readRelations A B b = union A B (readRelations A B a) (singleRecord A B r) := by
  obtain ⟨⟨f, hf, _, _, df⟩, ⟨v, hv, _, _, dv⟩, hl, hb, hd, _, _, _⟩ := h
  simp only [readRelations, union, singleRecord, Marque.Summary.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    simp [cuts, hf, List.mem_append, or_and_right, exists_or, df]
  · funext i j
    simp [cuts, hv, List.mem_append, or_and_right, exists_or, dv]
  · exact Paths.ext fun i j e => hl i.val j.val e
  · exact Paths.ext fun _ j e => hb j.val e
  · exact Paths.ext fun i _ e => hd i.val e

private theorem count_bound (r : Run) : count r ≤ 3 := by
  unfold count
  split_ifs <;> omega

private theorem buildRecords (records : Slice Extracted.step.Record)
    (fit : ∀ r ∈ records.val, recordFits r) (a : Relations) (i : Usize)
    (rs : List Extracted.step.Record) (rest : records.val.drop i.val = rs)
    (hf : a.forward.val.length + 3 * rs.length ≤ Usize.max)
    (hr : a.reverse.val.length + 3 * rs.length ≤ Usize.max)
    (hl : a.links.val.length + rs.length ≤ Usize.max)
    (hb : a.born.val.length + rs.length ≤ Usize.max)
    (hd : a.lost.val.length + rs.length ≤ Usize.max) :
    ∃ b, Relations.decode_records_loop records a i = .ok b ∧
      readRelations A B b = union A B (readRelations A B a) (recordsModel A B rs) := by
  induction rs generalizing a i with
  | nil =>
    have stop : ¬ i < records.len := by
      change ¬ i.val < records.len.val
      rw [Slice.len_val]
      exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp rest)
    refine ⟨a, ?_, ?_⟩
    · unfold Relations.decode_records_loop
      rw [Aeneas.Std.loop.eq_1]
      simp [Relations.decode_records_loop.body, stop]
    · cases a
      simp [recordsModel, readRelations, union]
  | cons r rs ih =>
    have lt : i.val < records.val.length := by
      by_contra! ge
      simp [List.drop_eq_nil_of_le ge] at rest
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at rest
    have more : i < records.len := by
      change i.val < records.len.val
      rw [Slice.len_val]
      exact lt
    have idx : records.index_usize i = .ok r := by
      simp [Slice.index_usize, List.getElem?_eq_getElem lt, rest.1]
    obtain ⟨hs, ht⟩ := fit r (rest.1 ▸ List.getElem_mem lt)
    obtain ⟨e, he, ee⟩ := decode_evidence r.run
    have cf := count_bound (decodeRun r.run)
    have cr := count_bound (decodeRun r.run).flip
    simp only [List.length_cons] at hf hr hl hb hd
    obtain ⟨b, run, addsB⟩ := success (push_edit a (decodeRun r.run) r.source r.target e
      hs ht ee (by omega) (by omega) (by omega) (by omega) (by omega))
    have push : Relations.push_record a r = .ok b := by
      cases r
      simp [Relations.push_record, decode_diagonal, he, run]
    obtain ⟨j, hj, ej⟩ := success (Usize.add_spec (x := i) (y := 1#usize)
      (Nat.lt_of_lt_of_le lt records.length_ineq))
    change j.val = i.val + 1 at ej
    have af := addsB.1
    have ar := addsB.2.1
    obtain ⟨f, ef, lf, _, _⟩ := af
    obtain ⟨v, ev, lv, _, _⟩ := ar
    obtain ⟨bl, bb, bd⟩ := addsB.2.2.2.2.2
    obtain ⟨out, ok, value⟩ := ih b j (by rw [ej]; exact rest.2)
      (by rw [ef, List.length_append, lf]; omega)
      (by rw [ev, List.length_append, lv]; omega) (by omega) (by omega) (by omega)
    refine ⟨out, ?_, ?_⟩
    · unfold Relations.decode_records_loop at ok ⊢
      rw [Aeneas.Std.loop.eq_1]
      simpa [Relations.decode_records_loop.body, more, idx, push, hj] using ok
    · rw [value, adds_union A B a b r addsB, union_assoc]
      rfl

private theorem decode_nonempty (records : Slice Extracted.step.Record)
    (fit : ∀ r ∈ records.val, recordFits r) (room : 3 * records.val.length ≤ Usize.max)
    (nonempty : records.val ≠ []) :
    ∃ b, Relations.decode_records records = .ok b ∧ readRelations A B b = recordsModel A B records.val := by
  let empty : Relations := ⟨Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _⟩
  obtain ⟨out, run, value⟩ := buildRecords A B records fit empty 0#usize records.val rfl
    (by change 0 + 3 * records.val.length ≤ Usize.max; omega)
    (by change 0 + 3 * records.val.length ≤ Usize.max; omega)
    (by change 0 + records.val.length ≤ Usize.max; omega)
    (by change 0 + records.val.length ≤ Usize.max; omega)
    (by change 0 + records.val.length ≤ Usize.max; omega)
  have emptyUnion (p : Summary A B) : union A B (readRelations A B empty) p = p := by
    cases p
    simp [empty, union, readRelations, cuts, links, born, lost, linked, terminal, Vec.new, Paths.union, funext_iff]
  refine ⟨out, ?_, value.trans (emptyUnion _)⟩
  simpa [Relations.decode_records, core.slice.Slice.is_empty, nonempty] using run

private theorem clone_cuts (v : Vec CutBlock) : CloneVec.clone CutBlock.Insts.CoreCloneClone v = .ok v := by
  have ok := Slice.clone_spec (s := v.slice) (clone := CutBlock.Insts.CoreCloneClone.clone)
    (fun _ _ => rfl)
  unfold CloneVec.clone
  cases h : Slice.clone CutBlock.Insts.CoreCloneClone.clone v.slice <;> simp [h] at ok
  simp [← ok]

private theorem identity (len : U64) (size : A.size = len.val) :
    ∃ out, Relations.diagonal len = .ok out ∧ readRelations A A out = Summary.identity A := by
  unfold Relations.diagonal Vec.push
  have capacity : 1 ≤ U32.max := by scalar_tac
  split_ifs <;> simp [lift, clone_cuts, Vec.new, Vec.from, Vec.val, capacity, readRelations,
    Marque.Summary.identity, funext_iff, born, lost, terminal, Paths.empty, cuts, block, links, linked, Block.denote,
    Paths.same, label, Label.one, Extracted.Label.IDENTITY, alloc.slice.Slice.into_vec,
    Aeneas.Std.Array.to_slice, Aeneas.Std.Array.make, ← size, Fin.ext_iff] <;> grind

private theorem decode_empty (records : Slice Extracted.step.Record) (empty : records.val = [])
    : ∃ out, Relations.decode_records records = .ok out ∧ readRelations A B out = runsAt A B 0 0 [] := by
  unfold Relations.decode_records Relations.diagonal Vec.push
  simp [core.slice.Slice.is_empty, empty, lift, clone_cuts, Vec.new, Vec.from, Vec.val,
    alloc.slice.Slice.into_vec, Aeneas.Std.Array.to_slice, Aeneas.Std.Array.make, readRelations,
    runsAt, Marque.cuts, Marque.links, fresh, cuts, links, born, lost, linked, terminal,
    block, Block.denote, funext_iff, and_iff_left_iff_imp]

private def decoded (rs : List Extracted.step.Record) : Summary A B :=
  if rs.isEmpty then runsAt A B 0 0 [] else recordsModel A B rs

private theorem decode_records (records : Slice Extracted.step.Record)
    (fit : ∀ r ∈ records.val, recordFits r) (room : 3 * records.val.length ≤ Usize.max) :
    ∃ b, Relations.decode_records records = .ok b ∧ readRelations A B b = decoded A B records.val := by
  by_cases empty : records.val = []
  · simpa [decoded, empty] using decode_empty A B records empty
  · simpa [decoded, empty] using decode_nonempty A B records fit room empty

private theorem decode_records_read (records : Slice Extracted.step.Record) (p : Step A B)
    (packed : recordsPacked A.size B.size 0 0 records.val)
    (runs : p.runs = records.val.map fun r => decodeRun r.run) (room : 3 * records.val.length ≤ Usize.max) :
    ∃ b, Relations.decode_records records = .ok b ∧ readRelations A B b = p.read := by
  obtain ⟨b, ok, value⟩ := decode_records A B records (recordsPacked_fits packed) room
  refine ⟨b, ok, value.trans ?_⟩
  by_cases empty : records.val = []
  · simp [decoded, empty, runsAt, Step.read, runs]
  · simpa [decoded, empty] using recordsModel_read A B records.val p packed empty runs

variable {F G H : Type}
  (f : Fn F (Slice CutBlock × Slice CutBlock) (Vec CutBlock))
  (g : Fn G (Slice Link × Slice Link) (Vec Link))
  (h : Fn H (Slice AnonymousTerminal × Slice AnonymousTerminal × Slice Link × Bool)
    (Vec AnonymousTerminal))
  (cut : F) (join : G) (carry : H)

/-- Only require the five calls for these inputs to succeed and preserve their relations. -/
private structure Contracts (x y : Relations) : Prop where
  forward : ∃ v, f.call cut (x.forward.deref, y.forward.deref) = .ok v ∧
    cuts A C v = via (cuts A B x.forward) (cuts B C y.forward)
  reverse : ∃ v, f.call cut (y.reverse.deref, x.reverse.deref) = .ok v ∧
    cuts C A v = via (cuts C B y.reverse) (cuts B A x.reverse)
  link : ∃ v, g.call join (x.links.deref, y.links.deref) = .ok v ∧
    links A C v = (links A B x.links).join (links B C y.links)
  birth : ∃ v, h.call carry (y.born.deref, x.born.deref, y.links.deref, true) = .ok v ∧
    born C v = ((born B x.born).join (links B C y.links)).union (born C y.born)
  loss : ∃ v, h.call carry (x.lost.deref, y.lost.deref, x.links.deref, false) = .ok v ∧
    lost A v = (lost A x.lost).union ((links A B x.links).join (lost B y.lost))

private theorem assemble {U : Type} (x y : Extracted.summary.Summary U)
    (ok : Contracts A B C f g h cut join carry x.relations y.relations) :
    ∃ out, Extracted.summary.Summary.assemble f g h x y cut join carry = .ok out ∧
      out.source = x.source ∧ out.target = y.target ∧
      readRelations A C out.relations = (readRelations A B x.relations).comp (readRelations B C y.relations) := by
  obtain ⟨a, ha, ea⟩ := ok.forward
  obtain ⟨b, hb, eb⟩ := ok.reverse
  obtain ⟨c, hc, ec⟩ := ok.link
  obtain ⟨d, hd, ed⟩ := ok.birth
  obtain ⟨e, he, ee⟩ := ok.loss
  refine ⟨⟨x.source, y.target, ⟨a, b, c, d, e⟩⟩, ?_, rfl, rfl, ?_⟩
  · simp [Extracted.summary.Summary.assemble, ha, hb, hc, hd, he]
  · simp only [readRelations, Summary.comp, ea, eb, ec, ed, ee]

private def version {U : Type} (s : Extracted.step.Space U) : Version U :=
  ⟨s.key.val, s.len.val⟩

private def actualLengths {U : Type} (b : Extracted.step.Builder U) : Extracted.run.Lengths :=
  match b.records.val.getLast? with
  | none => ⟨0#u64, 0#u64⟩
  | some r => ⟨r.source.end, r.target.end⟩

private theorem packedEnd {s t m n : Nat} {rs : List Extracted.step.Record}
    (packed : recordsPacked m n s t rs) :
    (match rs.getLast? with
     | none => (s, t)
     | some r => (r.source.end.val, r.target.end.val)) = (m, n) := by
  induction rs generalizing s t with
  | nil => exact Prod.ext packed.1 packed.2
  | cons r rs ih =>
    obtain ⟨hs, ht, ⟨es, et⟩, rest⟩ := packed
    cases rs with
    | nil =>
      change (r.source.end.val, r.target.end.val) = _
      rw [es, et, hs, ht]
      exact ih rest
    | cons r' rs => exact ih rest

private theorem actual_end {U : Type} (b : Extracted.step.Builder U) {m n : Nat}
    (packed : recordsPacked m n 0 0 b.records.val) :
    (actualLengths b).source.val = m ∧ (actualLengths b).target.val = n := by
  have endPair := packedEnd packed
  unfold actualLengths
  cases h : b.records.val.getLast? <;> simpa [h] using endPair

private theorem builder_lengths {U : Type} (b : Extracted.step.Builder U) :
    b.lengths = .ok (actualLengths b) := by
  unfold actualLengths
  by_cases empty : b.records.val = []
  · simp [Extracted.step.Builder.lengths, Vec.is_empty, empty,
      Extracted.run.Lengths.Insts.CoreDefaultDefault.default, core.default.DefaultU64.default]; rfl
  · have room : (Vec.len b.records).val ≥ (1#usize).val := by
      simp only [Vec.len_val]
      have := List.length_pos_iff.mpr empty
      scalar_tac
    obtain ⟨i, sub, idx, _⟩ := success (UScalar.sub_spec room)
    change i.val = (Vec.len b.records).val - 1 at idx
    rw [Vec.len_val] at idx
    have index : b.records.index_usize i = .ok (b.records.val.getLast empty) := by
      rw [Vec.index_usize, Vec.getElem?_Nat_eq, idx, ← List.getLast?_eq_getElem?,
        List.getLast?_eq_some_getLast empty]
    simp [Extracted.step.Builder.lengths, Vec.is_empty, List.length_eq_zero_iff, empty,
      sub, index, List.getLast?_eq_some_getLast empty]

private theorem builder_finish {U : Type} (b : Extracted.step.Builder U) :
    let expected : Extracted.run.Lengths := ⟨b.source.len, b.target.len⟩
    let actual := actualLengths b
    b.finish = .ok (if actual.source = expected.source ∧ actual.target = expected.target then .Ok b
      else .Err (.LengthMismatch expected actual)) := by
  dsimp only
  rw [Extracted.step.Builder.finish]
  simp only [Extracted.step.Builder.declared, builder_lengths]
  generalize actualLengths b = actual
  cases actual with
  | mk s t =>
    by_cases hs : s = b.source.len <;> by_cases ht : t = b.target.len <;>
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Extracted.run.Lengths.Insts.CoreCmpPartialEqLengths.eq, hs, ht]

private theorem space_eq {U : Type} (a b : Extracted.step.Space U) :
    Extracted.step.Space.Insts.CoreCmpPartialEqSpace.eq a b =
      .ok (decide (a.key = b.key ∧ a.len = b.len)) := by
  by_cases eq : a.key = b.key <;>
    simp [Extracted.step.Space.Insts.CoreCmpPartialEqSpace.eq, eq]

private theorem compatible {U : Type} (a b : Extracted.step.Space U) :
    check_space a b = .ok (if a.key = b.key ∧ a.len = b.len then .Ok ()
      else .Err .IncompatibleSpace) := by
  simp [check_space, space_eq, apply_ite Result.ok]

private abbrev AppendLengths := Extracted.run.Lengths
private abbrev AppendRun := Extracted.run.Run
private abbrev AppendRecord := Extracted.step.Record

private def widthMatches (r : AppendRun) (width : AppendLengths) : Prop :=
  width.source.val = (decodeRun r).old ∧ width.target.val = (decodeRun r).new

private def changedWidth (r : AppendRun) : Nat :=
  match r with
  | .Keep _ => 0
  | _ => (decodeRun r).new

private def eventOffsets (event : Usize) (endChanged : Nat) : Nat → List AppendRecord → Prop
  | changed, [] => changed = endChanged
  | changed, r :: rs => r.event = event ∧ r.changed_offset.val = changed ∧
      eventOffsets event endChanged (changed + changedWidth r.run) rs

private theorem recordsPacked_append {s t m n e f : Nat} {rs tail : List AppendRecord}
    (before : recordsPacked m n s t rs) (after : recordsPacked e f m n tail) :
    recordsPacked e f s t (rs ++ tail) := by
  induction rs generalizing s t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := before
    exact after
  | cons r rs ih =>
    obtain ⟨hs, ht, fit, rest⟩ := before
    exact ⟨hs, ht, fit, ih rest⟩

private def appendResult (before : Vec AppendRecord) (changed : U64) (start : AppendLengths)
    (event : Usize) (runs : List AppendRun) (out : Vec AppendRecord) (endChanged : U64) : Prop :=
  ∃ tail, out.val = before.val ++ tail ∧ tail.map (·.run) = runs ∧
    recordsPacked (start.source.val + sourceLen (runs.map decodeRun))
      (start.target.val + targetLen (runs.map decodeRun)) start.source.val start.target.val tail ∧
    eventOffsets event endChanged.val changed.val tail

private theorem iteratorNext (runs : Slice AppendRun) (i : Nat) (r : AppendRun) (rs : List AppendRun)
    (rest : runs.val.drop i = r :: rs) :
    core.slice.iter.IteratorSliceIter.next ⟨runs, i⟩ = .ok (some r, ⟨runs, i + 1⟩) ∧
      r ∈ runs.val ∧ runs.val.drop (i + 1) = rs := by
  have lt : i < runs.val.length := by
    by_contra! ge
    simp [List.drop_eq_nil_of_le ge] at rest
  rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at rest
  refine ⟨?_, rest.1 ▸ List.getElem_mem lt, rest.2⟩
  simp [core.slice.iter.IteratorSliceIter.next, lt, ← rest.1]
  rfl

set_option maxHeartbeats 1000000 in
private theorem buildAppend {U F : Type} (cb : Fn F AppendRun AppendLengths) (widths : F)
    (runs : Slice AppendRun) (base : Extracted.step.Builder U)
    (projects : ∀ r ∈ runs.val, ∃ w, cb.call widths r = .ok w ∧ widthMatches r w)
    (records : Vec AppendRecord) (changed : U64) (start : AppendLengths) (i : Nat)
    (rs : List AppendRun) (rest : runs.val.drop i = rs)
    (room : records.val.length + rs.length ≤ Usize.max)
    (hs : start.source.val + sourceLen (rs.map decodeRun) ≤ U64.max)
    (ht : start.target.val + targetLen (rs.map decodeRun) ≤ U64.max)
    (hc : changed.val ≤ start.target.val) :
    ∃ out endChanged,
      Extracted.step.Builder.append_records_loop cb ⟨runs, i⟩
        { base with records, changed } start widths = .ok { base with records := out, changed := endChanged } ∧
      appendResult records changed start base.events.len rs out endChanged := by
  induction rs generalizing records changed start i with
  | nil =>
    have stop := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp rest)
    have next : core.slice.iter.IteratorSliceIter.next ⟨runs, i⟩ = .ok (none, ⟨runs, i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, stop]
    refine ⟨records, changed, ?_, [], by simp, rfl, ?_, rfl⟩
    · unfold Extracted.step.Builder.append_records_loop
      rw [loop.eq_1]
      simp [Extracted.step.Builder.append_records_loop.body, next]
    · simp [recordsPacked, sourceLen, targetLen]
  | cons r rs ih =>
    obtain ⟨next, mem, tailRuns⟩ := iteratorNext runs i r rs rest
    obtain ⟨w, call, ws, wt⟩ := projects r mem
    simp only [List.map_cons, sourceLen, targetLen, List.sum_cons] at hs ht
    obtain ⟨se, es, vs⟩ := success (UScalar.add_spec (x := start.source) (y := w.source) (by simp; omega))
    obtain ⟨te, et, vt⟩ := success (UScalar.add_spec (x := start.target) (y := w.target) (by simp; omega))
    let record : AppendRecord := ⟨r, ⟨start.source, se⟩, ⟨start.target, te⟩, base.events.len, changed⟩
    obtain ⟨nextRecords, push, appended⟩ := success (Vec.push_spec records record (by simp at room; omega))
    have nr : nextRecords.val.length + rs.length ≤ Usize.max := by simp at room; simp [appended]; omega
    have incr :
        ∃ c, (if (match r with | .Keep _ => true | _ => false) then .ok changed
            else changed + w.target) = .ok c ∧ c.val = changed.val + changedWidth r := by
      cases r
      all_goals
        first
        | exact ⟨changed, rfl, by simp [changedWidth]⟩
        | obtain ⟨c, ec, vc⟩ := success
            (UScalar.add_spec (x := changed) (y := w.target) (by simp; omega))
          exact ⟨c, ec, by simp only [changedWidth]; omega⟩
    obtain ⟨c, ec, vc⟩ := incr
    have bound : c.val ≤ te.val := by
      cases r <;> simp only [changedWidth] at vc <;> omega
    obtain ⟨out, endChanged, run, tail, htail, rtail, ptail, otail⟩ :=
      ih nextRecords c ⟨se, te⟩ (i + 1) tailRuns nr
        (by change se.val + ((rs.map decodeRun).map Run.old).sum ≤ _; omega)
        (by change te.val + ((rs.map decodeRun).map Run.new).sum ≤ _; omega) bound
    refine ⟨out, endChanged, ?_, record :: tail, ?_, by simp [record, rtail], ?_, ?_⟩
    · unfold Extracted.step.Builder.append_records_loop at run ⊢
      rw [loop.eq_1]
      cases r <;> simp at ec
      · rw [← ec] at run
        simpa [Extracted.step.Builder.append_records_loop.body, next, call, es, et, record, push] using run
      all_goals
        simpa [Extracted.step.Builder.append_records_loop.body, next, call, es, et, record, push, ec] using run
    · simp [htail, appended, List.append_assoc]
    · refine ⟨rfl, rfl, ⟨by simpa [record, ← ws] using vs, by simpa [record, ← wt] using vt⟩, ?_⟩
      dsimp only at ptail
      rw [ws] at vs
      rw [wt] at vt
      simpa only [record, List.map_cons, sourceLen, targetLen, List.sum_cons, ← Nat.add_assoc, ← vs, ← vt] using ptail
    · exact ⟨rfl, rfl, vc ▸ otail⟩

private theorem changed_bound {event : Usize} {s t m n changed final : Nat} {rs : List AppendRecord}
    (packed : recordsPacked m n s t rs) (offsets : eventOffsets event final changed rs)
    (bound : changed ≤ t) : final ≤ n := by
  induction rs generalizing s t changed with
  | nil =>
    obtain ⟨_, rfl⟩ := packed
    exact (show changed = final from offsets) ▸ bound
  | cons r rs ih =>
    obtain ⟨_, _, _, rest⟩ := packed
    obtain ⟨_, _, tail⟩ := offsets
    apply ih rest tail
    exact Nat.add_le_add bound (by unfold changedWidth; split <;> simp)

private abbrev widthsAre (l : AppendLengths) (s t : Nat) : Prop := l.source.val = s ∧ l.target.val = t

private def checkedWidths (s t : Nat) (out : Option AppendLengths) : Prop :=
  match out with
  | some l => widthsAre l s t
  | none => U64.max < s ∨ U64.max < t

private theorem checkedAdd (a b : AppendLengths) :
    ∃ out, a.checked_add b = .ok out ∧
      checkedWidths (a.source.val + b.source.val) (a.target.val + b.target.val) out := by
  have hs := U64.checked_add_bv_spec a.source b.source
  have ht := U64.checked_add_bv_spec a.target b.target
  cases es : U64.checked_add a.source b.source <;>
    cases et : U64.checked_add a.target b.target <;>
    simp only [es] at hs <;> simp only [et] at ht <;>
    simp [Extracted.run.Lengths.checked_add, Aeneas.Std.lift, es, et, checkedWidths, widthsAre] <;> grind

private def Grouped {U : Type} (b : Extracted.step.Builder U) (key : U64)
    (declared : AppendLengths) (claim : Option Extracted.Derivation) (runs : Slice AppendRun)
    (result : core.result.Result Unit Extracted.step.BuildError) (out : Extracted.step.Builder U) : Prop :=
  let s := sourceLen (runs.val.map decodeRun)
  let t := targetLen (runs.val.map decodeRun)
  let start := actualLengths b
  if U64.max < s ∨ U64.max < t then result = .Err .Overflow ∧ out = b
  else if ¬ widthsAre declared s t then
    ∃ actual, widthsAre actual s t ∧ result = .Err (.LengthMismatch declared actual) ∧ out = b
  else if U64.max < start.source.val + s ∨ U64.max < start.target.val + t then
    result = .Err .Overflow ∧ out = b
  else if b.source.len.val < start.source.val + s ∨ b.target.len.val < start.target.val + t then
    result = .Err .ExceedsSpace ∧ out = b
  else
    result = .Ok () ∧
    out = { b with records := out.records, changed := out.changed, events := out.events } ∧
    out.events.val = b.events.val ++ [⟨⟨b.key, key⟩, claim, ⟨b.records.len, out.records.len⟩⟩] ∧
    appendResult b.records b.changed start b.events.len runs.val out.records out.changed ∧
    out.changed.val ≤ start.target.val + t ∧
    recordsPacked (start.source.val + s) (start.target.val + t) 0 0 out.records.val

private theorem appendFrom {U F : Type} (b : Extracted.step.Builder U)
    (cb : Fn F AppendRun AppendLengths) (widths : F) (runs : Slice AppendRun) (start : AppendLengths)
    (projects : ∀ r ∈ runs.val, ∃ w, cb.call widths r = .ok w ∧ widthMatches r w)
    (room : b.records.val.length + runs.val.length ≤ Usize.max)
    (hs : start.source.val + sourceLen (runs.val.map decodeRun) ≤ U64.max)
    (ht : start.target.val + targetLen (runs.val.map decodeRun) ≤ U64.max)
    (hc : b.changed.val ≤ start.target.val) :
    ∃ records changed,
      Extracted.step.Builder.append_records cb b runs start widths =
        .ok { b with records, changed } ∧
      appendResult b.records b.changed start b.events.len runs.val records changed := by
  obtain ⟨records, changed, run, result⟩ :=
    buildAppend cb widths runs b projects b.records b.changed start 0 runs.val rfl room hs ht hc
  have rebuild : { b with records := b.records, changed := b.changed } = b := by cases b; rfl
  exact ⟨records, changed, by
    simpa [Extracted.step.Builder.append_records, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      rebuild] using run, result⟩

set_option maxHeartbeats 1500000 in
private theorem buildGroup {U F : Type} (b : Extracted.step.Builder U) (key : U64)
    (declared : AppendLengths) (claim : Option Extracted.Derivation) (runs : Slice AppendRun)
    (cb : Fn F AppendRun AppendLengths) (widths : F)
    (projects : ∀ r ∈ runs.val, ∃ w, cb.call widths r = .ok w ∧ widthMatches r w)
    (packed : recordsPacked (actualLengths b).source.val (actualLengths b).target.val 0 0 b.records.val)
    (room : b.records.val.length + runs.val.length ≤ Usize.max)
    (eventsRoom : b.events.val.length < Usize.max)
    (hc : b.changed.val ≤ (actualLengths b).target.val)
    (i : Nat) (rs : List AppendRun) (rest : runs.val.drop i = rs) (actual : AppendLengths)
    (hs : actual.source.val + sourceLen (rs.map decodeRun) = sourceLen (runs.val.map decodeRun))
    (ht : actual.target.val + targetLen (rs.map decodeRun) = targetLen (runs.val.map decodeRun)) :
    ∃ result out, Extracted.step.Builder.group_with_loop cb ⟨runs, i⟩ b key declared claim runs widths actual =
      .ok (result, out) ∧ Grouped b key declared claim runs result out := by
  induction rs generalizing i actual with
  | cons r rs ih =>
    obtain ⟨next, mem, tail⟩ := iteratorNext runs i r rs rest
    obtain ⟨w, call, ws, wt⟩ := projects r mem
    obtain ⟨o, add, result⟩ := checkedAdd actual w
    simp only [List.map_cons, sourceLen, targetLen, List.sum_cons] at hs ht
    cases o with
    | none =>
      have overflow : U64.max < sourceLen (runs.val.map decodeRun) ∨
          U64.max < targetLen (runs.val.map decodeRun) := by
        change U64.max < actual.source.val + w.source.val ∨ U64.max < actual.target.val + w.target.val at result
        rcases result with h | h
        · left; unfold sourceLen; omega
        · right; unfold targetLen; omega
      refine ⟨.Err .Overflow, b, ?_, by simp [Grouped, overflow]⟩
      unfold Extracted.step.Builder.group_with_loop
      rw [loop.eq_1]
      simp [Extracted.step.Builder.group_with_loop.body, next, call, add]
    | some total =>
      obtain ⟨ss, st⟩ := result
      obtain ⟨result, out, run, spec⟩ := ih (i + 1) tail total
        (by unfold sourceLen; omega) (by unfold targetLen; omega)
      refine ⟨result, out, ?_, spec⟩
      unfold Extracted.step.Builder.group_with_loop at run ⊢
      rw [loop.eq_1]
      simpa [Extracted.step.Builder.group_with_loop.body, next, call, add] using run
  | nil =>
    simp only [List.map_nil, sourceLen, targetLen, List.sum_nil, Nat.add_zero] at hs ht
    change actual.source.val = sourceLen (runs.val.map decodeRun) at hs
    change actual.target.val = targetLen (runs.val.map decodeRun) at ht
    have stop := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp rest)
    have next : core.slice.iter.IteratorSliceIter.next ⟨runs, i⟩ = .ok (none, ⟨runs, i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, stop]
    have valid : ¬ (U64.max < sourceLen (runs.val.map decodeRun) ∨
        U64.max < targetLen (runs.val.map decodeRun)) := by
      rw [← hs, ← ht]
      scalar_tac
    have exactActual : widthsAre actual (sourceLen (runs.val.map decodeRun)) (targetLen (runs.val.map decodeRun)) := ⟨hs, ht⟩
    have ne : core.cmp.PartialEq.ne.trait_default
        Extracted.run.Lengths.Insts.CoreCmpPartialEqLengths actual declared =
          .ok (decide (¬ widthsAre declared (sourceLen (runs.val.map decodeRun)) (targetLen (runs.val.map decodeRun)))) := by
      rw [← hs, ← ht]
      have eqS : (actual.source = declared.source) ↔ declared.source.val = actual.source.val := by
        rw [UScalar.eq_equiv, eq_comm]
      have eqT : (actual.target = declared.target) ↔ declared.target.val = actual.target.val := by
        rw [UScalar.eq_equiv, eq_comm]
      by_cases h1 : declared.source.val = actual.source.val <;>
        by_cases h2 : declared.target.val = actual.target.val <;>
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          Extracted.run.Lengths.Insts.CoreCmpPartialEqLengths.eq, eqS, eqT, h1, h2]
    by_cases good : widthsAre declared (sourceLen (runs.val.map decodeRun)) (targetLen (runs.val.map decodeRun))
    swap
    · refine ⟨.Err (.LengthMismatch declared actual), b, ?_, ?_⟩
      · unfold Extracted.step.Builder.group_with_loop
        rw [loop.eq_1]
        simp [Extracted.step.Builder.group_with_loop.body, next, ne, good]
      · simpa [Grouped, valid, good] using exactActual
    obtain ⟨endpoints, add, spec⟩ := checkedAdd (actualLengths b) actual
    let start := actualLengths b
    cases endpoints with
    | none =>
      have overflow : U64.max < start.source.val + sourceLen (runs.val.map decodeRun) ∨
          U64.max < start.target.val + targetLen (runs.val.map decodeRun) := by
        change U64.max < start.source.val + actual.source.val ∨ U64.max < start.target.val + actual.target.val at spec
        simpa only [hs, ht] using spec
      refine ⟨.Err .Overflow, b, ?_, by simpa [Grouped, valid, good] using overflow⟩
      unfold Extracted.step.Builder.group_with_loop
      rw [loop.eq_1]
      simp [Extracted.step.Builder.group_with_loop.body, next, ne, good, builder_lengths,
        Extracted.step.Builder.declared, Extracted.step.event_end, add,
        core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some ends =>
      obtain ⟨es, et⟩ := spec
      rw [hs] at es
      rw [ht] at et
      have boundedS : ends.source.val ≤ U64.max := by scalar_tac
      have boundedT : ends.target.val ≤ U64.max := by scalar_tac
      have bounded : ¬ (U64.max < start.source.val + sourceLen (runs.val.map decodeRun) ∨
          U64.max < start.target.val + targetLen (runs.val.map decodeRun)) := by
        change ends.source.val = start.source.val + sourceLen (runs.val.map decodeRun) at es
        change ends.target.val = start.target.val + targetLen (runs.val.map decodeRun) at et
        omega
      by_cases exceeds : b.source.len.val < ends.source.val ∨ b.target.len.val < ends.target.val
      · refine ⟨.Err .ExceedsSpace, b, ?_, ?_⟩
        · unfold Extracted.step.Builder.group_with_loop
          rw [loop.eq_1]
          by_cases ls : b.source.len.val < ends.source.val
          · simp [Extracted.step.Builder.group_with_loop.body, next, ne, good, builder_lengths,
              Extracted.step.Builder.declared, Extracted.step.event_end, add, ls,
              core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          · have lt : b.target.len.val < ends.target.val := exceeds.resolve_left ls
            simp [Extracted.step.Builder.group_with_loop.body, next, ne, good, builder_lengths,
              Extracted.step.Builder.declared, Extracted.step.event_end, add, ls, lt,
              core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · simpa [Grouped, valid, good, ← es, ← et] using And.intro boundedS (And.intro boundedT exceeds)
      · obtain ⟨records, changed, append, pack⟩ :=
          appendFrom b cb widths runs (actualLengths b) projects room (by rw [← es]; exact boundedS) (by rw [← et]; exact boundedT) hc
        let event : Extracted.step.Event := ⟨⟨b.key, key⟩, claim, ⟨b.records.len, records.len⟩⟩
        obtain ⟨events, push, value⟩ := success (Vec.push_spec b.events event eventsRoom)
        have notSource : ¬ b.source.len.val < ends.source.val := fun h => exceeds (.inl h)
        have notTarget : ¬ b.target.len.val < ends.target.val := fun h => exceeds (.inr h)
        refine ⟨.Ok (), { b with records, changed, events }, ?_, ?_⟩
        · unfold Extracted.step.Builder.group_with_loop
          rw [loop.eq_1]
          simp [Extracted.step.Builder.group_with_loop.body, next, ne, good, builder_lengths,
            Extracted.step.Builder.declared, Extracted.step.event_end, add, notSource, notTarget,
            core.result.Result.Insts.CoreOpsTry.branch, append, event, push]
        · have fits : ¬ (b.source.len.val < start.source.val + sourceLen (runs.val.map decodeRun) ∨
              b.target.len.val < start.target.val + targetLen (runs.val.map decodeRun)) := by
            rw [← es, ← et]
            exact exceeds
          have whole : recordsPacked ((actualLengths b).source.val + sourceLen (runs.val.map decodeRun))
              ((actualLengths b).target.val + targetLen (runs.val.map decodeRun)) 0 0 records.val := by
            obtain ⟨tail, eq, _, fit, _⟩ := pack
            rw [eq]
            exact recordsPacked_append packed fit
          dsimp only [Grouped]
          have offset : changed.val ≤ start.target.val + targetLen (runs.val.map decodeRun) := by
            obtain ⟨_, _, _, fit, offsets⟩ := pack
            exact changed_bound fit offsets hc
          split_ifs
          exact ⟨rfl, rfl, value, pack, offset, whole⟩

theorem refines :
    (∀ (U F : Type) (cb : Fn F AppendRun AppendLengths) (widths : F) (b : Extracted.step.Builder U)
      (key : U64) (declared : AppendLengths) (claim : Option Extracted.Derivation) (runs : Slice AppendRun),
      (∀ r ∈ runs.val, ∃ w, cb.call widths r = .ok w ∧ widthMatches r w) →
      recordsPacked (actualLengths b).source.val (actualLengths b).target.val 0 0 b.records.val →
      b.records.val.length + runs.val.length ≤ Usize.max →
      b.events.val.length < Usize.max →
      b.changed.val ≤ (actualLengths b).target.val →
      ∃ result out, Extracted.step.Builder.group_with cb b key declared claim runs widths = .ok (result, out) ∧
        (if runs.val = [] then result = .Err .EmptyEvent ∧ out = b
         else Grouped b key declared claim runs result out)) ∧
    (∀ (U : Type) (k : U64) (s t : Extracted.step.Space U),
      ∃ b, Extracted.step.Builder.new k s t = .ok b ∧
        b.key = k ∧ b.source = s ∧ b.target = t ∧ b.events.val = [] ∧ b.records.val = [] ∧
        b.changed.val = 0 ∧ recordsPacked 0 0 0 0 b.records.val) ∧
    (∀ (U : Type) (b : Extracted.step.Builder U) (m n : Nat),
      recordsPacked m n 0 0 b.records.val →
      ∃ lengths, b.lengths = .ok lengths ∧ lengths.source.val = m ∧ lengths.target.val = n) ∧
    (∀ (U : Type) (b : Extracted.step.Builder U) (p : Step (version b.source) (version b.target)),
      recordsPacked b.source.len.val b.target.len.val 0 0 b.records.val →
      p.runs = (b.records.val.map fun r => decodeRun r.run) →
      3 * b.records.val.length ≤ Usize.max →
      b.finish = .ok (.Ok b) ∧ ∃ records out, Extracted.step.Step.fine b = .ok records ∧
        Relations.decode_records records = .ok out ∧
        readRelations (version b.source) (version b.target) out = p.read) ∧
    (∀ (U F : Type) (cb : Fn F AppendRun AppendLengths) (widths : F)
      (b : Extracted.step.Builder U) (runs : Slice AppendRun) (start : AppendLengths),
      (∀ r ∈ runs.val, ∃ w, cb.call widths r = .ok w ∧ widthMatches r w) →
      recordsPacked start.source.val start.target.val 0 0 b.records.val →
      b.records.val.length + runs.val.length ≤ Usize.max →
      start.source.val + sourceLen (runs.val.map decodeRun) ≤ U64.max →
      start.target.val + targetLen (runs.val.map decodeRun) ≤ U64.max →
      b.changed.val ≤ start.target.val →
      ∃ out,
        Extracted.step.Builder.append_records cb b runs start widths = .ok out ∧
        out = { b with records := out.records, changed := out.changed } ∧
        appendResult b.records b.changed start b.events.len runs.val out.records out.changed ∧
        out.changed.val ≤ start.target.val + targetLen (runs.val.map decodeRun) ∧
        recordsPacked (start.source.val + sourceLen (runs.val.map decodeRun))
          (start.target.val + targetLen (runs.val.map decodeRun)) 0 0 out.records.val) ∧
    (∀ (U : Type) (b : Extracted.step.Builder U), b.lengths = .ok (actualLengths b)) ∧
    (∀ (U : Type) (b : Extracted.step.Builder U),
      let expected : Extracted.run.Lengths := ⟨b.source.len, b.target.len⟩
      let actual := actualLengths b
      b.finish = .ok (if actual.source = expected.source ∧ actual.target = expected.target then .Ok b
        else .Err (.LengthMismatch expected actual))) ∧
    (∀ (U : Type) (b : Extracted.step.Builder U) (out : Extracted.step.Step U),
      b.finish = .ok (.Ok out) →
      out.fine = .ok b.records.deref) ∧
    (∀ (U : Type) (key len : U64),
      Extracted.step.Space.new U key len = .ok { key, len, unit := () }) ∧
    (∀ (U : Type) (a b : Extracted.step.Space U),
      Extracted.step.Space.Insts.CoreCmpPartialEqSpace.eq a b =
        .ok (decide (a.key = b.key ∧ a.len = b.len))) ∧
    (∀ (U : Type) (a b : Extracted.step.Space U),
      check_space a b = .ok (if a.key = b.key ∧ a.len = b.len then .Ok ()
        else .Err .IncompatibleSpace)) ∧
    (∀ (U : Type) (a b : Extracted.step.Space U) (l r : Usize),
      check_join a b l r = .ok (if a.key = b.key ∧ a.len = b.len then
        if l.val + r.val ≤ Usize.max then .Ok () else .Err .StageOverflow
        else .Err .IncompatibleSpace)) ∧
    (∀ (U : Type) (s : Extracted.summary.Summary U),
      Extracted.summary.Summary.impl.source s = .ok s.source ∧
      Extracted.summary.Summary.impl.target s = .ok s.target) ∧
    (∀ (U : Type) (space : Extracted.step.Space U), ∃ s,
      Extracted.summary.Summary.identity space = .ok s ∧
      s.source = space ∧ s.target = space ∧
      readRelations (version space) (version space) s.relations = Summary.identity (version space)) ∧
    (∀ r : Extracted.run.Run, r.diagonal = .ok (decodeRun r).diagonal ∧
      ∃ e, r.evidence = .ok e ∧ label e = (decodeRun r).evidence) ∧
    (∀ (a : Relations) (r : Extracted.step.Record), recordFits r →
      a.forward.val.length + count (decodeRun r.run) ≤ Usize.max →
      a.reverse.val.length + count (decodeRun r.run).flip ≤ Usize.max →
      a.links.val.length < Usize.max → a.born.val.length < Usize.max → a.lost.val.length < Usize.max →
      ∃ b, Relations.push_record a r = .ok b ∧
        readRelations A B b = union A B (readRelations A B a) (singleRecord A B r)) ∧
    (∀ records : Slice Extracted.step.Record,
      (∀ r ∈ records.val, recordFits r) → 3 * records.val.length ≤ Usize.max →
      ∃ b, Relations.decode_records records = .ok b ∧ readRelations A B b = decoded A B records.val) ∧
    (∀ (records : Slice Extracted.step.Record) (p : Step A B),
      recordsPacked A.size B.size 0 0 records.val →
      p.runs = (records.val.map fun r => decodeRun r.run) → 3 * records.val.length ≤ Usize.max →
      ∃ b, Relations.decode_records records = .ok b ∧ readRelations A B b = p.read) ∧
    (∀ (v : Vec CutBlock) (s t : Range64) (r : Run) (rev : Bool),
      s.end.val = s.start.val + r.old → t.end.val = t.start.val + r.new →
      v.val.length + count (if rev then r.flip else r) ≤ Usize.max →
      ∃ out, CutBlock.push_record v s t r.diagonal rev = .ok out ∧
        if rev then appended v out t s r.flip else appended v out s t r) ∧
    (∀ (a : Relations) (r : Run) (s t : Range64) (e : Extracted.Label),
      s.end.val = s.start.val + r.old → t.end.val = t.start.val + r.new → label e = r.evidence →
      a.forward.val.length + count r ≤ Usize.max → a.reverse.val.length + count r.flip ≤ Usize.max →
      a.links.val.length < Usize.max → a.born.val.length < Usize.max → a.lost.val.length < Usize.max →
      WP.spec (a.push_edit s t r.diagonal e) (fun b => adds a b r s t)) ∧
    (∀ len : U64, A.size = len.val →
      ∃ out, Relations.diagonal len = .ok out ∧ readRelations A A out = Summary.identity A) ∧
    (∀ (U : Type) (x y : Extracted.summary.Summary U),
      Contracts A B C f g h cut join carry x.relations y.relations →
      ∃ out, Extracted.summary.Summary.assemble f g h x y cut join carry = .ok out ∧
        out.source = x.source ∧ out.target = y.target ∧
        readRelations A C out.relations = (readRelations A B x.relations).comp (readRelations B C y.relations)) ∧
    (∀ (U : Type) (x y z : Extracted.summary.Summary U),
      Contracts A B C f g h cut join carry x.relations y.relations →
      Contracts B C D f g h cut join carry y.relations z.relations →
      (∀ xy, Extracted.summary.Summary.assemble f g h x y cut join carry = .ok xy →
        Contracts A C D f g h cut join carry xy.relations z.relations) →
      (∀ yz, Extracted.summary.Summary.assemble f g h y z cut join carry = .ok yz →
        Contracts A B D f g h cut join carry x.relations yz.relations) →
      ∃ xy yz l r, Extracted.summary.Summary.assemble f g h x y cut join carry = .ok xy ∧
        Extracted.summary.Summary.assemble f g h y z cut join carry = .ok yz ∧
        Extracted.summary.Summary.assemble f g h xy z cut join carry = .ok l ∧
        Extracted.summary.Summary.assemble f g h x yz cut join carry = .ok r ∧
        l.source = x.source ∧ l.target = z.target ∧ r.source = x.source ∧ r.target = z.target ∧
        readRelations A D l.relations = readRelations A D r.relations) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ b => builder_lengths b, fun _ b => builder_finish b, ?_, fun _ _ _ => rfl,
    fun _ => space_eq, fun _ => compatible, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_,
    fun r => ⟨decode_diagonal r, decode_evidence r⟩, ?_, decode_records A B, decode_records_read A B,
    push_cuts, push_edit, identity A, fun _ => assemble A B C f g h cut join carry, ?_⟩
  · intro U F cb widths b key declared claim runs projects packed room eventsRoom hc
    by_cases empty : runs.val = []
    · refine ⟨.Err .EmptyEvent, b, ?_, by simp [empty]⟩
      simp [Extracted.step.Builder.group_with, core.slice.Slice.is_empty, empty]
    · let zero : AppendLengths := ⟨0#64#uscalar, 0#64#uscalar⟩
      obtain ⟨result, out, run, spec⟩ :=
        buildGroup b key declared claim runs cb widths projects packed room eventsRoom hc
          0 runs.val rfl zero (by have h : zero.source.val = 0 := rfl; simp [h])
          (by have h : zero.target.val = 0 := rfl; simp [h])
      refine ⟨result, out, ?_, by simpa only [empty, ite_false] using spec⟩
      simpa [Extracted.step.Builder.group_with, core.slice.Slice.is_empty, empty,
        Extracted.run.Lengths.Insts.CoreDefaultDefault.default, core.default.DefaultU64.default,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, zero] using run
  · intro U k s t
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  · intro U b m n packed
    exact ⟨_, builder_lengths b, actual_end b packed⟩
  · intro U b p packed runs room
    obtain ⟨hs, ht⟩ := actual_end b packed
    constructor
    · simp [builder_finish, UScalar.eq_equiv, hs, ht]
    · have slice : b.records.deref.val = b.records.val := by
        simp [Vec.deref, Slice.from, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]
      obtain ⟨out, ok, value⟩ := decode_records_read (version b.source) (version b.target)
        b.records.deref p (by rw [slice]; exact packed) (by rw [slice]; exact runs)
        (by rw [slice]; exact room)
      exact ⟨_, out, rfl, ok, value⟩
  · intro U F cb widths b runs start projects packed room hs ht hc
    obtain ⟨out, endChanged, run, result⟩ :=
      appendFrom b cb widths runs start projects room hs ht hc
    refine ⟨{ b with records := out, changed := endChanged }, run, rfl, result, ?_⟩
    obtain ⟨tail, eq, _, fit, offsets⟩ := result
    refine ⟨changed_bound fit offsets hc, ?_⟩
    change recordsPacked _ _ 0 0 out.val
    rw [eq]
    exact recordsPacked_append packed fit
  · intro U b out ok
    rw [builder_finish b] at ok
    simp only [Result.ok.injEq] at ok
    split at ok <;> simp_all [Extracted.step.Step.fine]
  · intro U a b l r
    by_cases same : a.key = b.key ∧ a.len = b.len
    · have h := Usize.checked_add_bv_spec l r
      cases e : Usize.checked_add l r <;> simp only [e] at h <;>
        simp [check_join, compatible, same, core.result.Result.Insts.CoreOpsTry.branch,
          Aeneas.Std.lift, e] <;> grind
    · simp [check_join, compatible, same, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro U space
    obtain ⟨relations, result, value⟩ := identity (version space) space.len rfl
    exact ⟨⟨space, space, relations⟩, by simp [Extracted.summary.Summary.identity, result], rfl, rfl, value⟩
  · intro a r ⟨hs, ht⟩ hf hr hl hb hd
    obtain ⟨e, he, ee⟩ := decode_evidence r.run
    obtain ⟨b, run, addsB⟩ := success (push_edit a (decodeRun r.run) r.source r.target e
      hs ht ee hf hr hl hb hd)
    refine ⟨b, ?_, adds_union A B a b r addsB⟩
    cases r
    simp [Relations.push_record, decode_diagonal, he, run]
  intro U x y z hxy hyz left right
  obtain ⟨xy, p, eps, _, ep⟩ := assemble A B C f g h cut join carry x y hxy
  obtain ⟨yz, q, _, eqt, eq⟩ := assemble B C D f g h cut join carry y z hyz
  obtain ⟨l, hl, els, elt, el⟩ := assemble A C D f g h cut join carry xy z (left xy p)
  obtain ⟨r, hr, ers, ert, er⟩ := assemble A B D f g h cut join carry x yz (right yz q)
  exact ⟨xy, yz, l, r, p, q, hl, hr, els.trans eps, elt, ers, ert.trans eqt,
    by rw [el, er, ep, eq, Summary.assoc]⟩
