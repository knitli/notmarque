import Extracted
import Marque.Blocks
import Marque.Runs
import Marque.Summary

open Aeneas.Std Extracted.summary Extracted.trace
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
  fun i j => ∃ b ∈ v.slice.val,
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
    (s ≤ i ∧ fresh [r.flip] (i - s) ∧ e = .one))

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
      List.mem_singleton, exists_eq_left, he, Block.denote] <;>
    cases r <;> simp [Run.old, Run.new, Run.flip, Run.evidence, Run.links, Run.diagonal,
      fresh, Label.one] at * <;> grind

private theorem identity (len : U64) (size : A.size = len.val) :
    ∃ out, Relations.diagonal len = .ok out ∧ readRelations A A out = Summary.identity A := by
  unfold Relations.diagonal Vec.push
  have capacity : 1 ≤ U32.max := by scalar_tac
  have clone (v : Vec CutBlock) : CloneVec.clone CutBlock.Insts.CoreCloneClone v = .ok v := by
    have ok := Slice.clone_spec (s := v.slice) (clone := CutBlock.Insts.CoreCloneClone.clone)
      (fun _ _ => rfl)
    unfold CloneVec.clone
    cases h : Slice.clone CutBlock.Insts.CoreCloneClone.clone v.slice <;> simp [h] at ok
    simp [← ok]
  split_ifs <;> simp [lift, clone, Vec.new, Vec.from, Vec.val, capacity, readRelations,
    Summary.identity, funext_iff, born, lost, terminal, Paths.empty, cuts, block, links, linked, Block.denote,
    Paths.same, label, Label.one, Extracted.Label.IDENTITY, alloc.slice.Slice.into_vec,
    Aeneas.Std.Array.to_slice, Aeneas.Std.Array.make, ← size, Fin.ext_iff] <;> grind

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

private theorem assemble (x y : Relations) (ok : Contracts A B C f g h cut join carry x y) :
    ∃ out, Relations.assemble f g h x y cut join carry = .ok out ∧
      readRelations A C out = (readRelations A B x).comp (readRelations B C y) := by
  obtain ⟨a, ha, ea⟩ := ok.forward
  obtain ⟨b, hb, eb⟩ := ok.reverse
  obtain ⟨c, hc, ec⟩ := ok.link
  obtain ⟨d, hd, ed⟩ := ok.birth
  obtain ⟨e, he, ee⟩ := ok.loss
  refine ⟨⟨a, b, c, d, e⟩, ?_, ?_⟩
  · simp [Relations.assemble, ha, hb, hc, hd, he]
  · simp only [readRelations, Summary.comp, ea, eb, ec, ed, ee]

theorem refines :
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
    (∀ x y, Contracts A B C f g h cut join carry x y →
      ∃ out, Relations.assemble f g h x y cut join carry = .ok out ∧
        readRelations A C out = (readRelations A B x).comp (readRelations B C y)) ∧
    (∀ x y z, Contracts A B C f g h cut join carry x y → Contracts B C D f g h cut join carry y z →
      (∀ xy, Relations.assemble f g h x y cut join carry = .ok xy →
        Contracts A C D f g h cut join carry xy z) →
      (∀ yz, Relations.assemble f g h y z cut join carry = .ok yz →
        Contracts A B D f g h cut join carry x yz) →
      ∃ xy yz l r, Relations.assemble f g h x y cut join carry = .ok xy ∧
        Relations.assemble f g h y z cut join carry = .ok yz ∧
        Relations.assemble f g h xy z cut join carry = .ok l ∧
        Relations.assemble f g h x yz cut join carry = .ok r ∧
        readRelations A D l = readRelations A D r) := by
  refine ⟨push_cuts, push_edit, identity A, assemble A B C f g h cut join carry, ?_⟩
  intro x y z hxy hyz left right
  obtain ⟨xy, p, ep⟩ := assemble A B C f g h cut join carry x y hxy
  obtain ⟨yz, q, eq⟩ := assemble B C D f g h cut join carry y z hyz
  obtain ⟨l, hl, el⟩ := assemble A C D f g h cut join carry xy z (left xy p)
  obtain ⟨r, hr, er⟩ := assemble A B D f g h cut join carry x yz (right yz q)
  exact ⟨xy, yz, l, r, p, q, hl, hr, by rw [el, er, ep, eq, Summary.assoc]⟩
