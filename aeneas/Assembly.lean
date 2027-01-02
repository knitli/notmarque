import Extracted
import Marque.Blocks
import Marque.Summary

open Aeneas.Std Marque Extracted.summary Extracted.trace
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

private def cuts (v : Vec CutBlock) : Relation (Cut A) (Cut B) :=
  fun i j => ∃ b ∈ v.slice.val,
    Block.denote ⟨(b.from.1.val, b.from.2.val), (b.to.1.val, b.to.2.val), b.diagonal⟩ 0 i.val j.val

private def links (v : Vec Link) : Paths (Cell A) (Cell B) :=
  fun i j e => ∃ x ∈ v.slice.val, label x.label = e ∧
    Block.denote ⟨(x.source.start.val, x.source.end.val), (x.target.start.val, x.target.end.val),
      (label x.label).alignment != .opaque⟩ 1 i.val j.val

private def terminal (v : Vec AnonymousTerminal) (i : Nat) (e : Label) :=
  ∃ t ∈ v.slice.val, label t.label = e ∧ t.query.start.val ≤ i ∧ i < t.query.end.val

private def born (v : Vec AnonymousTerminal) : Paths Unit (Cell A) :=
  fun _ j => terminal v j.val

private def lost (v : Vec AnonymousTerminal) : Paths (Cell A) Unit :=
  fun i _ => terminal v i.val

private def readRelations (x : Relations) : Summary A B :=
  ⟨cuts A B x.forward, cuts B A x.reverse, links A B x.links, born B x.born, lost A x.lost⟩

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
    Summary.identity, funext_iff, born, lost, terminal, Paths.empty, cuts, links, Block.denote,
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
  refine ⟨identity A, assemble A B C f g h cut join carry, ?_⟩
  intro x y z hxy hyz left right
  obtain ⟨xy, p, ep⟩ := assemble A B C f g h cut join carry x y hxy
  obtain ⟨yz, q, eq⟩ := assemble B C D f g h cut join carry y z hyz
  obtain ⟨l, hl, el⟩ := assemble A C D f g h cut join carry xy z (left xy p)
  obtain ⟨r, hr, er⟩ := assemble A B D f g h cut join carry x yz (right yz q)
  exact ⟨xy, yz, l, r, p, q, hl, hr, by rw [el, er, ep, eq, Summary.assoc]⟩
