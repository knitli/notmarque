import Marque.Bounded

/-!
# Raw lists with the same endpoint meaning

The literal right inverse has domain the image of materialize. A second
API handles lists whose decoded relations have a witness but whose order
or multiplicity the materializer would never emit.
-/
namespace Marque
variable {u : Type} {A B : Version u}

def Table.tests (t : Table A B) : Tests t.read where
  fwd i j := inferInstanceAs (Decidable ((i,j) ∈ t.fwd))
  rev j i := inferInstanceAs (Decidable ((j,i) ∈ t.rev))
  links i j e := inferInstanceAs (Decidable ((i,j,e) ∈ t.links))
  born j e := inferInstanceAs (Decidable ((j,e) ∈ t.born))
  lost i e := inferInstanceAs (Decidable ((i,e) ∈ t.lost))

def Table.repack (t : Table A B) := pack t.read t.tests

theorem Table.repack_read (t : Table A B) : t.repack.read = t.read :=
  unpack _ _

theorem Table.repack_iff (l r : Table A B) :
    l.repack = r.repack ↔ l.read = r.read :=
  ⟨fun h => l.repack_read.symm.trans ((congrArg Table.read h).trans r.repack_read),
   pack_eq _ _⟩

theorem Table.repack_twice (t : Table A B) : t.repack.repack = t.repack :=
  (t.repack.repack_iff t).mpr t.repack_read

theorem repack_materialize {A B : Version u} (x : Tree A B) :
    (materialize x).repack = materialize x :=
  match x with
  | .empty a => pack_eq _ (identityTests a) (unpack _ _)
  | .leaf p => pack_eq _ (stepTests p) (unpack _ _)
  | .node l r => pack_eq _ (joinTests (materialize l) (materialize r)) (unpack _ _)

theorem realizable_repack (t : Table A B) :
    Realizable t.repack ↔ ∃ x : Tree A B, x.evaluate = t.read :=
  ⟨fun ⟨x,h⟩ => ⟨x, (materialize_correct x).symm.trans
      ((congrArg Table.read h).trans t.repack_read)⟩,
   fun ⟨x,h⟩ => ⟨x,(repack_materialize x).symm.trans
      ((Table.repack_iff _ _).mpr ((materialize_correct x).trans h))⟩⟩

theorem realizable_literal (t : Table A B) :
    Realizable t ↔ t.repack = t ∧ ∃ x : Tree A B, x.evaluate = t.read :=
  ⟨fun ⟨x,h⟩ => h ▸ ⟨repack_materialize x,x,(materialize_correct x).symm⟩,
   fun ⟨h,w⟩ => h ▸ (realizable_repack t).mpr w⟩

def byMeaning (t : Table A B) (h : ∃ x : Tree A B, x.evaluate = t.read) :=
  canonical ⟨t.repack,(realizable_repack t).mpr h⟩

theorem byMeaning_correct (t : Table A B) (h) :
    (byMeaning t h).evaluate = t.read :=
  (materialize_correct (byMeaning t h)).symm.trans
    ((congrArg Table.read (round_trip ⟨t.repack,(realizable_repack t).mpr h⟩)).trans t.repack_read)

theorem byMeaning_iff (l r : Table A B) (a b) :
    byMeaning l a = byMeaning r b ↔ l.read = r.read :=
  ⟨fun e => (byMeaning_correct l a).symm.trans
      ((congrArg Tree.evaluate e).trans (byMeaning_correct r b)),
   fun e => congrArg canonical (Subtype.ext ((l.repack_iff r).mpr e))⟩

theorem byMeaning_minimum (t : Table A B) (h) (x : Tree A B) (hx : x.evaluate = t.read) :
    Synthesis.weight (byMeaning t h) ≤ Synthesis.weight x :=
  minimum ⟨t.repack,(realizable_repack t).mpr h⟩ x
    ((repack_materialize x).symm.trans
      ((Table.repack_iff _ _).mpr ((materialize_correct x).trans hx)))

theorem byMeaning_agrees (t : Realized A B) (h) :
    byMeaning t.val h = canonical t :=
  congrArg canonical (Subtype.ext ((realizable_literal _).mp t.property).1)

end Marque
