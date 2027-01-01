import Marque.Table

/-!
# Literal equality for tables in the image of materialize
Tests are unique. Thus a packed summary has fixed list order and multiplicity.
Arbitrary external lists need not have this property.
-/
namespace Marque
variable {u : Type} {A B : Version u}

theorem Table.ext_iff (l r : Table A B) :
    l = r ↔ l.fwd = r.fwd ∧ l.rev = r.rev ∧ l.links = r.links ∧
      l.born = r.born ∧ l.lost = r.lost :=
  ⟨fun h => h ▸ ⟨rfl,rfl,rfl,rfl,rfl⟩, by grind [cases Table]⟩

instance Table.decEq : DecidableEq (Table A B) :=
  fun l r => decidable_of_iff _ (l.ext_iff r).symm

private theorem unique_tests (s : Summary A B) (a b : Tests s) : a = b :=
  match a, b with
  | ⟨f,r,l,x,y⟩, ⟨f',r',l',x',y'⟩ =>
    Tests.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
      ⟨Subsingleton.elim f f', Subsingleton.elim r r', Subsingleton.elim l l',
       Subsingleton.elim x x', Subsingleton.elim y y'⟩

theorem pack_eq {p q : Summary A B} (dp : Tests p) (dq : Tests q)
    (h : p = q) : pack p dp = pack q dq :=
  by
    subst q
    exact congrArg _ (unique_tests p dp dq)

private theorem packed (t : Tree A B) : ∃ (s : Summary A B) (d : Tests s), materialize t = pack s d :=
  match t with
  | .empty _ => ⟨_,identityTests _,rfl⟩
  | .leaf p => ⟨_,stepTests p,rfl⟩
  | .node l r => ⟨_,joinTests (materialize l) (materialize r),rfl⟩

theorem materialize_eq_iff (l r : Tree A B) :
    materialize l = materialize r ↔ l.evaluate = r.evaluate :=
  ⟨fun h => (materialize_correct l).symm.trans
      ((congrArg Table.read h).trans (materialize_correct r)),
   fun h =>
     let ⟨_,a,hl⟩ := packed l
     let ⟨_,b,hr⟩ := packed r
     let L := ((congrArg Table.read hl).trans (unpack _ a)).symm.trans (materialize_correct l)
     let R := ((congrArg Table.read hr).trans (unpack _ b)).symm.trans (materialize_correct r)
     hl.trans ((pack_eq a b (L.trans (h.trans R.symm))).trans hr.symm)⟩

end Marque
