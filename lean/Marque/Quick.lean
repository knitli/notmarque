import Marque.Exact
import Marque.Routes

/-!
# Verified candidate comparison
First check required cut placements. For surviving trees, existential tests
on labels can enumerate the observed links rather than all label combinations.
The final comparison still requires literal equality of all five fields.
-/
namespace Marque.Synthesis
variable {u : Type} {A B C : Version u}

private def edges (l : Table A B) (r : Table B C)
    (x : Cell A) (z : Cell C) (e : Label) :
    Decidable (∃ (y : Cell B) (a b : Label),
      (x,y,a) ∈ l.links ∧ (y,z,b) ∈ r.links ∧ a.follow b = e) :=
  decidable_of_iff
    (∃ s ∈ l.links, ∃ t ∈ r.links, s.1 = x ∧ s.2.1 = t.1 ∧ t.2.1 = z ∧
      s.2.2.follow t.2.2 = e)
    ⟨fun ⟨⟨_,y,a⟩,hs,⟨j,k,b⟩,ht,hx,hy,hz,he⟩ =>
      ⟨y,a,b,hx ▸ hs,(show k = z from hz) ▸ (show j = y from hy.symm) ▸ ht,he⟩,
     fun ⟨y,a,b,hs,ht,he⟩ => ⟨(x,y,a),hs,(y,z,b),ht,rfl,rfl,rfl,he⟩⟩

private def begins (l : Table A B) (r : Table B C) (z : Cell C) (e : Label) :
    Decidable (∃ (y : Cell B) (a b : Label),
      (y,a) ∈ l.born ∧ (y,z,b) ∈ r.links ∧ a.follow b = e) :=
  decidable_of_iff
    (∃ s ∈ l.born, ∃ t ∈ r.links, s.1 = t.1 ∧ t.2.1 = z ∧ s.2.follow t.2.2 = e)
    ⟨fun ⟨⟨y,a⟩,hs,⟨j,k,b⟩,ht,hy,hz,he⟩ =>
      ⟨y,a,b,hs,(show k = z from hz) ▸ (show j = y from hy.symm) ▸ ht,he⟩,
     fun ⟨y,a,b,hs,ht,he⟩ => ⟨(y,a),hs,(y,z,b),ht,rfl,rfl,he⟩⟩

private def ends (l : Table A B) (r : Table B C) (x : Cell A) (e : Label) :
    Decidable (∃ (y : Cell B) (a b : Label),
      (x,y,a) ∈ l.links ∧ (y,b) ∈ r.lost ∧ a.follow b = e) :=
  decidable_of_iff
    (∃ s ∈ l.links, ∃ t ∈ r.lost, s.1 = x ∧ s.2.1 = t.1 ∧ s.2.2.follow t.2 = e)
    ⟨fun ⟨⟨_,y,a⟩,hs,⟨j,b⟩,ht,hx,hy,he⟩ =>
      ⟨y,a,b,hx ▸ hs,(show j = y from hy.symm) ▸ ht,he⟩,
     fun ⟨y,a,b,hs,ht,he⟩ => ⟨(x,y,a),hs,(y,b),ht,rfl,rfl,he⟩⟩

private def sparse (l : Table A B) (r : Table B C) : Tests (l.read.comp r.read) where
  fwd := (joinTests l r).fwd
  rev := (joinTests l r).rev
  links := edges l r
  born z e := @instDecidableOr _ _ (begins l r z e) (inferInstanceAs (Decidable ((z,e) ∈ r.born)))
  lost x e := @instDecidableOr _ _ (inferInstanceAs (Decidable ((x,e) ∈ l.lost))) (ends l r x e)

private def combine (l : Table A B) (r : Table B C) := pack _ (sparse l r)

private theorem combine_eq (l : Table A B) (r : Table B C) :
    combine l r = l.join r :=
  pack_eq _ _ rfl

def fast {A B : Version u} : Tree A B → Table A B
  | .empty a => materialize (.empty a)
  | .leaf p => materialize (.leaf p)
  | .node l r => combine (fast l) (fast r)

theorem fast_eq {A B : Version u} : ∀ t : Tree A B, fast t = materialize t
  | .empty _ => rfl
  | .leaf _ => rfl
  | .node l r => by rw [fast,fast_eq l,fast_eq r,combine_eq,materialize]

private def forward {A B : Version u} : ∀ (t : Tree A B) (x : Cut A) (y : Cut B),
    Decidable (t.evaluate.fwd x y)
  | .empty _, x, y => decEq x y
  | .leaf p, x, y => (stepTests p).fwd x y
  | .node (b := c) l r, x, y =>
    letI _i (z : Cut c) := forward l x z
    letI _j (z : Cut c) := forward r z y
    inferInstanceAs (Decidable (∃ z, l.evaluate.fwd x z ∧ r.evaluate.fwd z y))

private def backward {A B : Version u} : ∀ (t : Tree A B) (y : Cut B) (x : Cut A),
    Decidable (t.evaluate.rev y x)
  | .empty _, y, x => decEq y x
  | .leaf p, y, x => (stepTests p).rev y x
  | .node (b := c) l r, y, x =>
    letI _i (z : Cut c) := backward r y z
    letI _j (z : Cut c) := backward l z x
    inferInstanceAs (Decidable (∃ z, r.evaluate.rev y z ∧ l.evaluate.rev z x))

def passes (t : Table A B) (x : Tree A B) :=
  t.fwd.all (fun (a,b) => @decide _ (forward x a b)) &&
  t.rev.all (fun (b,a) => @decide _ (backward x b a))

theorem passes_self (x : Tree A B) : passes (materialize x) x = true := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [← materialize_correct x]
  exact ⟨fun _ h => h,fun _ h => h⟩

private def required (t : Table A B) (x : Tree A B) :=
  t.links.all (fun (a,b,e) => decide (e ∈ routes x a b))

private theorem required_self (x : Tree A B) : required (materialize x) x = true :=
  List.all_eq_true.mpr (fun (i,j,e) h => decide_eq_true
    ((routes_correct x i j e).mpr
      ((materialize_correct x) ▸ (show (materialize x).read.links i j e from h))))

def accepts (t : Table A B) (x : Tree A B) : Bool :=
  (required t x && passes t x) && decide (fast x = t)

theorem accepts_iff (t : Table A B) (x : Tree A B) :
    accepts t x = true ↔ materialize x = t :=
  (Bool.and_eq_true _ _).to_iff.trans
    ⟨fun h => (fast_eq x).symm.trans (of_decide_eq_true h.2),
     fun e => ⟨(Bool.and_eq_true _ _).to_iff.mpr ⟨e ▸ required_self x, e ▸ passes_self x⟩,
      decide_eq_true ((fast_eq x).trans e)⟩⟩

end Marque.Synthesis
