import Marque.Paths

/-!
# Endpoint observations
Version keys and lengths index the types. An ill-typed join cannot be formed.
The unit tag is shared by every version inside a history.
-/
namespace Marque

structure Version (u : Type) where
  key : Nat
  size : Nat
  deriving DecidableEq, Repr

variable {u : Type} {A B C D : Version u}

abbrev Cut (v : Version u) := Fin (v.size + 1)
abbrev Cell (v : Version u) := Fin v.size

structure Summary (A B : Version u) where
  fwd : Relation (Cut A) (Cut B)
  rev : Relation (Cut B) (Cut A)
  links : Paths (Cell A) (Cell B)
  born : Paths Unit (Cell B)
  lost : Paths (Cell A) Unit

namespace Summary

def identity (a : Version u) : Summary a a :=
  ⟨Eq, Eq, Paths.same, Paths.empty, Paths.empty⟩

def comp (p : Summary A B) (q : Summary B C) : Summary A C where
  fwd := via p.fwd q.fwd
  rev := via q.rev p.rev
  links := p.links.join q.links
  born := (p.born.join q.links).union q.born
  lost := p.lost.union (p.links.join q.lost)

/-- Equality of all five fields, including asymmetric cuts and partial loss. -/
theorem assoc (p : Summary A B) (q : Summary B C) (r : Summary C D) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  simp only [comp, via_assoc, Paths.join_union, Paths.union_join, Paths.assoc, Paths.union_assoc]

@[simp] theorem id_left (p : Summary A B) : (identity A).comp p = p := by
  simp [identity, comp]

@[simp] theorem id_right (p : Summary A B) : p.comp (identity B) = p := by
  simp [identity, comp]

/-- Reverse content queries read the same witnessed edges. -/
def origins (p : Summary A B) (y : Cell B) (x : Cell A) := p.links x y

theorem origins_iff (p : Summary A B) (x : Cell A) (y : Cell B) (e : Label) :
    p.origins y x e ↔ p.links x y e := Iff.rfl

def trace (p : Summary A B) (lo hi : Cut A) (y : Cell B) (e : Label) :=
  ∃ x : Cell A, lo.val ≤ x.val ∧ x.val < hi.val ∧ p.links x y e

theorem empty_trace (p : Summary A B) (i : Cut A) (y : Cell B) (e : Label) :
    ¬ p.trace i i y e :=
  fun ⟨_,h,k,_⟩ => (Nat.not_le.mpr k) h

theorem loss_persists {p : Summary A B} (q : Summary B C) {x e}
    (h : p.lost x () e) : (p.comp q).lost x () e := Or.inl h

theorem birth_persists (p : Summary A B) {q : Summary B C} {y e}
    (h : q.born () y e) : (p.comp q).born () y e := Or.inr h

/-- The step before a cut collapse may still have been ambiguous. -/
theorem collapse (p : Summary A B) (q : Summary B C)
    (y : Cut C) (h : ∀ b c, q.fwd b c → c = y) (a : Cut A) (c : Cut C)
    (k : (p.comp q).fwd a c) : c = y :=
  match k with | ⟨b,_,bc⟩ => h b c bc

end Summary
end Marque
