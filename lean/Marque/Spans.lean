import Marque.Coverage

/-!
# Half-open span queries
Restrict only the queried endpoint. Keep each original index and paired
label through all joins, even when the image has gaps or overlaps.
-/
namespace Marque

variable {u : Type} {A B C : Version u}

structure Span (a : Version u) where
  lo : Cut a
  hi : Cut a
  valid : lo ≤ hi

namespace Span

def contains (w : Span A) (x : Cell A) := w.lo.val ≤ x.val ∧ x.val < w.hi.val

/-- The identity restricted to the requested cells. -/
def mask (w : Span A) : Paths (Cell A) (Cell A) :=
  fun x y e => w.contains x ∧ x = y ∧ e = .one

def forward (w : Span A) (s : Summary A B) := w.mask.join s.links
def losses (w : Span A) (s : Summary A B) := w.mask.join s.lost
def backward (w : Span B) (s : Summary A B) := s.links.join w.mask
def introductions (w : Span B) (s : Summary A B) := s.born.join w.mask

theorem left_mask {X : Type} (w : Span A) (p : Paths (Cell A) X) (x y e) :
    w.mask.join p x y e ↔ w.contains x ∧ p x y e :=
  ⟨fun ⟨_,_,_,⟨h,rfl,rfl⟩,k,rfl⟩ => ⟨h,k⟩,
   fun ⟨h,k⟩ => ⟨x,.one,e,⟨h,rfl,rfl⟩,k,rfl⟩⟩

theorem right_mask {X : Type} (w : Span A) (p : Paths X (Cell A)) (x y e) :
    p.join w.mask x y e ↔ w.contains y ∧ p x y e :=
  ⟨fun ⟨_,a,_,k,⟨h,rfl,rfl⟩,eq⟩ => ⟨h,(a.rightId.symm.trans eq) ▸ k⟩,
   fun ⟨h,k⟩ => ⟨y,e,.one,k,⟨h,rfl,rfl⟩,e.rightId⟩⟩

theorem trace_spec (w : Span A) (p : Summary A B) (y e) :
    p.trace w.lo w.hi y e ↔ ∃ x, w.forward p x y e :=
  ⟨fun ⟨x,h,k,l⟩ => ⟨x,(left_mask w p.links x y e).mpr ⟨⟨h,k⟩,l⟩⟩,
   fun ⟨x,h⟩ =>
     let ⟨⟨l,r⟩,link⟩ := (left_mask w p.links x y e).mp h
     ⟨x,l,r,link⟩⟩

/-- Looking up both spans gives the same pairing in either order. -/
theorem same_pair (a : Span A) (b : Span B) (p : Summary A B) :
    (a.forward p).join b.mask = a.mask.join (b.backward p) :=
  Paths.assoc _ _ _

theorem forward_comp (w : Span A) (p : Summary A B) (q : Summary B C) :
    w.forward (p.comp q) = (w.forward p).join q.links :=
  (Paths.assoc _ _ _).symm

theorem backward_comp (w : Span C) (p : Summary A B) (q : Summary B C) :
    w.backward (p.comp q) = p.links.join (w.backward q) :=
  Paths.assoc _ _ _

theorem losses_comp (w : Span A) (p : Summary A B) (q : Summary B C) :
    w.losses (p.comp q) = (w.losses p).union ((w.forward p).join q.lost) := by
  simp only [losses,forward,Summary.comp,Paths.join_union,Paths.assoc]

theorem introductions_comp (w : Span C) (p : Summary A B) (q : Summary B C) :
    w.introductions (p.comp q) =
      (p.born.join (w.backward q)).union (w.introductions q) := by
  simp only [introductions,backward,Summary.comp,Paths.union_join,Paths.assoc]

theorem empty_mask (i : Cut A) : (Span.mk i i (Fin.le_refl _)).mask = Paths.empty :=
  Paths.ext fun _ _ _ =>
    ⟨fun ⟨⟨a,b⟩,_⟩ => (Nat.not_le.mpr b) a, False.elim⟩

theorem split_mask (w : Span A) (i : Cut A) (l : w.lo ≤ i) (r : i ≤ w.hi) :
    w.mask = (Span.mk w.lo i l).mask.union (Span.mk i w.hi r).mask := by
  apply Paths.ext
  intro x y e
  simp only [mask, contains, Paths.union]
  have hl : w.lo.val ≤ i.val := l
  have hr : i.val ≤ w.hi.val := r
  by_cases h : x.val < i.val
  · have : x.val < w.hi.val := Nat.lt_of_lt_of_le h hr
    simp [h,this,Nat.not_le.mpr h]
  · have ge := Nat.le_of_not_gt h
    simp [h,ge,Nat.le_trans hl ge]

theorem split_forward (w : Span A) (i : Cut A) (l : w.lo ≤ i) (r : i ≤ w.hi)
    (p : Summary A B) :
    w.forward p =
      ((Span.mk w.lo i l).forward p).union ((Span.mk i w.hi r).forward p) := by
  unfold forward
  rw [w.split_mask i l r, Paths.union_join]

theorem split_backward (w : Span B) (i : Cut B) (l : w.lo ≤ i) (r : i ≤ w.hi)
    (p : Summary A B) :
    w.backward p =
      ((Span.mk w.lo i l).backward p).union ((Span.mk i w.hi r).backward p) := by
  unfold backward
  rw [w.split_mask i l r, Paths.join_union]

end Span
end Marque
