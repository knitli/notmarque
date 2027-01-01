import Marque.Claims
import Marque.Cuts

/-!
# Total accounting
Every output unit has either a source path or an introduced origin.
Every input unit has either a final path or a loss endpoint. Both
outcomes may coexist on different paths through an opaque change.
-/
namespace Marque

private theorem local_source {r : Run} {j : Nat} (hj : j < r.new) (h : r.old ≠ 0) :
    ∃ i e, i < r.old ∧ r.links i j e :=
  ⟨if r.diagonal then j else 0, r.evidence, by grind [Run.links, Run.equal_width]⟩

theorem account_output : ∀ {rs : List Run} {j : Nat}, j < targetLen rs →
    fresh rs j ∨ ∃ i e, i < sourceLen rs ∧ links rs i j e
  | [], _, hj => False.elim (Nat.not_lt_zero _ hj)
  | r :: rs, j, hj =>
    if front : j < r.new then
      if inserted : r.old = 0 then Or.inl (Or.inl ⟨inserted,front⟩)
      else
        let ⟨i,e,hi,h⟩ := local_source front inserted
        Or.inr ⟨i,e,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),Or.inl h⟩
    else
      let bound : j < r.new + targetLen rs := hj
      let ge := Nat.le_of_not_gt front
      let rest : j - r.new < targetLen rs := by omega
      (account_output rest).elim (fun f => Or.inl (Or.inr ⟨ge,f⟩))
        (fun ⟨i,e,hi,h⟩ =>
          Or.inr ⟨r.old+i,e,Nat.add_lt_add_left hi _,
            Or.inr ⟨Nat.le_add_right _ _, ge, (Nat.add_sub_cancel_left r.old i).symm ▸ h⟩⟩)

variable {u : Type} {A B C : Version u}

structure Covered (p : Summary A B) : Prop where
  src : ∀ x, (∃ e, p.lost x () e) ∨ ∃ y e, p.links x y e
  dst : ∀ y, (∃ e, p.born () y e) ∨ ∃ x e, p.links x y e

theorem Covered.identity : Covered (Summary.identity A) where
  src x := Or.inr ⟨x,.one,rfl,rfl⟩
  dst y := Or.inr ⟨y,.one,rfl,rfl⟩

theorem Step.account (p : Step A B) : Covered p.read where
  src x :=
    let bound : x.val < targetLen (p.runs.map Run.flip) :=
      ((flipped_dst p.runs).trans p.coversSource).symm ▸ x.isLt
    (account_output bound).elim (fun h => Or.inl ⟨.one,h,rfl⟩)
       (fun ⟨y,e,hy,h⟩ =>
         let lt : y < B.size := ((flipped_src p.runs).trans p.coversTarget) ▸ hy
         let same : (p.runs.map Run.flip).map Run.flip = p.runs :=
           List.map_map.trans ((List.map_congr_left (fun r _ => Run.flip_flip r)).trans (List.map_id p.runs))
         Or.inr ⟨⟨y,lt⟩,e,show links p.runs x.val y e from same ▸ mirror_links h⟩)
  dst y :=
    let bound : y.val < targetLen p.runs := p.coversTarget.symm ▸ y.isLt
    (account_output bound).elim (fun h => Or.inl ⟨.one,h,rfl⟩)
      (fun ⟨x,e,hx,h⟩ => Or.inr ⟨⟨x,p.coversSource ▸ hx⟩,e,h⟩)
theorem Covered.comp {p : Summary A B} {q : Summary B C}
    (l : Covered p) (r : Covered q) : Covered (p.comp q) where
  src x := (l.src x).elim (fun ⟨e,h⟩ => Or.inl ⟨e,Or.inl h⟩)
    (fun ⟨y,a,k⟩ => (r.src y).elim
      (fun ⟨b,h⟩ => Or.inl ⟨a.follow b,Or.inr ⟨y,a,b,k,h,rfl⟩⟩)
      (fun ⟨z,b,h⟩ => Or.inr ⟨z,a.follow b,y,a,b,k,h,rfl⟩))
  dst z := (r.dst z).elim (fun ⟨e,h⟩ => Or.inl ⟨e,Or.inr h⟩)
    (fun ⟨y,b,k⟩ => (l.dst y).elim
      (fun ⟨a,h⟩ => Or.inl ⟨a.follow b,Or.inl ⟨y,a,b,h,k,rfl⟩⟩)
      (fun ⟨x,a,h⟩ => Or.inr ⟨x,a.follow b,y,a,b,h,k,rfl⟩))

theorem Tree.covered {A B : Version u} : ∀ t : Tree A B, Covered t.evaluate
  | .empty _ => .identity
  | .leaf p => p.account
  | .node l r => l.covered.comp r.covered

theorem table_covered (t : Tree A B) : Covered (materialize t).read :=
  (materialize_correct t).symm ▸ t.covered

/-- The guarantees survive even when only the table remains. -/
theorem contract (t : Tree A B) :
    let s := (materialize t).read
    s = t.sequence.observe ∧ Covered s ∧ Isolated s ∧ OrderedCuts s.fwd ∧ OrderedCuts s.rev :=
  ⟨discard_history t, table_covered t, table_isolated t,
    (materialize_correct t).symm ▸ t.ordered⟩
end Marque
