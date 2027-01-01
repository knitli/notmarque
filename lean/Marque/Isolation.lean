import Marque.History

/-!
# Precision has consequences beyond the abstract relation algebra
For a well-formed edit history, a non-opaque path is isolated at both
ends. Its input cannot also have been deleted and its output cannot
also have been introduced. The stronger property need not hold for an
arbitrary mathematical Summary supplied without a producing history.
-/
namespace Marque

theorem Run.link_diagonal {r : Run} {i j : Nat} {e : Label} (h : r.links i j e)
    (prec : e.alignment ≠ .opaque) : r.diagonal = true := by
  grind [cases Run, Run.links, Run.diagonal, Run.evidence, Run.old, Run.new,Run.flip]

theorem Run.isolated {r : Run} {x y x' y' : Nat} {e f : Label}
    (h : r.links x y e) (p : e.alignment ≠ .opaque)
    (k : r.links x' y' f) (same : x = x' ∨ y = y') : x = x' ∧ y = y' ∧ e = f :=
  let d := Run.link_diagonal h p
  let eq := h.2.2.1 d
  let eq' := k.2.2.1 d
  ⟨same.elim id (fun h' => eq.trans (h'.trans eq'.symm)),
   same.elim (fun h' => eq.symm.trans (h'.trans eq')) id, h.2.2.2.symm.trans k.2.2.2⟩

private theorem apart {r : Run} {x y x' y' : Nat} {e : Label}
    (h : r.links x y e) (hx : r.old ≤ x') (hy : r.new ≤ y') : ¬(x = x' ∨ y = y') :=
  fun same => same.elim (fun eq => Nat.not_le.mpr h.1 (eq.symm ▸ hx))
                        (fun eq => Nat.not_le.mpr h.2.1 (eq.symm ▸ hy))

private theorem sub_injective {n a b : Nat} (ha : n ≤ a) (hb : n ≤ b)
    (h : a-n = b-n) : a = b :=
  (Nat.sub_add_cancel ha).symm.trans ((congrArg (· + n) h).trans (Nat.sub_add_cancel hb))

theorem isolated_runs : ∀ {rs : List Run} {x y x' y' : Nat} {e f : Label},
    links rs x y e → e.alignment ≠ .opaque →
    links rs x' y' f → (x = x' ∨ y = y') → x = x' ∧ y = y' ∧ e = f
  | [], _, _, _, _, _, _, h, _, _, _ => False.elim h
  | _ :: _, _, _, _, _, _, _, .inl h, p, .inl k, same => Run.isolated h p k same
  | _ :: _, _, _, _, _, _, _, .inl h, _, .inr ⟨i,j,_⟩, same =>
      False.elim (apart h i j same)
  | _ :: _, _, _, _, _, _, _, .inr ⟨i,j,_⟩, _, .inl k, same =>
      False.elim (apart k i j (same.imp Eq.symm Eq.symm))
  | r :: _, _, _, _, _, _, _, .inr ⟨i,j,h⟩, p, .inr ⟨i',j',k⟩, same =>
      let ⟨u,v,w⟩ := isolated_runs h p k
        (same.imp (congrArg (· - r.old)) (congrArg (· - r.new)))
      ⟨sub_injective i i' u, sub_injective j j' v, w⟩

theorem excludes_fresh : ∀ {rs : List Run} {x y : Nat} {e : Label},
    links rs x y e → ¬fresh rs y
  | [], _, _, _, h => False.elim h
  | _ :: _, _, _, _, .inl h =>
      fun f => f.elim (fun a => Nat.not_lt_zero _ (a.1 ▸ h.1)) (fun b => Nat.not_le.mpr h.2.1 b.1)
  | _ :: _, _, _, _, .inr ⟨_,hy,h⟩ =>
      fun f => f.elim (fun a => Nat.not_le.mpr a.2 hy) (fun b => excludes_fresh h b.2)

theorem Run.mirror {r : Run} {x y : Nat} {e : Label} (h : r.links x y e) :
    r.flip.links y x e := by
  grind [cases Run, Run.links, Run.new, Run.flip, Run.old, Run.evidence, Run.diagonal]
theorem mirror_links : ∀ {rs : List Run} {x y : Nat} {e : Label},
    links rs x y e → links (rs.map Run.flip) y x e
  | [], _, _, _, h => False.elim h
  | _ :: _, _, _, _, .inl h => Or.inl (Run.mirror h)
  | r :: _, x, y, _, .inr ⟨hx,hy,h⟩ =>
    let eq : r.flip.new = r.old := congrArg Run.old r.flip_flip
    Or.inr ⟨hy, eq.symm ▸ hx,
      show links _ (y-r.new) (x-r.flip.new) _ from
        (congrArg (fun n => links _ (y-r.new) (x-n) _) eq).symm ▸ mirror_links h⟩

variable {u : Type} {A B C : Version u}

structure Isolated (s : Summary A B) : Prop where
  unique : ∀ {x y x' y' e f}, s.links x y e → e.alignment ≠ .opaque →
    s.links x' y' f → (x = x' ∨ y = y') → x = x' ∧ y = y' ∧ e = f
  survives : ∀ {x y e}, s.links x y e → e.alignment ≠ .opaque → ∀ f, ¬s.lost x () f
  original : ∀ {x y e}, s.links x y e → e.alignment ≠ .opaque → ∀ f, ¬s.born () y f

theorem Step.isolated (p : Step A B) : Isolated p.read where
  unique h prec k same :=
    let ⟨u,v,w⟩ := isolated_runs h prec k (same.imp (congrArg Fin.val) (congrArg Fin.val))
    ⟨Fin.ext u,Fin.ext v,w⟩
  survives h _ _ f := excludes_fresh (mirror_links h) f.1
  original h _ _ f := excludes_fresh h f.1

theorem Isolated.identity : Isolated (Summary.identity A) where
  unique h _ k same :=
    let a := h.1
    let b := k.1
    ⟨same.elim id (fun s => a.trans (s.trans b.symm)),
      same.elim (fun s => a.symm.trans (s.trans b)) id, h.2.trans k.2.symm⟩
  survives _ _ _ h := h
  original _ _ _ h := h

theorem Label.precise {a b : Label} (h : (a.follow b).alignment ≠ .opaque) :
    a.alignment ≠ .opaque ∧ b.alignment ≠ .opaque :=
  not_or.mp (fun k => h ((Alignment.opaque_iff _ _).mpr k))
theorem Isolated.comp {p : Summary A B} {q : Summary B C}
    (l : Isolated p) (r : Isolated q) : Isolated (p.comp q) where
  unique h prec k same :=
    let ⟨_,a,b,h₁,h₂,he⟩ := h
    let ⟨_,_,_,k₁,k₂,ke⟩ := k
    let ⟨pa,pb⟩ := Label.precise (a := a) (b := b) (he.symm ▸ prec)
    let mid := same.elim
      (fun src => (l.unique h₁ pa k₁ (Or.inl src)).2.1)
      (fun dst => (r.unique h₂ pb k₂ (Or.inr dst)).1)
    let ⟨src,_,ha⟩ := l.unique h₁ pa k₁ (Or.inr mid)
    let ⟨_,dst,hb⟩ := r.unique h₂ pb k₂ (Or.inl mid)
    ⟨src, dst, he.symm.trans (((congrArg (fun t => Label.follow t b) ha).trans
        (congrArg (Label.follow _) hb)).trans ke)⟩
  survives h prec _ f :=
    let ⟨_,a,b,h₁,h₂,he⟩ := h
    let ⟨pa,pb⟩ := Label.precise (a := a) (b := b) (he.symm ▸ prec)
    f.elim (l.survives h₁ pa _) (fun ⟨_,_,_,k₁,k₂,_⟩ =>
      let eq := (l.unique h₁ pa k₁ (Or.inl rfl)).2.1
      r.survives h₂ pb _ (eq.symm ▸ k₂))
  original h prec _ f :=
    let ⟨_,a,b,h₁,h₂,he⟩ := h
    let ⟨pa,pb⟩ := Label.precise (a := a) (b := b) (he.symm ▸ prec)
    f.elim (fun ⟨_,_,_,k₁,k₂,_⟩ =>
      let eq := (r.unique h₂ pb k₂ (Or.inr rfl)).1
      l.original h₁ pa _ (eq.symm ▸ k₁)) (r.original h₂ pb _)

theorem Tree.isolated {A B : Version u} : ∀ t : Tree A B, Isolated t.evaluate
  | .empty _ => .identity
  | .leaf p => p.isolated
  | .node l r => l.isolated.comp r.isolated
end Marque
