import Marque.History

/-!
# Placement laws
Moving a source cut to the left admits SOME image no farther right than
the original image, and dually for rightward movement. This is weaker than
ordering every pair of images. It suffices to compose extreme choices.
-/
namespace Marque

theorem Run.first (r : Run) : r.cuts 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ⟨rfl,rfl⟩⟩

theorem Run.last (r : Run) : r.cuts r.old r.new :=
  ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

theorem first_cut : ∀ rs, cuts rs 0 0
  | [] => ⟨rfl,rfl⟩
  | r :: _ => Or.inl r.first

theorem Run.moveLeft {r : Run} {x y i : Nat} (h : r.cuts x y) (hi : i ≤ x) :
    ∃ j, r.cuts i j ∧ j ≤ y :=
  if eq : i = x then ⟨y, eq.symm ▸ h, Nat.le_refl _⟩
  else ⟨if r.diagonal then i else 0, by grind [Run.cuts, Run.equal_width]⟩

theorem Run.moveRight {r : Run} {x y i : Nat} (h : r.cuts x y) (hi : x ≤ i) (u : i ≤ r.old) :
    ∃ j, r.cuts i j ∧ y ≤ j :=
  if eq : i = x then ⟨y, eq.symm ▸ h, Nat.le_refl _⟩
  else ⟨if r.diagonal then i else r.new, by grind [Run.cuts, Run.equal_width]⟩

@[simp] theorem width_src (r : Run) (rs : List Run) :
    sourceLen (r :: rs) = r.old + sourceLen rs := rfl

@[simp] theorem width_dst (r : Run) (rs : List Run) :
    targetLen (r :: rs) = r.new + targetLen rs := rfl

theorem cut_bound : ∀ {rs : List Run} {x y : Nat}, cuts rs x y → y ≤ targetLen rs
  | [], _, _, h => Nat.le_of_eq h.2
  | r :: rs, _, _, Or.inl h => Nat.le_trans h.2.1 (Nat.le_add_right r.new (targetLen rs))
  | _ :: _, _, _, Or.inr ⟨_,_,h⟩ => Nat.sub_le_iff_le_add'.mp (cut_bound h)

theorem suffix_cut (r : Run) {rs : List Run} {i j : Nat} (hi : r.old ≤ i)
    (h : cuts rs (i-r.old) j) : cuts (r :: rs) i (r.new+j) :=
  Or.inr ⟨hi, Nat.le_add_right _ _, (Nat.add_sub_cancel_left r.new j).symm ▸ h⟩

theorem leftward : ∀ {rs : List Run} {x y i : Nat}, cuts rs x y → i ≤ x →
    ∃ j, cuts rs i j ∧ j ≤ y
  | [], _, _, _, h, hi =>
    ⟨0, ⟨Nat.eq_zero_of_le_zero (h.1 ▸ hi),rfl⟩, Nat.zero_le _⟩
  | _ :: _, _, _, _, Or.inl h, hi =>
    let ⟨j,k,l⟩ := Run.moveLeft h hi
    ⟨j,Or.inl k,l⟩
  | r :: _, _, _, i, Or.inr ⟨_,hy,h⟩, hi =>
    if u : r.old ≤ i then
      let ⟨j,k,l⟩ := leftward h (Nat.sub_le_sub_right hi r.old)
      ⟨r.new+j, suffix_cut r u k, Nat.le_trans (Nat.add_le_add_left l r.new)
        (Nat.le_of_eq (Nat.add_sub_of_le hy))⟩
    else
      let ⟨j,k,l⟩ := Run.moveLeft r.last (Nat.le_of_not_ge u)
      ⟨j,Or.inl k,Nat.le_trans l hy⟩
theorem rightward : ∀ {rs : List Run} {x y i : Nat}, cuts rs x y → x ≤ i →
    i ≤ sourceLen rs → ∃ j, cuts rs i j ∧ y ≤ j
  | [], _, _, _, h, _, lim => ⟨0, ⟨Nat.eq_zero_of_le_zero lim,rfl⟩, Nat.le_of_eq h.2⟩
  | r :: rs, _, _, i, Or.inl h, hi, lim =>
    if u : i ≤ r.old then
      let ⟨j,k,l⟩ := Run.moveRight h hi u
      ⟨j,Or.inl k,l⟩
    else
      let ⟨j,k,_⟩ := rightward (first_cut rs) (Nat.zero_le (i-r.old))
        (Nat.sub_le_iff_le_add'.mpr lim)
      ⟨r.new+j, suffix_cut r (Nat.le_of_not_ge u) k, Nat.le_trans h.2.1 (Nat.le_add_right _ _)⟩
  | r :: _, _, _, _, Or.inr ⟨hx,_,h⟩, hi, lim =>
    let ⟨j,k,l⟩ := rightward h (Nat.sub_le_sub_right hi r.old) (Nat.sub_le_iff_le_add'.mpr lim)
    ⟨r.new+j, suffix_cut r (Nat.le_trans hx hi) k, Nat.sub_le_iff_le_add'.mp l⟩

theorem flipped_src (rs : List Run) : sourceLen (rs.map Run.flip) = targetLen rs :=
  congrArg List.sum (List.map_map (f := Run.flip) (g := Run.old) (l := rs))
theorem flipped_dst (rs : List Run) : targetLen (rs.map Run.flip) = sourceLen rs :=
  congrArg List.sum (List.map_map.trans
    (List.map_congr_left fun r _ => congrArg Run.old r.flip_flip))

variable {n m k : Nat}

structure OrderedCuts (r : Relation (Fin n) (Fin m)) : Prop where
  total : ∀ x, ∃ y, r x y
  lower : ∀ {x y i}, r x y → i ≤ x → ∃ j, r i j ∧ j ≤ y
  upper : ∀ {x y i}, r x y → x ≤ i → ∃ j, r i j ∧ y ≤ j

theorem boundedCuts (rs : List Run) (src : sourceLen rs = n) (dst : targetLen rs = m) :
    OrderedCuts (fun (x : Fin (n+1)) (y : Fin (m+1)) => cuts rs x.val y.val) where
  total x :=
    let ⟨j,k,_⟩ := rightward (first_cut rs) (Nat.zero_le x.val)
      (src.symm ▸ Nat.le_of_lt_succ x.isLt)
    ⟨⟨j,Nat.lt_succ_of_le (Nat.le_trans (cut_bound k) (Nat.le_of_eq dst))⟩,k⟩
  lower {x y i} h hi :=
    let ⟨j,k,l⟩ := leftward h (show i.val ≤ x.val from hi)
    ⟨⟨j,Nat.lt_of_le_of_lt l y.isLt⟩, k, l⟩
  upper {x _ i} h hi :=
    let ⟨j,k,l⟩ := rightward h (show x.val ≤ i.val from hi)
      (src.symm ▸ Nat.le_of_lt_succ i.isLt)
    ⟨⟨j,Nat.lt_succ_of_le (Nat.le_trans (cut_bound k) (Nat.le_of_eq dst))⟩, k, l⟩

theorem OrderedCuts.comp {p : Relation (Fin n) (Fin m)} {q : Relation (Fin m) (Fin k)}
    (l : OrderedCuts p) (r : OrderedCuts q) : OrderedCuts (via p q) where
  total x :=
    let ⟨y,h⟩ := l.total x
    let ⟨z,k⟩ := r.total y
    ⟨z,y,h,k⟩
  lower h hi :=
    let ⟨_,a,b⟩ := h
    let ⟨y,h₁,k₁⟩ := l.lower a hi
    let ⟨z,h₂,k₂⟩ := r.lower b k₁
    ⟨z,⟨y,h₁,h₂⟩,k₂⟩
  upper h hi :=
    let ⟨_,a,b⟩ := h
    let ⟨y,h₁,k₁⟩ := l.upper a hi
    let ⟨z,h₂,k₂⟩ := r.upper b k₁
    ⟨z,⟨y,h₁,h₂⟩,k₂⟩

theorem OrderedCuts.identity : OrderedCuts (Eq (α := Fin n)) where
  total x := ⟨x,rfl⟩
  lower := fun h hi => ⟨_,rfl, h ▸ hi⟩
  upper := fun h hi => ⟨_,rfl, h ▸ hi⟩
theorem Tree.ordered {u : Type} {a b : Version u} :
    ∀ p : Tree a b, OrderedCuts p.evaluate.fwd ∧ OrderedCuts p.evaluate.rev
  | .empty _ => ⟨.identity, .identity⟩
  | .leaf p =>
    ⟨boundedCuts p.runs p.coversSource p.coversTarget,
     boundedCuts (p.runs.map Run.flip) ((flipped_src p.runs).trans p.coversTarget)
       ((flipped_dst p.runs).trans p.coversSource)⟩
  | .node l r => ⟨l.ordered.1.comp r.ordered.1, r.ordered.2.comp l.ordered.2⟩

variable {p : Relation (Fin n) (Fin m)} {q : Relation (Fin m) (Fin k)}

def Earliest (p : Relation (Fin n) (Fin m)) (a : Fin n) (b : Fin m) :=
  p a b ∧ ∀ x, p a x → b ≤ x

def Latest (p : Relation (Fin n) (Fin m)) (a : Fin n) (b : Fin m) :=
  p a b ∧ ∀ x, p a x → x ≤ b

theorem earliest_comp (hq : OrderedCuts q) {a b c}
    (h : Earliest p a b) (l : Earliest q b c) : Earliest (via p q) a c :=
  ⟨⟨b,h.1,l.1⟩, fun _ ⟨d,k,j⟩ =>
    let ⟨e,r,s⟩ := hq.lower j (h.2 d k)
    Fin.le_trans (l.2 e r) s⟩

theorem latest_comp (hq : OrderedCuts q) {a b c}
    (h : Latest p a b) (l : Latest q b c) : Latest (via p q) a c :=
  ⟨⟨b,h.1,l.1⟩, fun _ ⟨d,k,j⟩ =>
    let ⟨e,r,s⟩ := hq.upper j (h.2 d k)
    Fin.le_trans s (l.2 e r)⟩

theorem unique_of_extremes {a b} (h : Earliest p a b) (l : Latest p a b) :
    ∀ j, p a j ↔ j = b :=
  fun j => ⟨fun k => Fin.le_antisymm (l.2 j k) (h.2 j k), fun eq => eq.symm ▸ h.1⟩
private theorem minimumCost {α : Type} (f : α → Nat) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y :=
  let ⟨x,hx⟩ := h
  Nat.strongRecOn (motive := fun k => ∀ t, P t → f t = k →
    ∃ z, P z ∧ ∀ y, P y → f z ≤ f y) (f x)
    (fun k ih t ht e =>
      Classical.byCases (p := ∃ y, P y ∧ f y < k)
        (fun ⟨y,hy,lt⟩ => ih (f y) lt y hy rfl)
        (fun no => ⟨t,ht,fun y hy => Nat.le_of_not_gt
          (fun lt => no ⟨y,hy,Nat.lt_of_lt_of_eq lt e⟩)⟩))
    x hx rfl

theorem OrderedCuts.extremes (h : OrderedCuts p) (a : Fin n) :
    (∃ b, Earliest p a b) ∧ (∃ c, Latest p a c) :=
  ⟨minimumCost Fin.val (p a) (h.total a),
   let ⟨b,hb,hmin⟩ := minimumCost (fun x : Fin m => m - x.val) (p a) (h.total a)
   ⟨b,hb, fun y hy =>
      let hle := hmin y hy
      show y.val ≤ b.val from by omega⟩⟩
end Marque
