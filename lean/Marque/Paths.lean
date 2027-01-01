import Marque.Evidence

/-!
# Sets of witnesses
The indices are arbitrary types. Instantiations use bounded units, bounded
cuts and a one-point type for anonymous beginnings and endings.
-/
namespace Marque

variable {A B C D : Type}

abbrev Relation (A B : Type) := A → B → Prop

def via (p : Relation A B) (q : Relation B C) : Relation A C :=
  fun x z => ∃ y, p x y ∧ q y z

theorem via_assoc (p : Relation A B) (q : Relation B C) (r : Relation C D) :
    via (via p q) r = via p (via q r) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨z, ⟨y, h, k⟩, l⟩ => ⟨y, h, z, k, l⟩,
     fun ⟨y, h, z, k, l⟩ => ⟨z, ⟨y, h, k⟩, l⟩⟩

@[simp] theorem via_left (p : Relation A B) : via Eq p = p :=
  funext fun x => funext fun _ => propext
    ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨x, rfl, h⟩⟩

@[simp] theorem via_right (p : Relation A B) : via p Eq = p :=
  funext fun _ => funext fun y => propext
    ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨y, h, rfl⟩⟩

abbrev Paths (A B : Type) := A → B → Label → Prop

namespace Paths

def empty : Paths A B := fun _ _ _ => False
def same : Paths A A := fun a b e => a = b ∧ e = .one
def union (p q : Paths A B) : Paths A B := fun x y e => p x y e ∨ q x y e

def join (p : Paths A B) (q : Paths B C) : Paths A C :=
  fun x z e => ∃ y a b, p x y a ∧ q y z b ∧ a.follow b = e

theorem ext {p q : Paths A B} (h : ∀ x y e, p x y e ↔ q x y e) : p = q :=
  funext fun x => funext fun y => funext fun e => propext (h x y e)

/-- The two sides share the same intermediate units AND the same three labels. -/
theorem assoc (p : Paths A B) (q : Paths B C) (r : Paths C D) :
    join (join p q) r = join p (join q r) :=
  ext fun _ _ _ =>
    ⟨fun ⟨z, _, c, ⟨y, a, b, ha, hb, rfl⟩, hc, h⟩ =>
        ⟨y, a, b.follow c, ha, ⟨z, b, c, hb, hc, rfl⟩, (Label.assoc a b c).symm.trans h⟩,
     fun ⟨y, a, _, ha, ⟨z, b, c, hb, hc, rfl⟩, h⟩ =>
        ⟨z, a.follow b, c, ⟨y, a, b, ha, hb, rfl⟩, hc, (Label.assoc a b c).trans h⟩⟩

@[simp] theorem left (p : Paths A B) : join same p = p :=
  ext fun x _ e => ⟨fun ⟨_, _, _, ⟨rfl, rfl⟩, h, rfl⟩ => h,
    fun h => ⟨x, .one, e, ⟨rfl, rfl⟩, h, rfl⟩⟩

@[simp] theorem right (p : Paths A B) : join p same = p :=
  ext fun _ y e => ⟨fun ⟨_, a, _, h, ⟨rfl, rfl⟩, he⟩ =>
    (a.rightId.symm.trans he) ▸ h, fun h => ⟨y, e, .one, h, ⟨rfl, rfl⟩, e.rightId⟩⟩

theorem union_assoc (p q r : Paths A B) :
    union (union p q) r = union p (union q r) :=
  ext fun _ _ _ => or_assoc

@[simp] theorem empty_union (p : Paths A B) : union empty p = p :=
  ext fun _ _ _ => ⟨fun h => h.elim False.elim id, Or.inr⟩

@[simp] theorem union_empty (p : Paths A B) : union p empty = p :=
  ext fun _ _ _ => ⟨fun h => h.elim id False.elim, Or.inl⟩

@[simp] theorem empty_join (p : Paths B C) : join (empty : Paths A B) p = empty :=
  ext fun _ _ _ => ⟨fun ⟨_, _, _, h, _⟩ => h, False.elim⟩

@[simp] theorem join_empty (p : Paths A B) : join p (empty : Paths B C) = empty :=
  ext fun _ _ _ => ⟨fun ⟨_, _, _, _, h, _⟩ => h, False.elim⟩

theorem union_join (p q : Paths A B) (r : Paths B C) :
    join (union p q) r = union (join p r) (join q r) :=
  ext fun _ _ _ =>
    ⟨fun ⟨y,a,b,h,k,l⟩ => h.elim (fun hp => Or.inl ⟨y,a,b,hp,k,l⟩)
                                     (fun hq => Or.inr ⟨y,a,b,hq,k,l⟩),
     fun h => h.elim (fun ⟨y,a,b,hp,k,l⟩ => ⟨y,a,b,Or.inl hp,k,l⟩)
                     (fun ⟨y,a,b,hq,k,l⟩ => ⟨y,a,b,Or.inr hq,k,l⟩)⟩

theorem join_union (p : Paths A B) (q r : Paths B C) :
    join p (union q r) = union (join p q) (join p r) :=
  ext fun _ _ _ =>
    ⟨fun ⟨y,a,b,h,k,l⟩ => k.elim (fun hq => Or.inl ⟨y,a,b,h,hq,l⟩)
                                     (fun hr => Or.inr ⟨y,a,b,h,hr,l⟩),
     fun h => h.elim (fun ⟨y,a,b,h,hq,l⟩ => ⟨y,a,b,h,Or.inl hq,l⟩)
                     (fun ⟨y,a,b,h,hr,l⟩ => ⟨y,a,b,h,Or.inr hr,l⟩)⟩

/-- Ask for a path satisfying a joint condition, without mixing routes. -/
def select (p : Paths A B) (f : Label → Prop) : Relation A B :=
  fun x y => ∃ e, p x y e ∧ f e

def support (p : Paths A B) := select p (fun _ => True)
def precise (p : Paths A B) := select p (fun e => e.alignment ≠ .opaque)
def copies (p : Paths A B) := select p (fun e => e.alignment = .copied)
def certified (p : Paths A B) := select p (fun e => e.unitClaim = .known)

theorem copies_precise {p : Paths A B} {x y} :
    copies p x y → precise p x y :=
  fun ⟨e,h,k⟩ => ⟨e,h,fun t => Alignment.noConfusion (k.symm.trans t)⟩

theorem precise_support {p : Paths A B} {x y} :
    precise p x y → support p x y :=
  fun ⟨e,h,_⟩ => ⟨e,h,trivial⟩

theorem select_join (p : Paths A B) (q : Paths B C) (f : Label → Prop)
    (law : ∀ a b, f (a.follow b) ↔ f a ∧ f b) :
    select (join p q) f = via (select p f) (select q f) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, ⟨y,a,b,h,k,rfl⟩, he⟩ =>
        ⟨y, ⟨a,h,((law a b).mp he).1⟩, ⟨b,k,((law a b).mp he).2⟩⟩,
     fun ⟨y, ⟨a,h,fa⟩, ⟨b,k,fb⟩⟩ =>
        ⟨a.follow b, ⟨y,a,b,h,k,rfl⟩, (law a b).mpr ⟨fa,fb⟩⟩⟩

theorem certified_join (p : Paths A B) (q : Paths B C) :
    certified (join p q) = via (certified p) (certified q) :=
  select_join p q _ Label.known_iff

theorem copies_join (p : Paths A B) (q : Paths B C) :
    copies (join p q) = via (copies p) (copies q) :=
  select_join p q (fun e => e.alignment = .copied)
    (fun a b => Alignment.copied_iff a.alignment b.alignment)

theorem precise_join (p : Paths A B) (q : Paths B C) :
    precise (join p q) = via (precise p) (precise q) :=
  select_join p q (fun e => e.alignment ≠ .opaque)
    (fun a b => (not_congr (Alignment.opaque_iff a.alignment b.alignment)).trans not_or)

theorem support_join (p : Paths A B) (q : Paths B C) :
    support (join p q) = via (support p) (support q) :=
  select_join p q (fun _ => True) (fun _ _ => ⟨fun _ => ⟨trivial,trivial⟩, And.left⟩)

/-- Once all routes from a unit end, no later step can bring that unit back. -/
theorem terminated {p : Paths A B} (q : Paths B C) {x}
    (dead : ∀ y e, ¬ p x y e) (z e) : ¬ join p q x z e :=
  fun ⟨y,a,_,h,_⟩ => dead y a h

end Paths
end Marque
