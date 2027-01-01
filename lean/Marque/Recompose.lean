import Marque.Bounded

/-!
# Composing representatives
A fresh normalization after concatenation is essential. Even the stage
count of a global section cannot in general be additive.
-/
namespace Marque
variable {u : Type} {A B C D : Version u}

def together (x : Tree A B) (y : Tree B C) := normalize (Tree.node x y)

theorem together_eval (x : Tree A B) (y : Tree B C) :
    (together x y).evaluate = x.evaluate.comp y.evaluate :=
  normalize_semantics (.node x y)

theorem together_assoc (x : Tree A B) (y : Tree B C) (z : Tree C D) :
    together (together x y) z = together x (together y z) :=
  (normalize_iff _ _).mpr (by simp only [Tree.evaluate,together_eval,Summary.assoc])

theorem together_left (x : Tree A B) : together (.empty A) x = normalize x :=
  (normalize_iff _ _).mpr (Summary.id_left _)

theorem together_right (x : Tree A B) : together x (.empty B) = normalize x :=
  (normalize_iff _ _).mpr (Summary.id_right _)

/-- Literal table equality implies equal answers at the synthetic tree level. -/
theorem canonical_join (x : Realized A B) (y : Realized B C) :
    materialize (together (canonical x) (canonical y)) = x.val.join y.val :=
  (normalize_table (.node (canonical x) (canonical y))).trans
    ((congrArg (fun t => Table.join t (materialize (canonical y))) (round_trip x)).trans
      (congrArg (Table.join x.val) (round_trip y)))

def Realized.compose (x : Realized A B) (y : Realized B C) : Realized A C :=
  ⟨x.val.join y.val,_,canonical_join x y⟩

theorem compose_section (x : Realized A B) (y : Realized B C) :
    canonical (x.compose y) = together (canonical x) (canonical y) :=
  congrArg canonical (show x.compose y = project (.node (canonical x) (canonical y)) from
    Subtype.ext (by simp only [Realized.compose,project,materialize,round_trip]))

theorem compose_project (x : Tree A B) (y : Tree B C) :
    (project x).compose (project y) = project (.node x y) := rfl

/-- Associativity holds as literal equality of realizable concrete tables. -/
theorem compose_assoc (x : Realized A B) (y : Realized B C) (z : Realized C D) :
    (x.compose y).compose z = x.compose (y.compose z) :=
  let reflect {P Q : Realized A D} (h : canonical P = canonical Q) : P = Q :=
    (right_inverse P).symm.trans ((congrArg project h).trans (right_inverse Q))
  reflect (by simp only [compose_section,together_assoc])

def stagesCount {A B : Version u} : Chain A B → Nat
  | .nil _ => 0
  | .cons _ xs => (stagesCount xs)+1

theorem stages_append {A B : Version u} : ∀ (xs : Chain A B) (ys : Chain B C),
    stagesCount (xs.append ys) = stagesCount xs + stagesCount ys
  | .nil _, _ => (Nat.zero_add _).symm
  | .cons _ xs, ys => (congrArg Nat.succ (stages_append xs ys)).trans (Nat.succ_add _ _).symm

private theorem no_empty (xs : Chain A B) : A ≠ B → 0 < stagesCount xs :=
  match xs with
  | .nil _ => fun n => False.elim (n rfl)
  | .cons _ _ => fun _ => Nat.zero_lt_succ _

private abbrev vacant (u : Type) : Version u := ⟨0,0⟩
private abbrev unitSize (u : Type) : Version u := ⟨1,1⟩

private def idle (u : Type) := project (.empty (vacant u))
private def enter (u : Type) : Realized (vacant u) (unitSize u) :=
  project (.leaf ⟨0,[⟨0,none,.insert 0,[]⟩],rfl,rfl⟩)
private def leave (u : Type) : Realized (unitSize u) (vacant u) :=
  project (.leaf ⟨1,[⟨0,none,.delete 0,[]⟩],rfl,rfl⟩)

private theorem cancellation (u : Type) : (enter u).compose (leave u) = idle u := rfl
private theorem idle_again (u : Type) : (idle u).compose (idle u) = idle u := rfl

/-- This fails for every global choice of typed representatives, even if one
demands only additive stage counts. Intermediate versions may revisit an
external version key, as permitted by the history model. -/
theorem no_additive_section (u : Type) :
    ¬∃ f : ∀ {a b : Version u}, Realized a b → Tree a b,
      ∀ {a b c : Version u} (x : Realized a b) (y : Realized b c),
        stagesCount (f (x.compose y)).sequence =
          stagesCount (f x).sequence + stagesCount (f y).sequence :=
  fun ⟨f,h⟩ =>
    have pos := no_empty (f (enter u)).sequence
      (fun eq => Nat.zero_ne_one (congrArg Version.size eq))
    have zero := (congrArg (fun t => stagesCount (f t).sequence) (idle_again u)).symm.trans
        (h (idle u) (idle u))
    have sum := (congrArg (fun t => stagesCount (f t).sequence) (cancellation u)).symm.trans
        (h (enter u) (leave u))
    show False from by omega

theorem no_strict_section (u : Type) :
    ¬∃ f : ∀ {a b : Version u}, Realized a b → Tree a b,
      ∀ {a b c : Version u} (x : Realized a b) (y : Realized b c),
        (f (x.compose y)).sequence = (f x).sequence.append (f y).sequence :=
  fun ⟨f,h⟩ => no_additive_section u ⟨@f,fun x y =>
    (congrArg stagesCount (h x y)).trans (stages_append _ _)⟩

end Marque
