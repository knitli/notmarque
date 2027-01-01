import Marque.First
import Marque.Budget
import Marque.Quick

/-!
# A canonical right inverse on the image of materialize

The section computes a minimum-weight synthetic tree from the concrete table.
The domain proof is erased. No generating tree or externally supplied search
limit is read. The chosen section depends on the cost and the tie order.
-/
namespace Marque
open Synthesis
variable {u : Type} {A B C : Version u}

def Realizable (t : Table A B) := ∃ x : Tree A B, materialize x = t
abbrev Realized (A B : Version u) := { t : Table A B // Realizable t }

def project (x : Tree A B) : Realized A B := ⟨materialize x, x, rfl⟩

/-- Search an exact cost. A miss rules out this cost only. -/
def atCost (t : Table A B) (n : Nat) : Option (Tree A B) :=
  (bucket A B n).find? (accepts t)

theorem atCost_sound {t : Table A B} {x : Tree A B} {n}
    (found : atCost t n = some x) : materialize x = t ∧ weight x = n :=
  ⟨(accepts_iff t x).mp (List.find?_some found), bucket_weight n x (List.mem_of_find?_eq_some found)⟩

theorem atCost_hit {t : Table A B} {x : Tree A B} (h : materialize x = t) :
    atCost t (weight x) ≠ none :=
  let ⟨v,hv,eq⟩ := bucket_complete x
  fun miss => (List.find?_eq_none.mp miss) v hv ((accepts_iff t v).mpr (eq.trans h))

theorem atCost_iff (t : Table A B) (n : Nat) :
    atCost t n ≠ none ↔ ∃ x, materialize x = t ∧ weight x = n :=
  ⟨fun ok => match h : atCost t n with
    | none => False.elim (ok h)
    | some x => ⟨x,atCost_sound h⟩,
   fun ⟨_,eq,h⟩ => h ▸ atCost_hit eq⟩

private theorem halts (t : Realized A B) : ∃ i, atCost t.val i ≠ none :=
  let ⟨x,h⟩ := t.property
  ⟨weight x,atCost_hit h⟩

def solution (t : Realized A B) := first (atCost t.val) (halts t)

def canonical (t : Realized A B) : Tree A B := (solution t).value

theorem round_trip (t : Realized A B) : materialize (canonical t) = t.val :=
  (atCost_sound (solution t).found).1

theorem right_inverse : Function.RightInverse
    (canonical (A := A) (B := B)) project :=
  fun t => Subtype.ext (round_trip t)

theorem minimum (t : Realized A B) (x : Tree A B) (h : materialize x = t.val) :
    weight (canonical t) ≤ weight x :=
  Nat.le_trans (Nat.le_of_eq (atCost_sound (solution t).found).2)
    ((solution t).minimal _ (atCost_hit h))

/-- At equal weight, the first exact match in the specified order wins. -/
theorem first_at_minimum (t : Realized A B) :
    ∃ pre post, bucket A B (weight (canonical t)) = pre ++ canonical t :: post ∧
      ∀ y ∈ pre, materialize y ≠ t.val :=
  let hit := (solution t).found
  let ⟨_,pre,post,h,miss⟩ := List.find?_eq_some_iff_append.mp hit
  ⟨pre,post,(congrArg (bucket A B) (atCost_sound hit).2).trans h,
    fun y hy he =>
      let rejects := miss y hy
      let accepts := (accepts_iff t.val y).mpr he
      Bool.noConfusion (show false = true from by simpa only [accepts,Bool.not_true] using rejects)⟩

/-- One row per synthesized stage, with its ordered primitive records. -/
def Chain.script {A B : Version u} : Chain A B → List (List Run)
  | .nil _ => []
  | .cons p xs => p.runs :: xs.script

def normalize (x : Tree A B) := canonical (project x)

theorem normalize_table (x : Tree A B) : materialize (normalize x) = materialize x :=
  round_trip (project x)

theorem normalize_semantics (x : Tree A B) : (normalize x).evaluate = x.evaluate :=
  (materialize_eq_iff _ _).mp (normalize_table x)

theorem normalize_iff (x y : Tree A B) :
    normalize x = normalize y ↔ x.evaluate = y.evaluate :=
  ⟨fun h => (normalize_semantics x).symm.trans
      ((congrArg Tree.evaluate h).trans (normalize_semantics y)),
   fun h => congrArg canonical (Subtype.ext ((materialize_eq_iff _ _).mpr h))⟩

@[simp] theorem normalize_twice (x : Tree A B) :
    normalize (normalize x) = normalize x :=
  (normalize_iff _ _).mpr (normalize_semantics x)

theorem normalize_weight (x : Tree A B) : weight (normalize x) ≤ weight x :=
  minimum (project x) x rfl

/-- Composition is followed by normalization. It can remove stages across the join. -/
theorem normalize_comp (x : Tree A B) (y : Tree B C) :
    normalize (.node (normalize x) (normalize y)) = normalize (.node x y) :=
  (normalize_iff _ _).mpr (by simp only [Tree.evaluate, normalize_semantics])

end Marque
