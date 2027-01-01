import Marque.Summary

/-!
# Primitive records
A positive width is stored as its predecessor. For instance, `insert 0`
produces one unit. The representation rules out zero-width no-ops.
-/
namespace Marque

inductive Run
  | keep (k : Nat)
  | aligned (k : Nat) (d : Derivation)
  | replace (m n : Nat) (d : Derivation)
  | insert (n : Nat)
  | delete (m : Nat)
  deriving DecidableEq, Repr

namespace Run

def old : Run → Nat
  | .keep k | .aligned k _ | .replace k _ _ | .delete k => k+1
  | .insert _ => 0

def flip : Run → Run
  | .insert k => .delete k
  | .delete k => .insert k
  | .replace m n d => .replace n m d
  | r => r

def new (r : Run) := r.flip.old

def diagonal : Run → Bool
  | .keep _ | .aligned .. => true
  | _ => false

def evidence : Run → Label
  | .keep _ => .one
  | .aligned _ d => ⟨.aligned, d⟩
  | .replace _ _ d => ⟨.opaque, d⟩
  | .insert _ | .delete _ => .one

/-- A strict interior of an opaque replacement can land at any cut.
An insertion has no source interior and therefore contributes only its ends. -/
def cuts (r : Run) (i j : Nat) : Prop :=
  i ≤ r.old ∧ j ≤ r.new ∧
    ((i = 0 ∧ j = 0) ∨ (i = r.old ∧ j = r.new) ∨
      (r.diagonal = true ∧ i = j) ∨ (r.diagonal = false ∧ 0 < i ∧ i < r.old))

def links (r : Run) (i j : Nat) (e : Label) : Prop :=
  i < r.old ∧ j < r.new ∧ (r.diagonal = true → i = j) ∧ r.evidence = e

theorem flip_flip : ∀ r : Run, r.flip.flip = r
  | .keep _ | .aligned .. | .replace .. | .insert _ | .delete _ => rfl

theorem equal_width : ∀ r : Run, r.diagonal = true → r.old = r.new
  | .keep _ | .aligned .. => fun _ => rfl
  | .insert _ | .delete _ | .replace .. => fun h => Bool.noConfusion h

theorem no_links_insert (k i j e) : ¬ (insert k).links i j e :=
  fun h => Nat.not_lt_zero _ h.1

theorem no_links_delete (k i j e) : ¬ (delete k).links i j e :=
  fun h => Nat.not_lt_zero _ h.2.1

theorem opaque_unknown (m n : Nat) :
    (replace m n .known).evidence.unitClaim = .unknown := rfl

theorem aligned_absent (k : Nat) :
    (aligned k .absent).evidence.unitClaim = .absent := rfl

theorem keep_copies (k : Nat) : (keep k).evidence = Label.one := rfl

end Run

/-- A producer groups primitives under one event. The optional declaration is
scoped to the whole group. Its children carry their own independent claims. -/
structure Event where
  key : Nat
  claim : Option Derivation
  head : Run
  tail : List Run
  deriving Repr, DecidableEq

def Event.runs (e : Event) := e.head :: e.tail

def sourceLen (rs : List Run) := (rs.map Run.old).sum
def targetLen (rs : List Run) := (rs.map Run.new).sum

def cuts : List Run → Nat → Nat → Prop
  | [], i, j => i = 0 ∧ j = 0
  | r :: rs, i, j => r.cuts i j ∨
      (r.old ≤ i ∧ r.new ≤ j ∧ cuts rs (i-r.old) (j-r.new))

def links : List Run → Nat → Nat → Label → Prop
  | [], _, _, _ => False
  | r :: rs, i, j, e => r.links i j e ∨
      (r.old ≤ i ∧ r.new ≤ j ∧ links rs (i-r.old) (j-r.new) e)

/-- Marks cells with no predecessor. On reversed runs it marks deletions. -/
def fresh : List Run → Nat → Prop
  | [], _ => False
  | r :: rs, j => (r.old = 0 ∧ j < r.new) ∨ (r.new ≤ j ∧ fresh rs (j-r.new))

variable {u : Type} {A B : Version u}

structure Step (a b : Version u) where
  key : Nat
  events : List Event
  coversSource : sourceLen (events.flatMap Event.runs) = a.size
  coversTarget : targetLen (events.flatMap Event.runs) = b.size

def Step.runs (p : Step A B) := p.events.flatMap Event.runs

def Step.read (p : Step A B) : Summary A B where
  fwd i j := cuts p.runs i.val j.val
  rev j i := cuts (p.runs.map Run.flip) j.val i.val
  links i j e := Marque.links p.runs i.val j.val e
  born _ j e := fresh p.runs j.val ∧ e = .one
  lost i _ e := fresh (p.runs.map Run.flip) i.val ∧ e = .one

/-- One logical insertion. Only the sum of chunk widths is observable. -/
def insertWidth : Nat → List Run
  | 0 => []
  | k+1 => [.insert k]

def finishInsert (chunks : List Nat) := insertWidth chunks.sum

theorem seal_invariant {xs ys : List Nat} (h : xs.sum = ys.sum) :
    finishInsert xs = finishInsert ys := congrArg insertWidth h

theorem atomic_insert (n j : Nat) :
    cuts [.insert n] 0 j ↔ j = 0 ∨ j = n+1 := by
  simp [cuts, Run.cuts, Run.old, Run.new, Run.flip, Run.diagonal]
  omega

theorem split_insert (n m j : Nat) :
    cuts [.insert n, .insert m] 0 j ↔ j = 0 ∨ j = n+1 ∨ j = n+1+(m+1) := by
  grind [cuts, Run.cuts, Run.old, Run.new, Run.flip, Run.diagonal]

theorem deletion_reverse (m i : Nat) :
    cuts ([Run.delete m].map Run.flip) 0 i ↔ i = 0 ∨ i = m+1 :=
  atomic_insert m i

theorem aligned_iff (k i j : Nat) (d : Derivation) :
    (Run.aligned k d).cuts i j ↔ i ≤ k+1 ∧ j = i := by
  grind [Run.cuts, Run.old, Run.new, Run.flip, Run.diagonal]

theorem opaque_inside (m n i j : Nat) (d : Derivation) (h : 0 < i) (h' : i < m+1) :
    (Run.replace m n d).cuts i j ↔ j ≤ n+1 := by
  grind [Run.cuts, Run.old, Run.new, Run.flip, Run.diagonal]

theorem no_new_anchor {xs ys : List Nat} (h : xs.sum = ys.sum) :
    cuts (finishInsert xs) = cuts (finishInsert ys) :=
  congrArg cuts (seal_invariant h)

theorem distinct_insertions (n m : Nat) :
    cuts [.insert n, .insert m] 0 (n+1) ∧
    ¬ cuts [.insert (n+1+m)] 0 (n+1) := by
  simp [split_insert, atomic_insert]
  omega

end Marque
