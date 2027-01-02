import Marque.Paths

namespace Marque

/-- A diagonal relates corresponding offsets. A rectangle relates every pair. -/
structure Block where
  source : Nat × Nat
  target : Nat × Nat
  diagonal : Bool
  deriving DecidableEq

namespace Block

/-- A cut needs zero space after its index, a unit needs one. -/
def Valid (a : Block) (gap : Nat) : Prop :=
  a.source.1 + gap ≤ a.source.2 ∧ a.target.1 + gap ≤ a.target.2 ∧
  (a.diagonal = true → a.source.2 - a.source.1 = a.target.2 - a.target.1)

def denote (a : Block) (gap : Nat) : Relation Nat Nat :=
  fun i j => a.source.1 ≤ i ∧ i + gap ≤ a.source.2 ∧
    a.target.1 ≤ j ∧ j + gap ≤ a.target.2 ∧
    (a.diagonal = true → i - a.source.1 = j - a.target.1)

def common (a b : Block) : Nat × Nat :=
  (max a.target.1 b.source.1, min a.target.2 b.source.2)

def project (diagonal : Bool) (inner outer shared : Nat × Nat) : Nat × Nat :=
  if diagonal then
    (outer.1 + (shared.1 - inner.1), outer.1 + (shared.2 - inner.1))
  else outer

def join (a b : Block) : Block :=
  ⟨project a.diagonal a.target a.source (a.common b),
   project b.diagonal b.source b.target (a.common b),
   a.diagonal && b.diagonal⟩

variable {a b : Block} {gap : Nat}

theorem disjoint (h : ¬ (a.common b).1 + gap ≤ (a.common b).2) :
    via (a.denote gap) (b.denote gap) = fun _ _ => False := by
  funext i k
  apply propext
  constructor
  · rintro ⟨j, ha, hb⟩
    simp only [denote, common] at ha hb h
    omega
  · exact False.elim

set_option maxHeartbeats 1000000 in
theorem join_valid (ha : a.Valid gap) (hb : b.Valid gap)
    (h : (a.common b).1 + gap ≤ (a.common b).2) :
    (a.join b).Valid gap := by
  cases da : a.diagonal <;> cases db : b.diagonal <;>
    simp [Valid, join, project, common, da, db] at ha hb h ⊢ <;> omega

set_option maxHeartbeats 2000000 in
theorem join_denote (ha : a.Valid gap) (hb : b.Valid gap)
    (h : (a.common b).1 + gap ≤ (a.common b).2) :
    (a.join b).denote gap = via (a.denote gap) (b.denote gap) := by
  funext i k
  apply propext
  constructor
  · intro out
    -- Either diagonal fixes the witness. Two rectangles can use the first shared index.
    let j := if a.diagonal then a.target.1 + (i - a.source.1)
      else if b.diagonal then b.source.1 + (k - b.target.1)
      else (a.common b).1
    refine ⟨j, ?_⟩
    cases da : a.diagonal <;> cases db : b.diagonal <;>
      simp [j, Valid, denote, join, project, common, da, db] at ha hb h out ⊢ <;> omega
  · rintro ⟨j, left, right⟩
    cases da : a.diagonal <;> cases db : b.diagonal <;>
      simp [Valid, denote, join, project, common, da, db] at ha hb h left right ⊢ <;> omega

/-- Sorting and deleting adjacent duplicates preserve any existential observation. -/
theorem eraseReps_observation {α : Type} [BEq α] [LawfulBEq α] {xs sorted : List α}
    (perm : xs.Perm sorted) (observe : α → Prop) :
    (∃ a ∈ sorted.eraseReps, observe a) ↔ ∃ a ∈ xs, observe a := by
  have mem (x : α) : x ∈ sorted.eraseReps ↔ x ∈ sorted := by
    have loop (a : α) (rest acc : List α) :
        x ∈ List.eraseRepsBy.loop (· == ·) a rest acc ↔ x ∈ a :: rest ∨ x ∈ acc := by
      induction rest generalizing a acc with
      | nil => simp [List.eraseRepsBy.loop, or_comm]
      | cons b bs ih =>
        rw [List.eraseRepsBy.loop]
        split <;> rw [ih] <;> simp only [List.mem_cons] <;> grind
    cases sorted with
    | nil => rfl
    | cons a bs => simpa [List.eraseReps, List.eraseRepsBy] using loop a bs []
  simp only [mem, perm.mem_iff]

theorem eraseReps_cuts {xs sorted : List Block} (perm : xs.Perm sorted) (i j : Nat) :
    (∃ a ∈ sorted.eraseReps, a.denote 0 i j) ↔ ∃ a ∈ xs, a.denote 0 i j :=
  eraseReps_observation perm (fun a => a.denote 0 i j)

theorem eraseReps_links {xs sorted : List (Block × Label)} (perm : xs.Perm sorted)
    (i j : Nat) (e : Label) :
    (∃ a ∈ sorted.eraseReps, a.1.denote 1 i j ∧ a.2 = e) ↔
      ∃ a ∈ xs, a.1.denote 1 i j ∧ a.2 = e :=
  eraseReps_observation perm (fun a => a.1.denote 1 i j ∧ a.2 = e)

end Block
end Marque
