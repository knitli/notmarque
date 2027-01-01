import Marque.Exact

/-!
# Finite enumeration of edit stages
A script is a list of primitive runs with fixed endpoint lengths. Synthesized
events have one primitive each, increasing local keys and no group claim.
Enumerating the scripts does not enumerate user identities or metadata.
-/
namespace Marque.Synthesis

variable {u : Type} {A B : Version u}

private def claims : List Derivation := [.unknown, .known, .absent]

private theorem all_claims : ∀ d : Derivation, d ∈ claims
  | .known | .unknown | .absent => by decide

/-- Fixed order for ties. Parameters on runs are stored as predecessors. -/
def atoms (m n : Nat) : List Run :=
  let diagonal := List.range (min m n)
  let a := List.range m
  let b := List.range n
  diagonal.map Run.keep ++
    diagonal.flatMap (fun k => claims.map (Run.aligned k)) ++
    a.flatMap (fun i => b.flatMap fun j => claims.map (Run.replace i j)) ++
    a.map Run.delete ++ b.map Run.insert

theorem atoms_complete {m n : Nat} (r : Run) (hm : r.old ≤ m) (hn : r.new ≤ n) :
    r ∈ atoms m n := by
  simp only [atoms,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  exact match r with
  | .keep k => .inl (.inl (.inl (.inl ⟨k,Nat.lt_min.mpr ⟨hm,hn⟩,rfl⟩)))
  | .aligned k d => .inl (.inl (.inl (.inr ⟨k,Nat.lt_min.mpr ⟨hm,hn⟩,d,all_claims d,rfl⟩)))
  | .replace i j d => .inl (.inl (.inr ⟨i,hm,j,hn,d,all_claims d,rfl⟩))
  | .delete k => .inl (.inr ⟨k,hm,rfl⟩)
  | .insert k => .inr ⟨k,hn,rfl⟩

private theorem lengths : ∀ rs : List Run, rs.length ≤ sourceLen rs + targetLen rs
  | [] => Nat.zero_le _
  | r :: rs =>
    have hi := lengths rs
    have pos : 1 ≤ r.old + r.new := by grind [cases Run,Run.old,Run.new,Run.flip]
    show rs.length + 1 ≤ r.old + sourceLen rs + (r.new + targetLen rs) from by omega

/-- Enumerate scripts with exactly k primitives and endpoint sizes m and n. -/
def scripts (m n : Nat) : Nat → List (List Run)
  | 0 => if m = 0 ∧ n = 0 then [[]] else []
  | k+1 => if k+1 ≤ m+n then
      (atoms m n).flatMap fun r => (scripts (m-r.old) (n-r.new) k).map (r :: ·)
    else []

theorem scripts_complete : ∀ rs : List Run, rs ∈ scripts (sourceLen rs) (targetLen rs) rs.length
  | [] => by decide
  | r :: rs =>
    let m := sourceLen (r :: rs)
    let n := targetLen (r :: rs)
    have ha : r ∈ atoms m n :=
      atoms_complete r (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hm : m - r.old = sourceLen rs := Nat.add_sub_cancel_left _ _
    have hn : n - r.new = targetLen rs := Nat.add_sub_cancel_left _ _
    have rest : rs ∈ scripts (m-r.old) (n-r.new) rs.length :=
      hm.symm ▸ hn.symm ▸ scripts_complete rs
    show r :: rs ∈ scripts m n (rs.length+1) from by
      rw [scripts, ite_eq_left (show rs.length+1 ≤ m+n from lengths (r :: rs))]
      exact List.mem_flatMap.mpr ⟨r,ha,List.mem_map.mpr ⟨rs,rest,rfl⟩⟩

theorem scripts_length : ∀ {k m n : Nat} {rs : List Run},
    rs ∈ scripts m n k → rs.length = k
  | 0, m, n, rs, h => by grind [scripts]
  | k+1, m, n, rs, h =>
    if bound : k+1 ≤ m+n then
      have sub : rs ∈ (atoms m n).flatMap
          (fun r => (scripts (m-r.old) (n-r.new) k).map (r :: ·)) := by
        simpa only [scripts, ite_eq_left bound] using h
      let ⟨_,_,hi⟩ := List.mem_flatMap.mp sub
      let ⟨_,hr,eq⟩ := List.mem_map.mp hi
      eq ▸ congrArg Nat.succ (scripts_length hr)
    else by simp [scripts,bound] at h

def events : List Run → Nat → List Event
  | [], _ => []
  | r::rs, k => ⟨k,none,r,[]⟩ :: events rs (k+1)

theorem events_runs : ∀ (rs : List Run) (k : Nat),
    (events rs k).flatMap Event.runs = rs
  | [], _ => rfl
  | r::rs, k => congrArg (r :: ·) (events_runs rs (k+1))

def makeStep (A B : Version u) (rs : List Run)
    (h : sourceLen rs = A.size ∧ targetLen rs = B.size) : Step A B :=
  ⟨A.key,events rs 0,(congrArg sourceLen (events_runs _ _)).trans h.1,
    (congrArg targetLen (events_runs _ _)).trans h.2⟩

def build? (A B : Version u) (rs : List Run) : Option (Step A B) :=
  if h : sourceLen rs = A.size ∧ targetLen rs = B.size then some (makeStep A B rs h)
  else none

def stages (A B : Version u) (k : Nat) : List (Step A B) :=
  (scripts A.size B.size k).filterMap (build? A B)

theorem stages_complete (A B : Version u) (rs : List Run)
    (h : sourceLen rs = A.size ∧ targetLen rs = B.size) :
    ∃ p ∈ stages A B rs.length, p.runs = rs :=
  ⟨makeStep A B rs h, List.mem_filterMap.mpr
     ⟨rs, h.1 ▸ h.2 ▸ scripts_complete rs, by simp [build?,h]⟩, events_runs rs 0⟩

theorem stages_length {p : Step A B} {k} (h : p ∈ stages A B k) :
    p.runs.length = k :=
  let ⟨rs,hs,eq⟩ := List.mem_filterMap.mp h
  if bound : sourceLen rs = A.size ∧ targetLen rs = B.size then
    have he : makeStep A B rs bound = p := by simpa [build?,bound] using eq
    he ▸ (congrArg List.length (events_runs rs 0)).trans (scripts_length hs)
  else by simp [build?,bound] at eq

end Marque.Synthesis
