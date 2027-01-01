import Marque.Stages

/-!
# Budgeted search space
Cost is the number of stages plus the number of primitive runs plus
the total size of internal versions. Tree nodes, payloads, version keys and
event keys have zero cost. This is a preference for a short structural
explanation, independent of the size of the original history.
-/
namespace Marque.Synthesis
variable {u : Type} {A B C : Version u}

/-- Count each intermediate width once. An identity tree has no stages. -/
def cost {A B : Version u} : Chain A B → Nat
  | .nil _ => 0
  | .cons p (.nil _) => p.runs.length + 1
  | .cons (b := c) p (.cons q rest) =>
    (p.runs.length + c.size + cost (.cons q rest)) + 1

def weight (t : Tree A B) := cost t.sequence

private theorem positive (p : Step A B) (xs : Chain B C) : 0 < cost (.cons p xs) :=
  match xs with
  | .nil _ => Nat.zero_lt_succ _
  | .cons _ _ => Nat.zero_lt_succ _

private theorem prefix_cost (p : Step A B) (xs : Chain B C) (h : B ≠ C) :
    cost (.cons p xs) = p.runs.length + B.size + cost xs + 1 :=
  match xs with
  | .nil _ => False.elim (h rfl)
  | .cons _ _ => rfl

/-- Versions are equal exactly when the keys and lengths agree.
No equality test on the phantom unit type is necessary. -/
private def equalVersion (a b : Version u) : Decidable (a = b) :=
  decidable_of_iff (a.key = b.key ∧ a.size = b.size) ⟨fun ⟨hk,hs⟩ =>
    (Version.mk.injEq _ _ _ _).mpr ⟨hk,hs⟩, fun h => h ▸ ⟨rfl,rfl⟩⟩

private def zero (a b : Version u) : List (Tree a b) :=
  letI := equalVersion a b
  if h : a = b then [h ▸ Tree.empty a] else []

def mid (a b : Version u) (width : Nat) : Version u :=
  ⟨max a.key b.key + 1, width⟩

/-- At a positive budget try a single stage first. Otherwise enumerate the
first stage's run count, the intermediate width, that stage and the tail. -/
def bucket (a b : Version u) (budget : Nat) : List (Tree a b) :=
  match budget with
  | 0 => zero a b
  | n+1 => (stages a b n).map Tree.leaf ++
      (List.range n).flatMap fun k =>
        (List.range (n-k)).flatMap fun w =>
          let c := mid a b w
          (stages a c k).flatMap fun p =>
            (bucket c b (n-k-w)).map (Tree.node (.leaf p))
termination_by budget
decreasing_by omega

private theorem zero_sound (t : Tree A B) (h : t ∈ zero A B) : weight t = 0 := by
  by_cases eq : A = B
  · subst B
    have he : t = .empty A := by simpa [zero] using h
    exact he.symm ▸ rfl
  · simp [zero,eq] at h

private theorem middle_fresh (a b : Version u) (w : Nat) : mid a b w ≠ b :=
  fun h => Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_max_right a.key b.key))
    (congrArg Version.key h)

theorem bucket_weight {A B : Version u} (n : Nat) (t : Tree A B) (h : t ∈ bucket A B n) : weight t = n :=
  match n with
  | 0 => zero_sound t (by simpa [bucket] using h)
  | n+1 =>
    (List.mem_append.mp (Eq.mp (congrArg (fun xs => t ∈ xs) (bucket.eq_2 A B n)) h)).elim
      (fun l =>
        let ⟨p,hp,he⟩ := List.mem_map.mp l
        he ▸ congrArg Nat.succ (stages_length hp))
      (fun r =>
        let ⟨k,hk,h₁⟩ := List.mem_flatMap.mp r
        let ⟨w,hw,h₂⟩ := List.mem_flatMap.mp h₁
        let ⟨p,hp,h₃⟩ := List.mem_flatMap.mp h₂
        let ⟨v,hv,he⟩ := List.mem_map.mp h₃
        have recCost : cost v.sequence = n-k-w := bucket_weight (n-k-w) v hv
        have count := stages_length hp
        have lt := List.mem_range.mp hw
        show weight t = n+1 from
          he ▸ (prefix_cost p v.sequence (middle_fresh A B w)).trans
            (show p.runs.length + w + cost v.sequence + 1 = n+1 from by omega))
termination_by n
decreasing_by omega

/-- A stage on its own has zero intermediate width. -/
private theorem leaf_mem (p : Step A B) {k : Nat} (hp : p ∈ stages A B k) :
    Tree.leaf p ∈ bucket A B (k+1) := by
  rw [bucket]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))

private theorem node_mem (w : Nat) {p : Step A (mid A B w)} {k n : Nat}
    (hp : p ∈ stages A (mid A B w) k) (positiveTail : 0 < n)
    {v : Tree (mid A B w) B} (hv : v ∈ bucket (mid A B w) B n) :
    Tree.node (.leaf p) v ∈ bucket A B (k+w+n+1) := by
  rw [bucket]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨w,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨v,(show k+w+n-k-w = n by omega).symm ▸ hv,rfl⟩⟩⟩⟩))

/-- An internal reindexing tool. The search keeps both external versions. -/
private def rekey (a : Version u) (key : Nat) : Version u := ⟨key, a.size⟩

private def castKeys (s : Summary A B) (i j : Nat) : Summary (rekey A i) (rekey B j) :=
  ⟨s.fwd,s.rev,s.links,s.born,s.lost⟩

private theorem same_runs (p : Step A B) {i j : Nat}
    (p' : Step (rekey A i) (rekey B j)) (h : p'.runs = p.runs) :
    p'.read = castKeys p.read i j := by
  simp only [Step.read,h,castKeys]
  rfl

private theorem same_comp (s : Summary A B) (t : Summary B C) (i j k : Nat) :
    (castKeys s i j).comp (castKeys t j k) = castKeys (s.comp t) i k := rfl

/-- Reconstructing a nonempty chain may change its input key. This flexibility
allows the preceding synthetic stage to supply a fresh intermediate version. -/
private theorem synth_cons {A B C : Version u} (p : Step A B) (xs : Chain B C) (i : Nat) :
    ∃ t ∈ bucket (rekey A i) C (cost (.cons p xs)),
      t.evaluate = castKeys (Chain.cons p xs).observe i C.key :=
  match xs with
  | .nil _ =>
    let ⟨p',hp,hr⟩ := stages_complete (rekey A i) B p.runs ⟨p.coversSource,p.coversTarget⟩
    ⟨.leaf p',leaf_mem p' hp,
      (same_runs p (j := B.key) p' hr).trans
        (congrArg (fun s => castKeys s i B.key) (Summary.id_right p.read).symm)⟩
  | .cons q rest =>
    let c := mid (rekey A i) C B.size
    let ⟨p',hp,hr⟩ := stages_complete (rekey A i) c p.runs ⟨p.coversSource,p.coversTarget⟩
    let ⟨v,hv,he⟩ := synth_cons q rest c.key
    ⟨.node (.leaf p') v,node_mem B.size hp (positive q rest) hv,
      ((congrArg (fun s => s.comp v.evaluate) (same_runs p (j := c.key) p' hr)).trans
        (congrArg (Summary.comp (castKeys p.read i c.key)) he)).trans
        (same_comp p.read (Chain.cons q rest).observe i c.key C.key)⟩
termination_by structural xs

private theorem synth_chain {A B : Version u} (xs : Chain A B) :
    ∃ t ∈ bucket A B (cost xs), t.evaluate = xs.observe :=
  match xs with
  | .nil a => ⟨.empty a, by simp [bucket, cost, zero], rfl⟩
  | .cons (a := a) p rest => synth_cons p rest a.key

/-- Every history has a synthetic representative at the same budget.
The equality is of all five lists, not just pointwise membership. -/
theorem bucket_complete (t : Tree A B) :
    ∃ v ∈ bucket A B (weight t), materialize v = materialize t :=
  let ⟨v,hv,eq⟩ := synth_chain t.sequence
  ⟨v,hv,(materialize_eq_iff _ _).mpr (eq.trans t.correct.symm)⟩

end Marque.Synthesis
