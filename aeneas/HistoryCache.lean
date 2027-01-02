import Extracted
import Marque.History

open Aeneas.Std Aeneas.Std.core.ops.function Extracted.history

private def CacheSound {M K T : Type} (entries : M → K → Option T)
    (valid : K → T → Prop) (m : M) : Prop :=
  ∀ k v, entries m k = some v → valid k v

theorem cacheStepRefines {M K T L W F : Type} [DecidableEq K]
    (cloner : core.clone.Clone T)
    (lookup : FnOnce L (M × K) (Option T)) (insert : FnOnce W (M × K × T) M)
    (compute : FnOnce F M (M × T)) (reader : L) (writer : W) (folder : F)
    (entries : M → K → Option T)
    (readEntry : ∀ m k, lookup.call_once reader (m, k) = .ok (entries m k))
    (writeEntry : ∀ m k v, ∃ out, insert.call_once writer (m, k, v) = .ok out ∧
      ∀ other, entries out other = if other = k then some v else entries m other)
    (cloneValue : ∀ v, cloner.clone v = .ok v)
    (m : M) :
    (fold_cached cloner lookup insert compute m none reader writer folder =
      compute.call_once folder m) ∧
    (∀ k v, entries m k = some v →
      fold_cached cloner lookup insert compute m (some k) reader writer folder = .ok (m, v)) ∧
    (∀ k v next, entries m k = none → compute.call_once folder m = .ok (next, v) →
      ∃ out, fold_cached cloner lookup insert compute m (some k) reader writer folder =
        .ok (out, v) ∧
        ∀ other, entries out other = if other = k then some v else entries next other) ∧
    (∀ (valid : K → T → Prop) (expected : T → Prop) (key : Option K),
      CacheSound entries valid m →
      (∀ k, key = some k → ∀ v, valid k v ↔ expected v) →
      (key.bind (entries m) = none →
        ∃ next v, compute.call_once folder m = .ok (next, v) ∧
          expected v ∧ CacheSound entries valid next) →
      ∃ out v, fold_cached cloner lookup insert compute m key reader writer folder =
        .ok (out, v) ∧ expected v ∧ CacheSound entries valid out) ∧
    (∀ {u : Type}
      (subtrees : K → (Σ a : Marque.Version u, Σ b : Marque.Version u, Marque.Tree a b))
      (represents : ∀ {a b : Marque.Version u}, T → Marque.Summary a b → Prop)
      {a b : Marque.Version u} (tree : Marque.Tree a b) (key : Option K),
      (∀ k, key = some k → subtrees k = ⟨a, b, tree⟩) →
      let valid := fun k v => represents v (subtrees k).2.2.sequence.observe
      CacheSound entries valid m →
      (key.bind (entries m) = none →
        ∃ next v, compute.call_once folder m = .ok (next, v) ∧
          represents v tree.evaluate ∧ CacheSound entries valid next) →
      ∃ out v, fold_cached cloner lookup insert compute m key reader writer folder =
        .ok (out, v) ∧ represents v tree.sequence.observe ∧ CacheSound entries valid out) := by
  have hit : ∀ k v, entries m k = some v →
      fold_cached cloner lookup insert compute m (some k) reader writer folder = .ok (m, v) := by
    intro k v found
    simp [fold_cached, readEntry, found]
  have miss : ∀ k v next, entries m k = none → compute.call_once folder m = .ok (next, v) →
      ∃ out, fold_cached cloner lookup insert compute m (some k) reader writer folder =
        .ok (out, v) ∧
        ∀ other, entries out other = if other = k then some v else entries next other := by
    intro k v next absent run
    obtain ⟨out, stored, otherEntries⟩ := writeEntry next k v
    exact ⟨out, by simp [fold_cached, readEntry, absent, run, cloneValue, stored], otherEntries⟩
  have semantic (valid : K → T → Prop) (expected : T → Prop) (key : Option K)
      (sound : CacheSound entries valid m)
      (keyMeaning : ∀ k, key = some k → ∀ v, valid k v ↔ expected v)
      (computeMiss : key.bind (entries m) = none →
        ∃ next v, compute.call_once folder m = .ok (next, v) ∧
          expected v ∧ CacheSound entries valid next) :
      ∃ out v, fold_cached cloner lookup insert compute m key reader writer folder =
        .ok (out, v) ∧ expected v ∧ CacheSound entries valid out := by
    cases key with
    | none => exact computeMiss rfl
    | some k =>
      have meaning := keyMeaning k rfl
      cases found : entries m k with
      | some v => exact ⟨m, v, hit k v found, (meaning v).mp (sound k v found), sound⟩
      | none =>
        obtain ⟨next, value, run, correct, nextSound⟩ := computeMiss found
        obtain ⟨out, cached, updated⟩ := miss k value next found run
        refine ⟨out, value, cached, correct, ?_⟩
        intro other v occupied
        by_cases same : other = k
        · subst other
          have equal : value = v := by simpa [updated] using occupied
          exact equal ▸ (meaning value).mpr correct
        · exact nextSound other v (by simpa [updated, same] using occupied)
  refine ⟨rfl, hit, miss, semantic, ?_⟩
  intro u subtrees represents a b tree key keyTree valid sound computeMiss
  apply semantic valid _ key sound
  · intro k used v
    dsimp only [valid]
    rw [keyTree k used]
  · intro absent
    simpa only [tree.correct] using computeMiss absent

section HistoryFold

open Marque

variable {u M K T L W : Type}

/-- Model the recursive caller of the extracted cache operation. Each occurrence
    can select a key by its path, recorded from the occurrence back to the root.
    The Rust pointer selection and recursive call sites are outside extraction. -/
def memoizedFold
    (cached : FnOnce Unit M (M × T) → M → Option K → L → W → Unit → Result (M × T))
    (reader : L) (writer : W)
    (keyAt : List Bool → Option K)
    (empty : Version u → Result T)
    (leaf : ∀ {a b : Version u}, Step a b → Result T)
    (join : T → T → Result T) {a b : Version u} (tree : Tree a b) (path : List Bool) (m : M) :
    Result (M × T) :=
  cached ⟨fun _ memo =>
    match tree with
    | .empty v => do
      let value ← empty v
      .ok (memo, value)
    | .leaf s => do
      let value ← leaf s
      .ok (memo, value)
    | .node l r => do
      let (next, x) ← memoizedFold cached reader writer keyAt empty leaf join l (false :: path) memo
      let (out, y) ← memoizedFold cached reader writer keyAt empty leaf join r (true :: path) next
      let value ← join x y
      .ok (out, value)⟩ m (keyAt path) reader writer ()

/-- A key identifies one subtree. Equal histories at distinct occurrences
    can use distinct keys, and shared occurrences can select the same key. -/
def KeysIdentify
    (subtrees : K → (Σ a : Version u, Σ b : Version u, Tree a b))
    (keyAt : List Bool → Option K) {a b : Version u} (tree : Tree a b) (path : List Bool) : Prop :=
  (∀ k, keyAt path = some k → subtrees k = ⟨a, b, tree⟩) ∧
  match tree with
  | .empty _ | .leaf _ => True
  | .node l r => KeysIdentify subtrees keyAt l (false :: path) ∧
    KeysIdentify subtrees keyAt r (true :: path)

private def CachePreserves (entries : M → K → Option T) (m out : M) : Prop :=
  ∀ k v, entries m k = some v → entries out k = some v

private theorem cachedOccurrence [DecidableEq K]
    (cloner : core.clone.Clone T)
    (lookup : FnOnce L (M × K) (Option T)) (insert : FnOnce W (M × K × T) M)
    (compute : FnOnce Unit M (M × T)) (reader : L) (writer : W)
    (entries : M → K → Option T)
    (readEntry : ∀ m k, lookup.call_once reader (m, k) = .ok (entries m k))
    (writeEntry : ∀ m k v, ∃ out, insert.call_once writer (m, k, v) = .ok out ∧
      ∀ other, entries out other = if other = k then some v else entries m other)
    (cloneValue : ∀ v, cloner.clone v = .ok v)
    (m : M) (key : Option K) (valid : K → T → Prop) (expected : T → Prop)
    (sound : CacheSound entries valid m)
    (keyMeaning : ∀ k, key = some k → ∀ v, valid k v ↔ expected v)
    (computeMiss : key.bind (entries m) = none →
      ∃ next v, compute.call_once () m = .ok (next, v) ∧ expected v ∧
        CacheSound entries valid next ∧ CachePreserves entries m next) :
    ∃ out v, fold_cached cloner lookup insert compute m key reader writer () = .ok (out, v) ∧
      expected v ∧ CacheSound entries valid out ∧ CachePreserves entries m out ∧
      (∀ k, key = some k → entries out k = some v) := by
  have policy := cacheStepRefines cloner lookup insert compute reader writer () entries
    readEntry writeEntry cloneValue m
  obtain ⟨out, v, run, correct, outSound⟩ :=
    policy.2.2.2.1 valid expected key sound keyMeaning (by
      intro absent
      obtain ⟨next, value, computed, observed, nextSound, _⟩ := computeMiss absent
      exact ⟨next, value, computed, observed, nextSound⟩)
  refine ⟨out, v, run, correct, outSound, ?_⟩
  have finish {next value}
      (executed : fold_cached cloner lookup insert compute m key reader writer () =
        .ok (next, value))
      (preserves : CachePreserves entries m next)
      (stored : ∀ k, key = some k → entries next k = some value) :
      CachePreserves entries m out ∧ (∀ k, key = some k → entries out k = some v) := by
    have equal : (out, v) = (next, value) := Result.ok_injective (run.symm.trans executed)
    cases equal
    exact ⟨preserves, stored⟩
  cases key with
  | none =>
    obtain ⟨next, value, computed, _, _, preserves⟩ := computeMiss rfl
    exact finish (policy.1.trans computed) preserves (by simp)
  | some k =>
    cases found : entries m k with
    | some value =>
      apply finish (policy.2.1 k value found) (fun _ _ present => present)
      rintro other ⟨rfl⟩
      exact found
    | none =>
      obtain ⟨next, value, computed, _, _, preserves⟩ := computeMiss found
      obtain ⟨stored, executed, updated⟩ := policy.2.2.1 k value next found computed
      apply finish executed
      · intro other old present
        by_cases same : other = k
        · subst other
          simp [found] at present
        · simpa [updated, same] using preserves other old present
      · rintro other ⟨rfl⟩
        simp [updated]

/-- The memo is threaded through the left and right occurrences in order.
    A keyed occurrence returns its stored value on a hit. A completed fold preserves
    existing entries and stores the result at its key, if it has one. -/
theorem refines [DecidableEq K]
    (cloner : core.clone.Clone T)
    (lookup : FnOnce L (M × K) (Option T)) (insert : FnOnce W (M × K × T) M)
    (reader : L) (writer : W) (entries : M → K → Option T)
    (readEntry : ∀ m k, lookup.call_once reader (m, k) = .ok (entries m k))
    (writeEntry : ∀ m k v, ∃ out, insert.call_once writer (m, k, v) = .ok out ∧
      ∀ other, entries out other = if other = k then some v else entries m other)
    (cloneValue : ∀ v, cloner.clone v = .ok v)
    (keyAt : List Bool → Option K)
    (subtrees : K → (Σ a : Version u, Σ b : Version u, Tree a b))
    (represents : ∀ {a b : Version u}, T → Summary a b → Prop)
    (empty : Version u → Result T)
    (leaf : ∀ {a b : Version u}, Step a b → Result T)
    (join : T → T → Result T)
    (emptyCorrect : ∀ v, ∃ x, empty v = .ok x ∧ represents x (Summary.identity v))
    (leafCorrect : ∀ {a b} (s : Step a b), ∃ x, leaf s = .ok x ∧ represents x s.read)
    (joinCorrect : ∀ {a b c} {s : Summary a b} {t : Summary b c} {x y},
      represents x s → represents y t → ∃ z, join x y = .ok z ∧ represents z (s.comp t))
    {a b : Version u} (tree : Tree a b) (path : List Bool) (m : M) :
    let fold := memoizedFold (fold_cached cloner lookup insert) reader writer keyAt empty leaf join
    let valid := fun k v => represents v (subtrees k).2.2.sequence.observe
    (∀ k v, keyAt path = some k → entries m k = some v → fold tree path m = .ok (m, v)) ∧
    (KeysIdentify subtrees keyAt tree path → CacheSound entries valid m →
      ∃ out v, fold tree path m = .ok (out, v) ∧ represents v tree.sequence.observe ∧
        CacheSound entries valid out ∧ CachePreserves entries m out ∧
        (∀ k, keyAt path = some k → entries out k = some v)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k v selected found
    rw [memoizedFold]
    simp [fold_cached, selected, readEntry, found]
  have meaning {a b : Version u} {t : Tree a b} {p : List Bool}
      (keys : KeysIdentify subtrees keyAt t p) k (selected : keyAt p = some k) (v : T) :
      represents v (subtrees k).2.2.sequence.observe ↔ represents v t.sequence.observe := by
    rw [KeysIdentify.eq_def] at keys
    rw [keys.1 k selected]
  induction tree generalizing path m with
  | empty v =>
    intro keys sound
    rw [memoizedFold]
    apply cachedOccurrence cloner lookup insert _ reader writer entries readEntry writeEntry
      cloneValue m _ _ _ sound (meaning keys)
    intro _
    obtain ⟨value, run, correct⟩ := emptyCorrect v
    refine ⟨m, value, by simp [run], ?_, sound, fun _ _ present => present⟩
    simpa only [← Tree.correct, Tree.evaluate] using correct
  | leaf s =>
    intro keys sound
    rw [memoizedFold]
    apply cachedOccurrence cloner lookup insert _ reader writer entries readEntry writeEntry
      cloneValue m _ _ _ sound (meaning keys)
    intro _
    obtain ⟨value, run, correct⟩ := leafCorrect s
    refine ⟨m, value, by simp [run], ?_, sound, fun _ _ present => present⟩
    simpa only [← Tree.correct, Tree.evaluate] using correct
  | node l r leftIH rightIH =>
    intro keys sound
    rw [memoizedFold]
    apply cachedOccurrence cloner lookup insert _ reader writer entries readEntry writeEntry
      cloneValue m _ _ _ sound (meaning keys)
    intro _
    obtain ⟨next, x, leftRun, leftCorrect, nextSound, leftPreserves, _⟩ :=
      leftIH (false :: path) m keys.2.1 sound
    obtain ⟨out, y, rightRun, rightCorrect, outSound, rightPreserves, _⟩ :=
      rightIH (true :: path) next keys.2.2 nextSound
    obtain ⟨value, run, correct⟩ := joinCorrect leftCorrect rightCorrect
    refine ⟨out, value, by simp [leftRun, rightRun, run], ?_, outSound,
      fun k v present => rightPreserves k v (leftPreserves k v present)⟩
    simpa only [Tree.sequence, Chain.observe_append] using correct

end HistoryFold
