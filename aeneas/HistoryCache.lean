import Extracted
import Marque.History

open Aeneas.Std Aeneas.Std.core.ops.function Extracted.history

private def CacheSound {M K T : Type} (entries : M → K → Option T)
    (valid : K → T → Prop) (m : M) : Prop :=
  ∀ k v, entries m k = some v → valid k v

theorem refines {M K T L W F : Type} [DecidableEq K]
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
