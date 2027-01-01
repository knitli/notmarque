import Marque.Table
import Marque.Isolation

/-!
# Consumer query: Does any route certify this unit derivation?
This view is deliberately lossy. Composition always uses the underlying
joint evidence set. The empty set has no claimed structural association.
-/
namespace Marque

def chooseClaim (hasKnown hasUnknown empty : Bool) : Option Derivation :=
  if hasKnown then some .known
  else if hasUnknown then some .unknown
  else if empty then none
  else some .absent

def containsClaim (es : List Label) (d : Derivation) : Bool :=
  es.any (fun e => e.unitClaim == d)

def report (es : List Label) : Option Derivation :=
  chooseClaim (containsClaim es .known) (containsClaim es .unknown) es.isEmpty

theorem contains_spec (es : List Label) (d : Derivation) :
    containsClaim es d = true ↔ ∃ e ∈ es, e.unitClaim = d := by
  simp [containsClaim, List.any_eq_true]

private theorem cases_correct : ∀ a b c : Bool,
    (chooseClaim a b c = some .known ↔ a = true) ∧
    (chooseClaim a b c = some .unknown ↔ a ≠ true ∧ b = true) ∧
    (chooseClaim a b c = some .absent ↔ a ≠ true ∧ b ≠ true ∧ c ≠ true) := by
  decide

theorem report_known (es : List Label) :
    report es = some .known ↔ ∃ e ∈ es, e.unitClaim = .known :=
  (cases_correct _ _ _).1.trans (contains_spec es .known)

theorem report_unknown (es : List Label) :
    report es = some .unknown ↔ (¬∃ e ∈ es, e.unitClaim = .known) ∧
      ∃ e ∈ es, e.unitClaim = .unknown :=
  (cases_correct _ _ _).2.1.trans
    (and_congr (not_congr (contains_spec es .known)) (contains_spec es .unknown))

theorem report_none : ∀ es : List Label, report es = none ↔ es = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _ => by grind [report, chooseClaim,List.isEmpty]

private theorem only_absent : ∀ d : Derivation, d ≠ .known → d ≠ .unknown → d = .absent
  | .known, h, _ => False.elim (h rfl)
  | .unknown, _, h => False.elim (h rfl)
  | .absent, _, _ => rfl

theorem report_absent (es : List Label) :
    report es = some .absent ↔ es ≠ [] ∧ ∀ e ∈ es, e.unitClaim = .absent :=
  let flags := cases_correct (containsClaim es .known) (containsClaim es .unknown) es.isEmpty
  flags.2.2.trans
    ((and_congr (not_congr (contains_spec es .known))
      (and_congr (not_congr (contains_spec es .unknown)) (not_congr List.isEmpty_iff))).trans
      ⟨fun ⟨n,u,k⟩ => ⟨k, fun e he =>
          only_absent e.unitClaim (fun h => n ⟨e,he,h⟩) (fun h => u ⟨e,he,h⟩)⟩,
       fun ⟨k,all⟩ => ⟨fun ⟨e,he,h⟩ => Derivation.noConfusion ((all e he).symm.trans h),
         fun ⟨e,he,h⟩ => Derivation.noConfusion ((all e he).symm.trans h), k⟩⟩)

variable {u : Type} {a b : Version u}

def Table.labels (t : Table a b) (x : Cell a) (y : Cell b) :=
  collect (fun e : Label => (x,y,e) ∈ t.links)

theorem labels_correct (t : Tree a b) (x : Cell a) (y : Cell b) (e : Label) :
    e ∈ (materialize t).labels x y ↔ t.sequence.observe.links x y e :=
  (collect_spec (fun f => (x,y,f) ∈ (materialize t).links) e).trans
    (Iff.of_eq (congrArg (fun s : Summary a b => s.links x y e) (discard_history t)))

theorem certified_exact (t : Tree a b) (x : Cell a) (y : Cell b) :
    report ((materialize t).labels x y) = some .known ↔
      t.sequence.observe.links.certified x y :=
  (report_known _).trans
    ⟨fun ⟨e,h,k⟩ => ⟨e,(labels_correct t x y e).mp h,k⟩,
     fun ⟨e,h,k⟩ => ⟨e,(labels_correct t x y e).mpr h,k⟩⟩

theorem table_isolated (t : Tree a b) : Isolated (materialize t).read :=
  (materialize_correct t).symm ▸ t.isolated
end Marque
