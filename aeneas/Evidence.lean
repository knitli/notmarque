import Extracted
import Marque.Evidence

private def rustAlignment : Marque.Alignment → Extracted.Alignment
  | .copied => .Copied
  | .aligned => .Aligned
  | .opaque => .Opaque

private def rustDerivation : Marque.Derivation → Extracted.Derivation
  | .known => .Known
  | .unknown => .Unknown
  | .absent => .Absent

private def rustLabel (e : Marque.Label) : Extracted.Label :=
  ⟨rustAlignment e.alignment, rustDerivation e.derivation⟩

set_option maxHeartbeats 1000000 in
theorem refines :
    (∀ a b : Marque.Label,
      Extracted.Label.follow (rustLabel a) (rustLabel b) = .ok (rustLabel (a.follow b))) ∧
    (∀ a : Marque.Label,
      Extracted.Label.unit_claim (rustLabel a) = .ok (rustDerivation a.unitClaim)) := by
  constructor
  · rintro ⟨a, d⟩ ⟨b, e⟩
    cases a <;> cases d <;> cases b <;> cases e <;>
      simp only [Extracted.Label.follow, Aeneas.Std.bind_tc_ok, rustLabel, rustAlignment,
        rustDerivation, Marque.Label.follow, Marque.Alignment.follow, Marque.Derivation.follow]
  · rintro ⟨a, d⟩
    cases a <;> cases d <;> rfl
