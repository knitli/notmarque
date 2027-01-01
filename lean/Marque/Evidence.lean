import Std

/-!
# Path evidence
Alignment and derivation are independent. An endpoint answer is a SET of
joint labels. Cross-products of separate endpoint projections are unsound.
-/
namespace Marque

inductive Alignment
  | copied | aligned | opaque
  deriving DecidableEq, Repr

inductive Derivation
  | known | unknown | absent
  deriving DecidableEq, Repr

def Alignment.follow : Alignment → Alignment → Alignment
  | .copied, b => b
  | .aligned, .opaque => .opaque
  | .aligned, _ => .aligned
  | .opaque, _ => .opaque

def Derivation.follow : Derivation → Derivation → Derivation
  | .known, b => b
  | .unknown, .absent => .absent
  | .unknown, _ => .unknown
  | .absent, _ => .absent

theorem Alignment.assoc (a b c : Alignment) :
    (a.follow b).follow c = a.follow (b.follow c) := by
  grind [cases Alignment, Alignment.follow]

structure Label where
  alignment : Alignment
  derivation : Derivation
  deriving DecidableEq, Repr

def Label.one : Label := ⟨.copied, .known⟩

def Label.follow (a b : Label) : Label :=
  ⟨a.alignment.follow b.alignment, a.derivation.follow b.derivation⟩

/-- A known assertion about a whole opaque block cannot certify a unit pair. -/
def Label.unitClaim (e : Label) : Derivation :=
  match e.alignment, e.derivation with
  | .opaque, .known => .unknown
  | _, d => d

theorem Derivation.assoc (a b c : Derivation) :
    (a.follow b).follow c = a.follow (b.follow c) := by
  grind [cases Derivation, Derivation.follow]

theorem Label.assoc (a b c : Label) :
    (a.follow b).follow c = a.follow (b.follow c) :=
  by simp only [Label.follow, Alignment.assoc, Derivation.assoc]

@[simp] theorem Label.leftId (e : Label) : one.follow e = e := rfl

@[simp] theorem Label.rightId : ∀ e : Label, e.follow one = e
  | ⟨.copied, .known⟩ | ⟨.copied, .unknown⟩ | ⟨.copied, .absent⟩
  | ⟨.aligned, .known⟩ | ⟨.aligned, .unknown⟩ | ⟨.aligned, .absent⟩
  | ⟨.opaque, .known⟩ | ⟨.opaque, .unknown⟩ | ⟨.opaque, .absent⟩ => rfl

theorem Label.unitClaim_follow (a b : Label) :
    (a.follow b).unitClaim = a.unitClaim.follow b.unitClaim := by
  grind [cases Label, cases Alignment, cases Derivation, Label.follow,
    Label.unitClaim, Alignment.follow, Derivation.follow]

theorem Derivation.known_iff (a b : Derivation) :
    a.follow b = .known ↔ a = .known ∧ b = .known := by
  grind [cases Derivation, Derivation.follow]

theorem Derivation.absent_iff (a b : Derivation) :
    a.follow b = .absent ↔ a = .absent ∨ b = .absent := by
  grind [cases Derivation, Derivation.follow]

theorem Alignment.copied_iff (a b : Alignment) :
    a.follow b = .copied ↔ a = .copied ∧ b = .copied := by
  grind [cases Alignment, Alignment.follow]

theorem Alignment.opaque_iff (a b : Alignment) :
    a.follow b = .opaque ↔ a = .opaque ∨ b = .opaque := by
  grind [cases Alignment, Alignment.follow]

theorem Label.known_iff (a b : Label) :
    (a.follow b).unitClaim = .known ↔ a.unitClaim = .known ∧ b.unitClaim = .known :=
  (congrArg (· = Derivation.known) (unitClaim_follow a b)) ▸ Derivation.known_iff _ _

end Marque
