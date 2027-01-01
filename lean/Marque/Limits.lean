import Marque.Cases

/-!
# Limits of an ordinary step and of endpoint summaries

The first obstruction needs no insert or delete. The second uses an
insertion followed by a deletion, leaving no observable endpoint material.
-/
namespace Marque

/-- Any three corners of a rectangle in a primitive imply the fourth. -/
private theorem local_rectangle {r : Run} {x u y v e f g}
    (a : r.links x y e) (b : r.links u y f) (c : r.links u v g) :
    r.links x v e :=
  ⟨a.1,c.2.1,fun h => (a.2.2.1 h).trans ((b.2.2.1 h).symm.trans (c.2.2.1 h)),a.2.2.2⟩

/-- Shared coordinates force all three links to belong to the same run. -/
private theorem runs_rectangle : ∀ {rs : List Run} {x u y v e f g},
    links rs x y e → links rs u y f → links rs u v g → links rs x v e
  | [], _, _, _, _, _, _, _, h, _, _ => False.elim h
  | _ :: _, _, _, _, _, _, _, _, .inl a, .inl b, .inl c =>
    .inl (local_rectangle a b c)
  | _ :: _, _, _, _, _, _, _, _, .inl _, .inl b, .inr c =>
    False.elim ((Nat.not_le.mpr b.1) c.1)
  | _ :: _, _, _, _, _, _, _, _, .inl a, .inr b, _ =>
    False.elim ((Nat.not_le.mpr a.2.1) b.2.1)
  | _ :: _, _, _, _, _, _, _, _, .inr a, .inl b, _ =>
    False.elim ((Nat.not_le.mpr b.2.1) a.2.1)
  | _ :: _, _, _, _, _, _, _, _, .inr _, .inr b, .inl c =>
    False.elim ((Nat.not_le.mpr c.1) b.1)
  | _ :: _, _, _, _, _, _, _, _, .inr a, .inr b, .inr c =>
    .inr ⟨a.1,c.2.1,runs_rectangle a.2.2 b.2.2 c.2.2⟩

def Rectangular {X Y : Type} (r : Relation X Y) :=
  ∀ x u y v, r x y → r u y → r u v → r x v

theorem Step.rectangular {U : Type} {A B : Version U} (p : Step A B) :
    Rectangular p.read.links.support :=
  fun _ _ _ _ ⟨e,a,_⟩ ⟨_,b,_⟩ ⟨_,c,_⟩ => ⟨e,runs_rectangle a b c,trivial⟩

namespace Cases

private theorem overlap_shape (i : Cell (v 10 2)) (j : Cell (v 12 2)) :
    overlap.evaluate.links.support i j ↔ i.val = 1 ∨ j.val = 0 := by
  simp only [overlap, Tree.evaluate, Summary.comp, Paths.support_join]
  simp only [via, Paths.support,
    Paths.select, expand, combine, Step.read, Step.runs, event, Event.runs, rep, keep,
    links, Run.links, Run.old, Run.new, Run.flip, Run.diagonal, Run.evidence,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append]
  constructor
  · rintro ⟨b, ⟨e,h,_⟩, ⟨f,k,_⟩⟩
    have hi : i.val < 2 := i.isLt
    grind
  · intro h
    refine ⟨⟨if i.val = 0 then 0 else if j.val = 0 then 1 else 2,by simp only [v]; split <;> first | decide | split <;> decide⟩, ?_, ?_⟩
    · refine ⟨if i.val = 0 then Label.one else uncertain,?_,trivial⟩
      have hi : i.val < 2 := i.isLt
      grind [uncertain]
    · refine ⟨if j.val = 0 then uncertain else Label.one,?_,trivial⟩
      have hj : j.val < 2 := j.isLt
      grind [uncertain]

/-- No choice of single-step edit boundaries can preserve even plain
support for ab → aXY → ZY, regardless of supplied derivation or grouping. -/
theorem no_single_step (p : Step (v 10 2) (v 12 2)) :
    p.read.links.support ≠ overlap.evaluate.links.support := by
  intro eq
  have h : Rectangular overlap.evaluate.links.support := eq ▸ p.rectangular
  have impossible := h ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩
  simp only [overlap_shape] at impossible
  exact absurd impossible (by decide)

def silent : Tree (v 31 0) (v 33 0) := .leaf ⟨34,[],rfl,rfl⟩

theorem same_endpoints : materialize temporary = materialize silent := rfl

/-- Even the concrete finite table loses information needed for an audit. -/
theorem no_recovery :
    ¬∃ recover : Table (v 31 0) (v 33 0) → List EventRef,
      ∀ t : Tree (v 31 0) (v 33 0), recover (materialize t) = t.sequence.refs := by
  rintro ⟨recover,ok⟩
  have h := (ok temporary).symm.trans ((congrArg recover same_endpoints).trans (ok silent))
  exact absurd h (by decide)

end Cases
end Marque
