import Marque.History

/-!
# Typed payloads and stable event keys
A producer may provide a proof of agreement or resolve a collision first.
The specification uses no DecidableEq on payloads. No table merge may hide
a conflict by picking the first value encountered.
-/
namespace Marque

variable {u M : Type} {A B C D : Version u}

def Chain.refs {A B : Version u} : Chain A B → List EventRef
  | .nil _ => []
  | .cons step rest =>
    step.events.map (fun e => ⟨step.key, e.key⟩) ++ rest.refs

theorem Chain.refs_append {A B : Version u} :
    ∀ (p : Chain A B) (q : Chain B C), (p.append q).refs = p.refs ++ q.refs
  | .nil _, _ => rfl
  | .cons _ p, q => by simp only [append, refs, refs_append p q, List.append_assoc]

abbrev Payloads (M : Type) := EventRef → Option M
namespace Payloads

def Agree (p q : Payloads M) : Prop :=
  ∀ k a b, p k = some a → q k = some b → a = b

/-- Used internally. The public history constructor requires agreement. -/
def overlay (p q : Payloads M) : Payloads M :=
  fun k => match p k with
  | some x => some x
  | none => q k

theorem lookup {p q : Payloads M} (h : Agree p q) (k : EventRef) (m : M) :
    overlay p q k = some m ↔ p k = some m ∨ q k = some m := by
  cases hp : p k with
  | none => simp [overlay,hp]
  | some a =>
    simp only [overlay, hp]
    exact ⟨Or.inl, fun s => s.elim id (fun hq => congrArg some (h k a m hp hq))⟩

theorem conflicts {p q : Payloads M} {k a b} (l : p k = some a) (r : q k = some b)
    (diff : a ≠ b) : ¬Agree p q := fun h => diff (h k a b l r)

theorem assoc (p q r : Payloads M) :
    overlay (overlay p q) r = overlay p (overlay q r) := by
  funext k
  cases h : p k <;> simp [overlay,h]

theorem left_domain (p q r : Payloads M) :
    (Agree p q ∧ Agree (overlay p q) r) ↔ Agree p q ∧ Agree p r ∧ Agree q r :=
  ⟨fun ⟨pq,h⟩ => ⟨pq,
      fun k a b ha hb => h k a b ((lookup pq k a).mpr (.inl ha)) hb,
      fun k a b ha hb => h k a b ((lookup pq k a).mpr (.inr ha)) hb⟩,
   fun ⟨pq,pr,qr⟩ => ⟨pq,fun k a b ha hb =>
      ((lookup pq k a).mp ha).elim (fun pa => pr k a b pa hb) (fun qa => qr k a b qa hb)⟩⟩

theorem right_domain (p q r : Payloads M) :
    (Agree q r ∧ Agree p (overlay q r)) ↔ Agree p q ∧ Agree p r ∧ Agree q r :=
  ⟨fun ⟨qr,h⟩ =>
     ⟨fun k a b ha hb => h k a b ha ((lookup qr k b).mpr (.inl hb)),
      fun k a b ha hb => h k a b ha ((lookup qr k b).mpr (.inr hb)),qr⟩,
   fun ⟨pq,pr,qr⟩ => ⟨qr,fun k a b ha hb =>
      ((lookup qr k b).mp hb).elim (pq k a b ha) (pr k a b ha)⟩⟩

/-- The two bracketings succeed for exactly the same triples. -/
theorem accepts_rotation (p q r : Payloads M) :
    (Agree p q ∧ Agree (overlay p q) r) ↔ (Agree q r ∧ Agree p (overlay q r)) :=
  (left_domain p q r).trans (right_domain p q r).symm

end Payloads
namespace History

/-- Keep the full tree. A shared key must denote the same payload. -/
def attach (l : History A B M) (r : History B C M)
    (_ : Payloads.Agree l.lookup r.lookup) : History A C M :=
  ⟨.node l.tree r.tree,Payloads.overlay l.lookup r.lookup⟩

theorem attach_refs (l : History A B M) (r : History B C M) (h) :
    (l.attach r h).tree.sequence.refs = l.tree.sequence.refs ++ r.tree.sequence.refs :=
  Chain.refs_append l.tree.sequence r.tree.sequence

theorem attach_lookup (l : History A B M) (r : History B C M) (h) (k : EventRef) (x : M) :
    (l.attach r h).lookup k = some x ↔ l.lookup k = some x ∨ r.lookup k = some x :=
  Payloads.lookup h k x

theorem attach_assoc (p : History A B M) (q : History B C M) (r : History C D M)
    (pq : Payloads.Agree p.lookup q.lookup)
    (pqr : Payloads.Agree (p.attach q pq).lookup r.lookup)
    (qr : Payloads.Agree q.lookup r.lookup)
    (pqr' : Payloads.Agree p.lookup (q.attach r qr).lookup) :
    let left := (p.attach q pq).attach r pqr
    let right := p.attach (q.attach r qr) pqr'
    left.tree.sequence = right.tree.sequence ∧ left.tree.evaluate = right.tree.evaluate ∧
      left.lookup = right.lookup :=
  ⟨Tree.rotation p.tree q.tree r.tree, Tree.rotation_all p.tree q.tree r.tree,
    Payloads.assoc p.lookup q.lookup r.lookup⟩

theorem erase_attach (p : History A B M) (q : History B C M) (h) :
    (p.attach q h).erase = p.erase.attach q.erase (fun _ _ _ x _ => nomatch x) := rfl

end History
end Marque
