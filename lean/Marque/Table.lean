import Marque.History

/-!
# Executable finite compaction
A deliberately simple oracle for small inputs. Store only positive finite
answers. No function, subtree, payload or intermediate version lives in Table.
-/
namespace Marque

class Domain (α : Type) where
  items : List α
  complete : ∀ x, x ∈ items

instance {n : Nat} : Domain (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
instance : Domain Unit := ⟨[()], fun _ => List.Mem.head _⟩

instance : Domain Label where
  items := [⟨.copied,.known⟩, ⟨.copied,.unknown⟩, ⟨.copied,.absent⟩,
            ⟨.aligned,.known⟩, ⟨.aligned,.unknown⟩, ⟨.aligned,.absent⟩,
            ⟨.opaque,.known⟩, ⟨.opaque,.unknown⟩, ⟨.opaque,.absent⟩]
  complete := by grind (gen := 12) [cases Label, cases Alignment, cases Derivation]

instance {α β : Type} [Domain α] [Domain β] : Domain (α × β) where
  items := (Domain.items (α := α)).flatMap fun a =>
    (Domain.items (α := β)).map fun b => (a,b)
  complete := fun ⟨a,b⟩ => List.mem_flatMap.mpr
    ⟨a, Domain.complete a, List.mem_map.mpr ⟨b, Domain.complete b, rfl⟩⟩

def collect {α : Type} [Domain α] (p : α → Prop) [DecidablePred p] : List α :=
  Domain.items.filter fun x => decide (p x)

theorem collect_spec {α : Type} [Domain α] (p : α → Prop) [DecidablePred p] (x : α) :
    x ∈ collect p ↔ p x :=
  List.mem_filter.trans
    ⟨fun h => of_decide_eq_true h.2, fun h => ⟨Domain.complete x, decide_eq_true h⟩⟩

instance existsLabel (p : Label → Prop) [∀ x, Decidable (p x)] : Decidable (∃ a, p a) :=
  decidable_of_iff (∃ a, a ∈ Domain.items ∧ p a)
    ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨a,Domain.complete a,h⟩⟩

variable {u : Type} {A B C : Version u}

structure Table (a b : Version u) where
  fwd : List (Cut a × Cut b)
  rev : List (Cut b × Cut a)
  links : List (Cell a × Cell b × Label)
  born : List (Cell b × Label)
  lost : List (Cell a × Label)

def Table.read (t : Table A B) : Summary A B where
  fwd i j := (i,j) ∈ t.fwd
  rev j i := (j,i) ∈ t.rev
  links i j e := (i,j,e) ∈ t.links
  born _ j e := (j,e) ∈ t.born
  lost i _ e := (i,e) ∈ t.lost

structure Tests (s : Summary A B) where
  fwd : ∀ i j, Decidable (s.fwd i j)
  rev : ∀ i j, Decidable (s.rev i j)
  links : ∀ i j e, Decidable (s.links i j e)
  born : ∀ j e, Decidable (s.born () j e)
  lost : ∀ i e, Decidable (s.lost i () e)

def pack (p : Summary A B) (d : Tests p) : Table A B where
  fwd := @collect _ _ (fun (i,j) => p.fwd i j) (fun x => d.fwd x.1 x.2)
  rev := @collect _ _ (fun (j,i) => p.rev j i) (fun x => d.rev x.1 x.2)
  links := @collect _ _ (fun (i,j,e) => p.links i j e) (fun x => d.links x.1 x.2.1 x.2.2)
  born := @collect _ _ (fun (j,e) => p.born () j e) (fun x => d.born x.1 x.2)
  lost := @collect _ _ (fun (i,e) => p.lost i () e) (fun x => d.lost x.1 x.2)

theorem unpack (p : Summary A B) (d : Tests p) : (pack p d).read = p := by
  simp [Table.read, pack, collect_spec]
private def testCuts : ∀ rs i j, Decidable (cuts rs i j)
  | [], i, j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | r :: rs, i, j =>
    letI hd : Decidable (r.cuts i j) := by unfold Run.cuts; infer_instance
    letI := testCuts rs (i-r.old) (j-r.new)
    inferInstanceAs (Decidable (r.cuts i j ∨
      (r.old ≤ i ∧ r.new ≤ j ∧ cuts rs (i-r.old) (j-r.new))))

private def testLinks : ∀ rs i j e, Decidable (links rs i j e)
  | [], _, _, _ => isFalse id
  | r :: rs, i, j, e =>
    letI hd : Decidable (r.links i j e) := by unfold Run.links; infer_instance
    letI := testLinks rs (i-r.old) (j-r.new) e
    inferInstanceAs (Decidable (r.links i j e ∨
      (r.old ≤ i ∧ r.new ≤ j ∧ links rs (i-r.old) (j-r.new) e)))

private def testFresh : ∀ rs j, Decidable (fresh rs j)
  | [], _ => isFalse id
  | r :: rs, j =>
    letI := testFresh rs (j-r.new)
    inferInstanceAs (Decidable ((r.old = 0 ∧ j < r.new) ∨ (r.new ≤ j ∧ fresh rs (j-r.new))))

def stepTests (p : Step A B) : Tests p.read where
  fwd i j := testCuts p.runs i.val j.val
  rev j i := testCuts (p.runs.map Run.flip) j.val i.val
  links i j e := testLinks p.runs i.val j.val e
  born j e :=
    letI := testFresh p.runs j.val
    inferInstanceAs (Decidable (fresh p.runs j.val ∧ e = .one))
  lost i e :=
    letI := testFresh (p.runs.map Run.flip) i.val
    inferInstanceAs (Decidable (fresh (p.runs.map Run.flip) i.val ∧ e = .one))

def identityTests (a : Version u) : Tests (.identity a) where
  fwd i j := decEq i j
  rev i j := decEq i j
  links i j e := inferInstanceAs (Decidable (i = j ∧ e = .one))
  born _ _ := isFalse id
  lost _ _ := isFalse id
-- The three nested finite existential decisions exceed the default term size.
set_option synthInstance.maxSize 1024 in
def joinTests (l : Table A B) (r : Table B C) : Tests (l.read.comp r.read) where
  fwd x z := inferInstanceAs (Decidable
    (∃ y : Cut B, (x,y) ∈ l.fwd ∧ (y,z) ∈ r.fwd))
  rev z x := inferInstanceAs (Decidable
    (∃ y : Cut B, (z,y) ∈ r.rev ∧ (y,x) ∈ l.rev))
  links x z e := inferInstanceAs (Decidable
    (∃ (y : Cell B) (a b : Label), (x,y,a) ∈ l.links ∧ (y,z,b) ∈ r.links ∧ a.follow b = e))
  born z e := inferInstanceAs (Decidable
    ((∃ (y : Cell B) (a b : Label), (y,a) ∈ l.born ∧ (y,z,b) ∈ r.links ∧ a.follow b = e) ∨
      (z,e) ∈ r.born))
  lost x e := inferInstanceAs (Decidable
    ((x,e) ∈ l.lost ∨
      ∃ (y : Cell B) (a b : Label), (x,y,a) ∈ l.links ∧ (y,b) ∈ r.lost ∧ a.follow b = e))

def Table.join (l : Table A B) (r : Table B C) : Table A C :=
  pack (l.read.comp r.read) (joinTests l r)

theorem Table.join_correct (l : Table A B) (r : Table B C) :
    (l.join r).read = l.read.comp r.read :=
  unpack _ _

def materialize {A B : Version u} : Tree A B → Table A B
  | .empty v => pack _ (identityTests v)
  | .leaf p => pack _ (stepTests p)
  | .node l r => (materialize l).join (materialize r)

theorem materialize_correct {A B : Version u} :
    ∀ t : Tree A B, (materialize t).read = t.evaluate
  | .empty v => unpack _ (identityTests v)
  | .leaf p => unpack _ (stepTests p)
  | .node l r =>
    (Table.join_correct (materialize l) (materialize r)).trans
      ((congrArg (fun s => Summary.comp s (materialize r).read) (materialize_correct l)).trans
        (congrArg (Summary.comp l.evaluate) (materialize_correct r)))

theorem discard_history (t : Tree A B) :
    (materialize t).read = t.sequence.observe :=
  (materialize_correct t).trans t.correct

theorem regroup_tables {t u' : Tree A B} (h : t.sequence = u'.sequence) :
    (materialize t).read = (materialize u').read :=
  (discard_history t).trans ((congrArg Chain.observe h).trans (discard_history u').symm)

theorem compact_in_context {D : Version u} (p : Summary A B) (t : Tree B C) (q : Summary C D) :
    (p.comp (materialize t).read).comp q = p.comp (t.sequence.observe.comp q) :=
  (congrArg (fun s => (p.comp s).comp q) (discard_history t)).trans (Summary.assoc _ _ _)
end Marque
