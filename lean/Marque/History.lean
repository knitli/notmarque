import Marque.Runs

/-!
# Two interpretations of one history
The ordered sequence is the reference. The tree evaluates subtrees independently.
Only the sequence records event identities. Both are indexed by version and unit.
-/
namespace Marque

variable {u : Type} {A B C D : Version u}

inductive Chain : Version u → Version u → Type where
  | nil (v : Version u) : Chain v v
  | cons {a b c : Version u} (step : Step a b) (rest : Chain b c) : Chain a c

namespace Chain

def append {A B : Version u} : Chain A B → Chain B C → Chain A C
  | .nil _, ys => ys
  | .cons p xs, ys => .cons p (append xs ys)

def observe {A B : Version u} : Chain A B → Summary A B
  | .nil v => .identity v
  | .cons p xs => p.read.comp (observe xs)

theorem append_assoc {A B : Version u} : ∀ (xs : Chain A B) (ys : Chain B C) (zs : Chain C D),
    (xs.append ys).append zs = xs.append (ys.append zs)
  | .nil _, _, _ => rfl
  | .cons p xs, ys, zs => congrArg (Chain.cons p) (append_assoc xs ys zs)

theorem append_nil {A B : Version u} : ∀ xs : Chain A B, xs.append (.nil B) = xs
  | .nil _ => rfl
  | .cons p xs => congrArg (Chain.cons p) (append_nil xs)

theorem observe_append {A B : Version u} : ∀ (xs : Chain A B) (ys : Chain B C),
    (xs.append ys).observe = xs.observe.comp ys.observe
  | .nil _, ys => (Summary.id_left ys.observe).symm
  | .cons p xs, ys =>
    (congrArg (Summary.comp p.read) (observe_append xs ys)).trans
      (Summary.assoc p.read xs.observe ys.observe).symm

end Chain

inductive Tree : Version u → Version u → Type where
  | empty (v : Version u) : Tree v v
  | leaf {a b : Version u} (step : Step a b) : Tree a b
  | node {a b c : Version u} (left : Tree a b) (right : Tree b c) : Tree a c

namespace Tree

def sequence {A B : Version u} : Tree A B → Chain A B
  | .empty v => .nil v
  | .leaf p => .cons p (.nil _)
  | .node l r => l.sequence.append r.sequence

def evaluate {A B : Version u} : Tree A B → Summary A B
  | .empty v => .identity v
  | .leaf p => p.read
  | .node l r => l.evaluate.comp r.evaluate

/-- Induction over all tree shapes, without assuming balancing. -/
theorem correct {A B : Version u} : ∀ t : Tree A B, t.evaluate = t.sequence.observe
  | .empty _ => rfl
  | .leaf p => (Summary.id_right p.read).symm
  | .node l r =>
    (congrArg (fun s => Summary.comp s r.evaluate) l.correct).trans
      ((congrArg (Summary.comp l.sequence.observe) r.correct).trans
        (Chain.observe_append l.sequence r.sequence).symm)

theorem regroup {p q : Tree A B} (same : p.sequence = q.sequence) :
    p.evaluate = q.evaluate :=
  p.correct.trans ((congrArg Chain.observe same).trans q.correct.symm)

theorem rotation (p : Tree A B) (q : Tree B C) (r : Tree C D) :
    (node (node p q) r).sequence = (node p (node q r)).sequence :=
  Chain.append_assoc p.sequence q.sequence r.sequence

theorem rotation_all (p : Tree A B) (q : Tree B C) (r : Tree C D) :
    (node (node p q) r).evaluate = (node p (node q r)).evaluate :=
  regroup (rotation p q r)

theorem neutral_right (p : Tree A B) :
    (node p (.empty B)).sequence = p.sequence := Chain.append_nil p.sequence

theorem neutral_left (p : Tree A B) :
    (node (.empty A) p).sequence = p.sequence := rfl

end Tree
/-- A memo must be correct at the subtree where it will be used. -/
structure Cache (tree : Tree A B) where
  value : Summary A B
  sound : value = tree.sequence.observe

def Cache.combine {p : Tree A B} {q : Tree B C} (l : Cache p) (r : Cache q) :
    Cache (.node p q) :=
  ⟨l.value.comp r.value,
   (congrArg (fun s => Summary.comp s r.value) l.sound).trans
     ((congrArg (Summary.comp p.sequence.observe) r.sound).trans
       (Chain.observe_append p.sequence q.sequence).symm)⟩

theorem cached_subtree (l : Summary A B) {p : Tree B C} (memo : Cache p)
    (r : Summary C D) :
    (l.comp memo.value).comp r = l.comp (p.evaluate.comp r) :=
  (congrArg (fun s => (l.comp s).comp r) (memo.sound.trans p.correct.symm)).trans
    (Summary.assoc l p.evaluate r)

/-- Stable external key. A repeated step can have several tree occurrences. -/
structure EventRef where
  step : Nat
  event : Nat
  deriving DecidableEq, Repr

/-- No typeclass requirement on a host payload. -/
structure History (a b : Version u) (M : Type) where
  tree : Tree a b
  lookup : EventRef → Option M

namespace History

variable {M N : Type}

def map (f : M → N) (h : History A B M) : History A B N :=
  ⟨h.tree, fun key => (h.lookup key).map f⟩

def erase (h : History A B M) : History A B Unit :=
  ⟨h.tree, fun _ => none⟩

theorem erase_keeps_events (h : History A B M) : h.erase.tree.sequence = h.tree.sequence := rfl

theorem map_keeps_answers (h : History A B M) (f : M → N) :
    (h.map f).tree.evaluate = h.tree.evaluate := rfl

theorem erase_keeps_answers (h : History A B M) :
    h.erase.tree.evaluate = h.tree.evaluate := rfl

/-- Logical compaction. A finite, history-free table realization follows separately. -/
def compact (h : History A B M) := h.tree.evaluate

theorem compact_correct (h : History A B M) :
    h.compact = h.tree.sequence.observe := h.tree.correct

theorem mix (l : History A B M) (r : History B C N) :
    l.compact.comp r.compact = (Tree.node l.tree r.tree).sequence.observe :=
  (Tree.node l.tree r.tree).correct

end History
end Marque
