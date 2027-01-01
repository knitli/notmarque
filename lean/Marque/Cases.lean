import Marque.Spans
import Marque.Metadata

/-!
# Concrete counterexamples and regression checks
Tests use lengths in ordinary units. The short adapters encode the positive
widths expected by Run. Theorems use kernel reduction or explicit witnesses.
The #guard commands exercise the separately proved executable tables.
-/
namespace Marque
namespace Cases

inductive Byte
abbrev v (k n : Nat) : Version Byte := ⟨k,n⟩

def keep (length : Nat) (_h : 0 < length := by decide) := Run.keep (length-1)
def ins (length : Nat) (_h : 0 < length := by decide) := Run.insert (length-1)
def del (length : Nat) (_h : 0 < length := by decide) := Run.delete (length-1)
def rep (m n : Nat) (d : Derivation := .unknown)
    (_hm : 0 < m := by decide) (_hn : 0 < n := by decide) := Run.replace (m-1) (n-1) d

def event (k : Nat) (r : Run) (tail : List Run := []) : Event := ⟨k,none,r,tail⟩

/-- ab → b → xb → Z -/
def p : Step (v 0 2) (v 1 1) := ⟨0,[event 0 (del 1),event 1 (keep 1)],rfl,rfl⟩
def q : Step (v 1 1) (v 2 2) := ⟨1,[event 0 (ins 1),event 1 (keep 1)],rfl,rfl⟩
def r : Step (v 2 2) (v 3 1) := ⟨2,[event 0 (rep 2 1)],rfl,rfl⟩

def left := Tree.node (.node (.leaf p) (.leaf q)) (.leaf r)
def right := Tree.node (.leaf p) (.node (.leaf q) (.leaf r))

theorem both_orders : left.evaluate = right.evaluate :=
  Tree.rotation_all (.leaf p) (.leaf q) (.leaf r)

theorem deleted_a (e : Label) : ¬ left.evaluate.links ⟨0,Nat.zero_lt_succ _⟩ ⟨0,Nat.zero_lt_succ _⟩ e :=
  Paths.terminated r.read.links
    (Paths.terminated q.read.links (fun y l => show ¬ p.read.links ⟨0,Nat.zero_lt_succ _⟩ y l from by
      simp [p,Step.read,Step.runs,Event.runs,event,del,links,Run.links,Run.new,Run.old,Run.flip])) ⟨0,Nat.zero_lt_succ _⟩ e

/-- Strip bounded indices only for the human-readable expected fixtures. -/
def coords {m n : Nat} (l : List (Fin m × Fin n)) := l.map fun (x,y) => (x.val,y.val)
def pairs {m n : Nat} (l : List (Fin m × Fin n × Label)) :=
  l.map fun (x,y,e) => (x.val,y.val,e)
def sides {n : Nat} (l : List (Fin n × Label)) := l.map fun (x,e) => (x.val,e)

def uncertain : Label := ⟨.opaque,.unknown⟩

#guard coords (materialize left).fwd == [(0,0),(0,1),(1,0),(1,1),(2,1)]
#guard coords (materialize right).rev == [(0,0),(0,1),(1,2)]
#guard pairs (materialize left).links == [(1,0,uncertain)]
#guard sides (materialize right).born == [(0,uncertain)]
#guard sides (materialize right).lost == [(0,Label.one)]

/-- ab → aXY → ZY. The last output cannot originate at a. -/
def expand : Step (v 10 2) (v 11 3) := ⟨10,[event 0 (keep 1) [rep 1 2]],rfl,rfl⟩
def combine : Step (v 11 3) (v 12 2) := ⟨11,[event 0 (rep 2 1) [keep 1]],rfl,rfl⟩
def overlap := Tree.node (.leaf expand) (.leaf combine)
#guard pairs (materialize overlap).links ==
  [(0,0,uncertain),(1,0,uncertain),(1,1,uncertain)]

/-- Contraction then expansion. The middle cut reaches only the two ends. -/
def contract : Step (v 20 2) (v 21 1) := ⟨20,[event 0 (rep 2 1)],rfl,rfl⟩
def grow : Step (v 21 1) (v 22 3) := ⟨21,[event 0 (rep 1 3)],rfl,rfl⟩
def hole := Tree.node (.leaf contract) (.leaf grow)
#guard coords (materialize hole).fwd == [(0,0),(1,0),(1,3),(2,3)]

/-- Discarded text does not reappear when a later insertion uses its old cut. -/
def put : Step (v 31 0) (v 32 1) := ⟨31,[event 0 (ins 1)],rfl,rfl⟩
def take : Step (v 30 1) (v 31 0) := ⟨30,[event 0 (del 1)],rfl,rfl⟩
def again : Step (v 32 1) (v 33 0) := ⟨32,[event 0 (del 1)],rfl,rfl⟩
def fromScratch := Tree.node (.leaf take) (.leaf put)
def temporary := Tree.node (.leaf put) (.leaf again)
#guard (materialize fromScratch).links.isEmpty
#guard sides (materialize fromScratch).lost == [(0,Label.one)]
#guard sides (materialize fromScratch).born == [(0,Label.one)]
#guard (materialize temporary).links.isEmpty
#guard (materialize temporary).born.isEmpty && (materialize temporary).lost.isEmpty
#guard coords (materialize temporary).fwd == [(0,0)]

theorem two_steps_remain :
    temporary.sequence = .cons put (.cons again (.nil _)) := rfl

/-- An opaque expansion followed by partial deletion has two outcomes. -/
def splitWord : Step (v 40 1) (v 41 2) := ⟨40,[event 0 (rep 1 2)],rfl,rfl⟩
def dropOne : Step (v 41 2) (v 42 1) := ⟨41,[event 0 (del 1) [keep 1]],rfl,rfl⟩
def partialLoss := Tree.node (.leaf splitWord) (.leaf dropOne)
#guard pairs (materialize partialLoss).links == [(0,0,uncertain)]
#guard sides (materialize partialLoss).lost == [(0,uncertain)]

/-- The same logical action can have structured fine correspondence. -/
def structured : Step (v 50 3) (v 51 3) :=
  ⟨50,[⟨17,some .known,keep 1,[.aligned 0 .absent,rep 1 1 .known]⟩],rfl,rfl⟩
#guard pairs (materialize (.leaf structured)).links ==
  [(0,0,Label.one),(1,1,⟨.aligned,.absent⟩),(2,2,⟨.opaque,.known⟩)]

/-- UTF-8 ofﬁ- plus LF plus ce → offi- plus LF plus ce → office. -/
def nfkc : Step (v 60 9) (v 61 8) :=
  ⟨60,[event 0 (keep 2) [rep 3 2 .known, keep 4]],rfl,rfl⟩
def unwrap : Step (v 61 8) (v 62 6) :=
  ⟨61,[event 0 (keep 4) [del 2,keep 2]],rfl,rfl⟩
def office := Tree.node (.leaf nfkc) (.leaf unwrap)

#guard ((pairs (materialize office).links).filter (fun (_,j,_) => 3 ≤ j)) ==
  [(2,3,⟨.opaque,.known⟩),(3,3,⟨.opaque,.known⟩),(4,3,⟨.opaque,.known⟩),
    (7,4,Label.one),(8,5,Label.one)]
#guard ((coords (materialize office).rev).filter (fun (i,_) => i == 4)) == [(4,5),(4,7)]

/-- Three distinct routes through a shared block. No opaque assertion can
be used to certify a particular unit's derivation. -/
def fanOut : Step (v 70 1) (v 71 3) :=
  ⟨70,[event 0 (rep 1 3 .known)],rfl,rfl⟩
def separate : Step (v 71 3) (v 72 3) :=
  ⟨71,[event 0 (.aligned 0 .known),event 1 (.aligned 0 .unknown),
       event 2 (.aligned 0 .absent)],rfl,rfl⟩
def fanIn : Step (v 72 3) (v 73 1) :=
  ⟨72,[event 0 (rep 3 1 .known)],rfl,rfl⟩
def mixed := Tree.node (.leaf fanOut) (.node (.leaf separate) (.leaf fanIn))
def routes := (materialize mixed).labels ⟨0,by decide⟩ ⟨0,by decide⟩
#guard routes == [⟨.opaque,.known⟩, ⟨.opaque,.unknown⟩, ⟨.opaque,.absent⟩]
#guard report routes == some .unknown
#guard report [] == none
#guard report [⟨.aligned,.absent⟩] == some .absent
#guard report [⟨.opaque,.known⟩,⟨.aligned,.unknown⟩] == some .unknown
#guard report [⟨.aligned,.known⟩] == some .known
#guard finishInsert [0,1,0,1] == finishInsert [2]

/-- A payload need not implement equality or serialization. -/
def custom : History (v 0 2) (v 3 1) (Nat → Nat) := ⟨left, fun _ => some Nat.succ⟩
theorem payload_free : custom.erase.compact = custom.compact := rfl

/-- Buffer boundaries, edit boundaries and endpoints. -/
def empty : Tree (v 80 0) (v 80 0) := .empty _
def edges : Step (v 81 1) (v 82 4) :=
  ⟨81,[event 0 (ins 1), event 1 (keep 1), event 2 (ins 2)],rfl,rfl⟩
def single : Step (v 83 2) (v 84 2) := ⟨83,[event 0 (rep 2 2)],rfl,rfl⟩
def two : Step (v 83 2) (v 84 2) := ⟨83,[event 0 (rep 1 1) [rep 1 1]],rfl,rfl⟩
def middle : Step (v 85 2) (v 86 4) :=
  ⟨85,[event 0 (keep 1) [ins 2,keep 1]],rfl,rfl⟩
def removeMiddle : Step (v 86 4) (v 87 2) :=
  ⟨86,[event 0 (keep 1) [del 2,keep 1]],rfl,rfl⟩
def changeAll : Step (v 90 2) (v 91 3) := ⟨90,[event 0 (rep 2 3)],rfl,rfl⟩
def deleteAll : Step (v 91 3) (v 92 0) := ⟨91,[event 0 (del 3)],rfl,rfl⟩

#guard coords (materialize empty).fwd == [(0,0)]
#guard coords (materialize (.leaf edges)).fwd == [(0,0),(0,1),(1,2),(1,4)]
#guard coords (materialize (.leaf single)).fwd == [(0,0),(1,0),(1,1),(1,2),(2,2)]
#guard coords (materialize (.leaf two)).fwd == [(0,0),(1,1),(2,2)]
#guard coords (materialize (.leaf middle)).fwd == [(0,0),(1,1),(1,3),(2,4)]
#guard coords (materialize (.leaf removeMiddle)).rev == [(0,0),(1,1),(1,3),(2,4)]
#guard coords (materialize (.leaf removeMiddle)).fwd == [(0,0),(1,1),(2,1),(3,1),(4,2)]
#guard coords (materialize (.node (.leaf changeAll) (.leaf deleteAll))).fwd ==
  [(0,0),(1,0),(2,0)]

/-- Same key, two different values. A third table cannot hide the conflict. -/
def key : EventRef := ⟨11, 7⟩
def payload (x : Nat) : Payloads Nat := fun k => if k = key then some x else none

theorem cannot_hide (q : Payloads Nat) :
    ¬(Payloads.Agree (payload 5) q ∧ Payloads.Agree (Payloads.overlay (payload 5) q) (payload 6)) :=
  fun ok => Payloads.conflicts (k := key) (a := 5) (b := 6)
    (p := payload 5) (q := payload 6) (by decide) (by decide) (by decide)
    ((Payloads.left_domain _ _ _).mp ok).2.1

#guard left.sequence.refs == [⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩]
#guard right.sequence.refs == left.sequence.refs
#guard temporary.sequence.refs == [⟨31,0⟩,⟨32,0⟩]
#guard (Tree.leaf structured).sequence.refs == [⟨50,17⟩]

end Cases
end Marque
