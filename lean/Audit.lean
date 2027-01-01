import Lean
import Marque

/-!
Build with lake first, then run `lake env lean Audit.lean`. Inspect every
declaration from a Marque module (including generated and private constants).
Reject dependencies outside Lean's three usual foundational axioms.
-/
open Lean

run_cmd do
  let env ← getEnv
  -- A new proof file must be reachable through the same root as kernel replay.
  for path in ← System.FilePath.walkDir "Marque" do
    if path.extension != some "lean" then continue
    let mod := (String.intercalate "." (path.withExtension "").components).toName
    unless env.header.moduleNames.contains mod do
      throwError "{path} is outside the Marque import graph"
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut seen : NameSet := {}
  for (n, info) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`Marque).isPrefixOf modName do continue
    checked := checked + 1
    if let .thmInfo _ := info then theorems := theorems + 1
    let deps ← collectAxioms n
    for dep in deps do
      unless allowed.contains dep do
        throwError "{n} depends on disallowed axiom {dep}"
      seen := seen.insert dep
  if theorems == 0 then throwError "No proof declarations found"
  logInfo m!"Checked {checked} declarations ({theorems} theorem declarations including generated ones). Allowed dependencies found: {seen.toList}"

-- Keep the public laws in scope, even if their source files are reorganized.
open Marque

section
variable {u : Type} {a b c d : Version u}

example (p : Summary a b) (q : Summary b c) (r : Summary c d) :
    (p.comp q).comp r = p.comp (q.comp r) := Summary.assoc p q r

example (t : Tree a b) :
    let s := (materialize t).read
    s = t.sequence.observe ∧ Covered s ∧ Isolated s ∧ OrderedCuts s.fwd ∧ OrderedCuts s.rev :=
  contract t

example (t : Realized a b) : project (canonical t) = t := right_inverse t

example (t : Realized a b) (x : Tree a b) (h : materialize x = t.val) :
    Synthesis.weight (canonical t) ≤ Synthesis.weight x := minimum t x h

example (x y : Tree a b) : normalize x = normalize y ↔ x.evaluate = y.evaluate :=
  normalize_iff x y

end
