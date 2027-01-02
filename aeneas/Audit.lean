import Lean
import Proof

open Lean

run_cmd do
  let env ← getEnv
  let moduleOf := fun n => (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let some (.thmInfo thm) := env.find? `refines
    | throwError "Expected a theorem named refines"
  unless moduleOf thm.name == some `Proof do
    throwError "refines must be declared in the proof file"
  let some targets ← IO.getEnv "AENEAS_TARGETS"
    | throwError "Missing AENEAS_TARGETS"
  let used := thm.type.getUsedConstants
  let source := if (env.getModuleIdx? `Extracted.Funs).isSome then `Extracted.Funs else `Extracted
  for target in targets.splitOn "," do
    let n := ("Extracted." ++ target).toName
    unless moduleOf n == some source do
      throwError "Missing extracted target {n}"
    let some (.defnInfo _) := env.find? n
      | throwError "Expected an extracted definition for {n}"
    unless used.contains n do
      throwError "refines omits {n}"
  for ax in ← collectAxioms thm.name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "refines depends on disallowed axiom {ax}"
