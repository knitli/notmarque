import Lean
import Proof

open Lean

-- Require a theorem about this fresh extraction. A successful import alone
-- would also accept an empty file or a proof about the reference model alone.
run_cmd do
  let env ← getEnv
  let moduleOf := fun n => (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let some (.thmInfo thm) := env.find? `refines
    | throwError "Expected a theorem named refines"
  unless moduleOf thm.name == some `Proof &&
      thm.type.getUsedConstants.any (fun n => moduleOf n == some `Extracted) do
    throwError "The statement of refines must mention the generated code"
  for ax in ← collectAxioms thm.name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "refines depends on disallowed axiom {ax}"
