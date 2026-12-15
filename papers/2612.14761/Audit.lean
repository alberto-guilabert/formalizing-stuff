import Lean.Util.CollectAxioms
import FormalizingStuff

/- Run after building, with `lake env lean papers/2612.14761/Audit.lean`.
Check the transitive axiom set of declarations in each project module,
including internal helpers. This complements kernel replay. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`FormalizingStuff.CaldeiraLeggettGravity).isPrefixOf modName do continue
    modules := modules + 1
    for name in env.header.moduleData[i]!.constNames do
      let deps ← collectAxioms name
      for ax in deps do
        unless allowed.contains ax do
          throwError "Unexpected dependency {ax} in {name}"
      checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked axiom dependencies of {checked} declarations in {modules} modules."
