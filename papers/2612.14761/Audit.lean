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

/- The stronger endpoint conclusion must use the same hypotheses as
the original reduction. Compare the entire parameter list, including
instance arguments, before inspecting any part of the conclusions. -/
open FormalizingStuff.CaldeiraLeggettGravity in
run_cmd do
  let mut oldType := (← getConstInfo ``ADMField.endpoint_reduction).type
  let mut newType := (← getConstInfo ``ADMField.endpoint_langevin).type
  let mut checked : Nat := 0
  while oldType.isForall && newType.isForall do
    unless oldType.bindingDomain! == newType.bindingDomain! &&
      oldType.binderInfo == newType.binderInfo do
      throwError "Different parameter at {oldType.bindingName!}"
    checked := checked + 1
    oldType := oldType.bindingBody!
    newType := newType.bindingBody!
  if oldType.isForall || newType.isForall then throwError "Different parameter counts"
  logInfo m!"All {checked} endpoint parameters and hypotheses match."
