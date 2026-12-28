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

/- The field-equation route replaces only the two background inputs
and adds criticality and the background constraint values. Check the
shared assumptions and the entire remaining conclusion syntactically. -/
open FormalizingStuff.CaldeiraLeggettGravity in
run_cmd do
  let mut oldType := (← getConstInfo ``ADMField.langevin_of_background).type
  let mut newType := (← getConstInfo ``ADMField.langevin_of_translation_covariance).type
  let mut checked : Nat := 0
  let mut replaced := false
  while oldType.isForall && newType.isForall do
    if oldType.bindingName! == `sol then
      for n in [`sol, `translations] do
        unless oldType.isForall && oldType.bindingName! == n do
          throwError "Expected background parameter {n}"
        oldType := oldType.bindingBody!
      for n in [`p6, `L, `cov] do
        unless newType.isForall && newType.bindingName! == n do
          throwError "Expected translation parameter {n}"
        newType := newType.bindingBody!
      -- The third new binder shifts references to all earlier parameters.
      oldType := oldType.liftLooseBVars 2 1
      replaced := true
    else
      unless oldType.bindingDomain! == newType.bindingDomain! &&
        oldType.binderInfo == newType.binderInfo do
        throwError "Different shared parameter at {oldType.bindingName!}"
      checked := checked + 1
      oldType := oldType.bindingBody!
      newType := newType.bindingBody!
  unless replaced && !oldType.isForall && !newType.isForall do
    throwError "Unexpected translation parameter list"
  unless newType.isAppOfArity ``And 2 && newType.appArg!.isAppOfArity ``And 2 &&
      newType.appArg!.appArg! == oldType do
    throwError "The translation route changed the background Langevin conclusions"
  logInfo m!"All {checked} shared parameters and the background Langevin conclusions match."

/- Check that the fixed-cylinder theorem has no direct input of the
intermediate canonical or translation results or of an ambient motion. -/
open FormalizingStuff.CaldeiraLeggettGravity in
open FormalizingStuff.CaldeiraLeggettGravity.ADMField in
run_cmd do
  let mut ty := (← getConstInfo ``homogeneous_of_fixed_cylinder).type
  let excluded := [``TranslationLift, ``TranslationCovariance, ``LocalTranslatedBackground,
    ``RigidGenerator, ``CanonicalSolution, ``RelativeInvariance, ``ADMComparison,
    ``spinBlock, ``AmbientMotion, ``SpinLangevin, ``HomogeneousLaws]
  while ty.isForall do
    for name in excluded do
      if (ty.bindingDomain!.find? (·.isConstOf name)).isSome then
        throwError "Unexpected input {name} at {ty.bindingName!}"
    ty := ty.bindingBody!
  unless ty.isAppOf ``HomogeneousLaws do
    throwError "Expected the full homogeneous conclusions"
  logInfo "Checked the fixed-cylinder theorem's direct inputs and conclusion."
