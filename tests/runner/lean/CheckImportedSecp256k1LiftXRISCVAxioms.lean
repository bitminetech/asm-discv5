import ImportedProofs.Secp256k1LiftX.RISCV64.Baseline
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command
open Discv5.Imported.Secp256k1LiftX.RISCV64

run_cmd do
  let env ← getEnv
  let requirementModule := `ImportedProofs.Secp256k1LiftX.RISCV64.Requirements
  let baselineModule := `ImportedProofs.Secp256k1LiftX.RISCV64.Baseline
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let first := ``firstReturnRequirements
  let publicName := ``publicReturnRequirements
  let stack := ``stackRequirements
  for expected in [first, publicName, stack] do
    unless env.getModuleIdxFor? expected == env.getModuleIdx? requirementModule do
      throwError "Unexpected requirements provider for {expected}"
  let expected := mkApp2 (mkConst ``And) (mkConst first)
    (mkApp2 (mkConst ``And) (mkConst publicName) (mkConst stack))
  for (proofName, moduleName, expectedType) in [
    (``baseline, baselineModule, expected),
    (``native_public_return, `ImportedProofs.Secp256k1LiftX.RISCV64.NativePublic, mkConst publicName),
    (``native_stack, `ImportedProofs.Secp256k1LiftX.RISCV64.NativeStack, mkConst stack)] do
    let some (.thmInfo proof) := env.find? proofName
      | throwError "Missing theorem {proofName}"
    unless env.getModuleIdxFor? proofName == env.getModuleIdx? moduleName do
      throwError "Unexpected theorem provider for {proofName}"
    unless ← liftTermElabM (Meta.withTransparency .all (Meta.isDefEq proof.type expectedType)) do
      throwError "Unexpected theorem type for {proofName}"
    logInfo m!"TYPE PASS {proofName}"
    let axioms ← collectAxioms proofName
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {proofName}: {forbidden}"
    logInfo m!"AXIOMS PASS {proofName}: {axioms}"
