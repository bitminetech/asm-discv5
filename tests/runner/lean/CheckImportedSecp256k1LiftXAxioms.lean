import ImportedProofs.Secp256k1LiftX.ARM64.Baseline
import ImportedProofs.Secp256k1LiftX.Arithmetic
import ImportedProofs.Secp256k1LiftX.Curve
import ImportedProofs.Secp256k1LiftX.ARM64.LeafReplay
import ImportedProofs.Secp256k1LiftX.ARM64.Publish
import ImportedProofs.Secp256k1LiftX.ARM64.RejectRange
import ImportedProofs.Secp256k1LiftX.ARM64.RootCheck
import ImportedProofs.Secp256k1LiftX.ARM64.Parity
import ImportedProofs.Secp256k1LiftX.ARM64.LocalStores
import ImportedProofs.Secp256k1LiftX.ARM64.PowerStage
import ImportedProofs.Secp256k1LiftX.ARM64.StartBody
import ImportedProofs.Secp256k1LiftX.ARM64.PowerAdmission
import ImportedProofs.Secp256k1LiftX.ARM64.PublishPath
import ImportedProofs.Secp256k1LiftX.ARM64.RhsPath
import ImportedProofs.Secp256k1LiftX.ARM64.Platform
import ImportedProofs.Secp256k1LiftX.ARM64.PeerTrace
import ImportedProofs.Secp256k1LiftX.ARM64.Determinism
import ImportedProofs.Secp256k1LiftX.ARM64.Requirements
import ImportedProofs.Secp256k1LiftX.ARM64.PublicSquareGate
import ImportedProofs.Secp256k1LiftX.RISCV64.Coordinate
import ImportedProofs.Secp256k1LiftX.X86_64.Tag
import ImportedProofs.Secp256k1LiftX.X86_64.Coordinate
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let expectedModule := `ImportedProofs.Secp256k1LiftX.ARM64.Requirements
  let env ← getEnv
  for (proofName, expectedName, proofModule) in [
    (`Discv5.Imported.Secp256k1LiftX.ARM64.first_return_contract,
      `Discv5.Imported.Secp256k1LiftX.ARM64.firstReturnRequirements,
      `ImportedProofs.Secp256k1LiftX.ARM64.Determinism),
    (`Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.first_return_trace,
      `Discv5.Imported.Secp256k1LiftX.ARM64.publicReturnRequirements,
      `ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn),
    (`Discv5.Imported.Secp256k1LiftX.ARM64.stack_bound,
      `Discv5.Imported.Secp256k1LiftX.ARM64.stackRequirements,
      `ImportedProofs.Secp256k1LiftX.ARM64.StackBound)] do
    let some (.thmInfo proof) := env.find? proofName
      | throwError "Missing theorem {proofName}"
    unless env.getModuleIdxFor? proofName == env.getModuleIdx? proofModule &&
        env.getModuleIdxFor? expectedName == env.getModuleIdx? expectedModule do
      throwError "Unexpected provider for {proofName} or {expectedName}"
    unless ← liftTermElabM (Meta.withTransparency .all (Meta.isDefEq proof.type (mkConst expectedName))) do
      throwError "The theorem {proofName} differs from {expectedName}"
    logInfo m!"TYPE PASS {proofName}"
  let theorems := #[
    `Discv5.Imported.Secp256k1LiftX.choose_y,
    `Discv5.Imported.Secp256k1LiftX.liftable_iff,
    `Discv5.Imported.Secp256k1LiftX.successful_point,
    `Discv5.Imported.Secp256k1LiftX.ARM64.invalid_tag_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.invalid_range_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.multiply_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.addition_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.subtraction_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.publish_effect,
    `Discv5.Imported.Secp256k1LiftX.ARM64.square_gate,
    `Discv5.Imported.Secp256k1LiftX.ARM64.parity_branch,
    `Discv5.Imported.Secp256k1LiftX.ARM64.LocalStore.effect,
    `Discv5.Imported.Secp256k1LiftX.ARM64.Call.field_stage,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_stage,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_child_schedule,
    `Discv5.Imported.Secp256k1LiftX.ARM64.parity_path,
    `Discv5.Imported.Secp256k1LiftX.ARM64.LocalStore.replay,
    `Discv5.Imported.Secp256k1LiftX.ARM64.invalid_range_from_entry,
    `Discv5.Imported.Secp256k1LiftX.ARM64.start_body,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_candidate,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_keeps_wrapper_registers,
    `Discv5.Imported.Secp256k1LiftX.ARM64.power_geometry,
    `Discv5.Imported.Secp256k1LiftX.ARM64.PowerGeometry.loans,
    `Discv5.Imported.Secp256k1LiftX.ARM64.PowerResources.scheduled_candidate,
    `Discv5.Imported.Secp256k1LiftX.ARM64.square_matches_reference,
    `Discv5.Imported.Secp256k1LiftX.ARM64.nonsquare_suffix,
    `Discv5.Imported.Secp256k1LiftX.ARM64.publish_suffix,
    `Discv5.Imported.Secp256k1LiftX.ARM64.PublishedReturn.coordinates,
    `Discv5.Imported.Secp256k1LiftX.ARM64.radicand_path,
    `Discv5.Imported.Secp256k1LiftX.ARM64.rejected_lift,
    `Discv5.Imported.Secp256k1LiftX.ARM64.accepted_lift,
    `Discv5.Imported.Secp256k1LiftX.ARM64.serial_first_return,
    `Discv5.Imported.Secp256k1LiftX.ARM64.scheduled_first_return,
    `Discv5.Imported.Secp256k1LiftX.ARM64.first_return_abi,
    `Discv5.Imported.Secp256k1LiftX.ARM64.peer_independent_trace,
    `Discv5.Imported.Secp256k1LiftX.ARM64.first_return_contract,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.tag_events,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.rejected_tag_schedule,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.rejected_range_schedule,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.checked_events,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.nonsquare_schedule,
    `Discv5.Imported.Secp256k1LiftX.ARM64.WrapperPublic.first_return_trace,
    `Discv5.Imported.Secp256k1LiftX.ARM64.baseline,
    `Discv5.Imported.Secp256k1LiftX.RISCV64.linked_layout,
    `Discv5.Imported.Secp256k1LiftX.RISCV64.tag_code_matches,
    `Discv5.Imported.Secp256k1LiftX.RISCV64.tag_dispatch,
    `Discv5.Imported.Secp256k1LiftX.RISCV64.coordinate_code_matches,
    `Discv5.Imported.Secp256k1LiftX.RISCV64.coordinate_dispatch,
    `Discv5.Imported.Secp256k1LiftX.X86_64.linked_layout,
    `Discv5.Imported.Secp256k1LiftX.X86_64.tag_code_matches,
    `Discv5.Imported.Secp256k1LiftX.X86_64.tag_dispatch,
    `Discv5.Imported.Secp256k1LiftX.X86_64.coordinate_code_matches,
    `Discv5.Imported.Secp256k1LiftX.X86_64.coordinate_dispatch]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in theorems do
    let some (.thmInfo _) := (← getEnv).find? theoremName
      | throwError "Missing theorem {theoremName}"
    let axioms ← collectAxioms theoremName
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {theoremName}: {forbidden}"
    logInfo m!"AXIOMS PASS {theoremName}: {axioms}"
