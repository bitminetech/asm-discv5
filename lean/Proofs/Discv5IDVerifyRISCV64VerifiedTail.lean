import Proofs.Discv5IDVerifyRISCV64VerifyReplay
import Proofs.Discv5IDVerifyRISCV64TailRun

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1Verify.RISCV64 (CallableEntry CurveConstants UserResult acceptedBound
  stack destination fetchRegion)
open Discv5.Imported

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem verified_tail {linked : LinkLayout} {base : Addr} {initial parent : CPU}
    {m entered : RegisterMachine} {layout : TranslatedMemory} {ordinary : Addr → Prop} {input : Input}
    (pc : parent.pc = base + 0x70#64)
    (loaded : CallableEntry (verifierEntry linked base parent))
    (curve : CurveConstants (verifierEntry linked base parent))
    (physicalScope : ∀ a, (Discv5.Imported.Secp256k1Verify.RISCV64.scope
      (verifierEntry linked base parent)).protected a → layout.observed a)
    (executable : ∀ r, let region := fetchRegion (verifierEntry linked base parent).pc r
      initial.mem.canExec region.base region.bytes = true)
    (same : Secp256k1Verify.reference
      (Secp256k1Verify.RISCV64.nativeInput (verifierEntry linked base parent)) = reference input)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m (verifierEntry linked base parent))
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial (verifierEntry linked base parent))
    (metadata : RAMFrame ordinary entered m) (env : Nat → Option (PeerWrite layout ordinary))
    (tailGrants : ∀ returned, UserResult (verifierEntry linked base parent) returned →
      SamePermission initial returned →
      (∀ a, layout.observed a → ¬(stack (verifierEntry linked base parent)).Contains a →
        ¬(destination (verifierEntry linked base parent)).Contains a →
        returned.mem.cells a = (verifierEntry linked base parent).mem.cells a) →
      FetchForBlock returned (statusSites linked (decide (returned.reg 10 = 0))) ∧
        FetchForBlock (statusExit returned) (exitSuffix linked))
    (tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary)))
    (tailTicks : ∀ count returned, (tailPeers count returned).length = (TailBlock linked returned).length) :
    let child := verifierEntry linked base parent
    ∃ returned middle events instructions final,
      UserPeerTrace layout ordinary m ((List.range events.length).map env) events instructions middle ∧
      VirtualState layout middle returned ∧
      events.length ≤ acceptedBound ∧ VerifierObserved layout events ∧
      (∀ step ∈ events, ∀ width, Access.fetch (child.reg 1) width ∉ step) ∧
      ScheduledLocal layout ordinary linked base middle (tailPeers events.length returned) (TailBlock linked returned)
        (wrapperObservations returned (TailBlock linked returned)) final ∧
      VirtualState layout final (exitState (statusExit returned)) ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ UserResult child returned ∧ Returned (statusExit returned) (exitState (statusExit returned)) ∧
      (exitState (statusExit returned)).reg 10 = BitVec.ofNat 64 (status (reference input)) ∧
      (match reference input with
      | .invalidKey => ∀ p, (destination child).Contains p →
          (exitState (statusExit returned)).mem.read8 p = child.mem.read8 p
      | .checked valid =>
          (exitState (statusExit returned)).mem.read64 (child.reg 13) = if valid then 1#64 else 0#64) ∧
      (∀ p, layout.observed p → ¬(stack child).Contains p → ¬(destination child).Contains p →
        (exitState (statusExit returned)).mem.read8 p = child.mem.read8 p) := by
  obtain ⟨returned, middle, events, instructions, trace, intermediate, stable, frame, permissions,
    result, bound, observed, firstReturn, preserved⟩ :=
      verifier_replay_in_caller_view loaded curve physicalScope executable platform view system rights metadata env
  have resume : (verifierEntry linked base parent).reg 1 = base + 0x74#64 := by
    change (parent.put 1 (parent.advance 4).pc).reg 1 = _
    simp [CPU.put, CPU.reg, CPU.advance, pc, BitVec.add_assoc]
  obtain ⟨statusGrants, exitGrants⟩ := tailGrants returned result permissions preserved
  obtain ⟨final, suffix, projected, stableSuffix, frameSuffix, returnedSuffix⟩ :=
    tail_run platform intermediate (system.trans stable) permissions (metadata.trans frame)
      (result.result.pc.trans resume) statusGrants exitGrants (tailPeers events.length returned) (tailTicks events.length returned)
  obtain ⟨status, answer⟩ := tail_reference same result
  refine ⟨returned, middle, events, instructions, final, trace, intermediate, bound, observed, firstReturn,
    suffix, projected, stable.trans stableSuffix, frame.trans frameSuffix, result, returnedSuffix, status, answer, ?_⟩
  intro p observed offStack offOutput
  have unchanged : (statusExit returned).mem = returned.mem := by rw [status_effect]
  rw [returnedSuffix.memory, unchanged]
  exact read8_of_cell p (preserved p observed offStack offOutput)

end Discv5.IDVerify.RISCV64
