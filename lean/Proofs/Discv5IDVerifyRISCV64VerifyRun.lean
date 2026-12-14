import Proofs.Discv5IDVerifyRISCV64VerifiedTail
import Proofs.Discv5IDVerifyRISCV64EnterChild
import Proofs.Discv5IDVerifyRISCV64LinkedGeometry
import Proofs.Discv5IDVerifyRISCV64FirstReturn

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform PeerLocalPath
  SamePermission WrapperFetchPermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1Verify.RISCV64 (CallableEntry CurveConstants UserResult acceptedBound
  destination fetchRegion)
open Discv5.Imported

private theorem verify_entry_mem (linked : LinkLayout) (base : Addr) (s : CPU) :
    (verifierEntry linked base s).mem = s.mem := by
  simp only [verifierEntry, Edge.entryState, CPU.put]

attribute [local irreducible] Edge.prepare verifierEntry linkedAddress

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem verify_from_parent (linked : LinkLayout)
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {input : Input}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (sys : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 Edge.verify.setupOffset)
    (code : ∀ site ∈ Edge.verify.site linked :: Edge.verify.arguments linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 site.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := addr } ∧
        instructionBits s.mem addr = site.encoding.fetchResult)
    (loaded : CallableEntry (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s)))
    (curve : CurveConstants (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s)))
    (physicalScope : ∀ a, (Discv5.Imported.Secp256k1Verify.RISCV64.scope
      (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s))).protected a → layout.observed a)
    (executable : ∀ r,
      let region := fetchRegion (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s)).pc r
      initial.mem.canExec region.base region.bytes = true)
    (same : Secp256k1Verify.reference (Secp256k1Verify.RISCV64.nativeInput
      (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s))) = reference input)
    (argumentPeers : List (Option (PeerWrite layout ordinary)))
    (ticks : argumentPeers.length = (Edge.verify.arguments linked).length)
    (callPeer : Option (PeerWrite layout ordinary))
    (env : Nat → Option (PeerWrite layout ordinary))
    (tailGrants : ∀ returned, UserResult (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s)) returned →
      SamePermission initial returned →
      (∀ a, layout.observed a →
        let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare s)
        ¬(Secp256k1Verify.RISCV64.stack child).Contains a → ¬(destination child).Contains a → returned.mem.cells a = s.mem.cells a) →
      FetchForBlock returned (statusSites linked (decide (returned.reg 10 = 0))) ∧
        FetchForBlock (statusExit returned) (exitSuffix linked))
    (tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary)))
    (tailTicks : ∀ count returned, (tailPeers count returned).length = (TailBlock linked returned).length) :
    let base := linkedAddress linked
    let entry := verifierEntry linked base (Edge.verify.prepare s)
    ∃ ready child returned middle events instructions final,
      ScheduledLocal layout ordinary linked base m argumentPeers (Edge.verify.arguments linked)
        (wrapperObservations s (Edge.verify.arguments linked)) ready ∧
      PeerLocalPath layout ordinary ready [callPeer] [(Edge.verify.site linked).instr] child ∧
      UserPeerTrace layout ordinary child ((List.range events.length).map env) events instructions middle ∧
      Discv5.Reseed.RISCV64.NativeEffects ready child ∧
      VerifierReplayContext layout ordinary entered child initial entry ∧
      VirtualState layout middle returned ∧
      events.length ≤ acceptedBound ∧
      (∀ a ∈ Edge.verify.fetches linked base, a.Within layout.observed) ∧
      VerifierObserved layout events ∧
      (∀ step ∈ events, ∀ width, Access.fetch (entry.reg 1) width ∉ step) ∧
      ScheduledLocal layout ordinary linked base middle (tailPeers events.length returned) (TailBlock linked returned)
        (wrapperObservations returned (TailBlock linked returned)) final ∧
      VirtualState layout final (exitState (statusExit returned)) ∧ SystemRegistersAgree entered final ∧
      RAMFrame ordinary entered final ∧ UserResult entry returned ∧ Returned (statusExit returned) (exitState (statusExit returned)) ∧
      (exitState (statusExit returned)).reg 10 = BitVec.ofNat 64 (status (reference input)) ∧
      (match reference input with
      | .invalidKey => ∀ p, (destination entry).Contains p →
          (exitState (statusExit returned)).mem.read8 p = s.mem.read8 p
      | .checked valid =>
          (exitState (statusExit returned)).mem.read64 (entry.reg 13) = if valid then 1#64 else 0#64) ∧
      (∀ p, layout.observed p → ¬(Secp256k1Verify.RISCV64.stack entry).Contains p → ¬(destination entry).Contains p →
        (exitState (statusExit returned)).mem.read8 p = s.mem.read8 p) := by
  let base := linkedAddress linked
  let entry := verifierEntry linked base (Edge.verify.prepare s)
  obtain ⟨ready, child, setup, call, projected, stable, frame, branchEffects, branchSeen⟩ :=
    Edge.verify.enter_child linked base platform view sys rights ram pc code (linked_call_alignment .verify linked)
      argumentPeers ticks callPeer
  have enteredCPU : entry = Edge.verify.entryState linked base (Edge.verify.prepare s) := by
    change verifierEntry linked base (Edge.verify.prepare s) = _
    rw [verifierEntry]
  rw [← enteredCPU] at projected
  have original := (verify_entry_mem linked base (Edge.verify.prepare s)).trans (Edge.verify.arguments_effect s).2.2
  have permitted : SamePermission initial entry :=
    fun a => (rights a).trans (congrArg (fun mem => mem.perm a) original).symm
  have parentPC := Edge.verify.prepared_pc linked base s pc
  have verifyOffset : BitVec.ofNat 64 (Edge.verify.site linked).offset = 0x70#64 := by
    cases linked <;> rfl
  rw [verifyOffset] at parentPC
  have grantTail (returned : CPU) (result : UserResult entry returned)
      (samePerm : SamePermission initial returned)
      (frame : ∀ a, layout.observed a → ¬(Secp256k1Verify.RISCV64.stack entry).Contains a → ¬(destination entry).Contains a →
        returned.mem.cells a = entry.mem.cells a) :
      FetchForBlock returned (statusSites linked (decide (returned.reg 10 = 0))) ∧
        FetchForBlock (statusExit returned) (exitSuffix linked) :=
    tailGrants returned result samePerm fun a h offStack offOut =>
      (frame a h offStack offOut).trans (congrArg (fun mem => mem.cells a) original)
  obtain ⟨returned, middle, events, instructions, final, trace, middleView, bound, observed, first, suffix, resultView, resultSys,
    resultRAM, verifierResult, abi, status, answer, retained⟩ :=
    verified_tail parentPC loaded curve physicalScope executable same platform projected (sys.trans stable) permitted
      (ram.trans frame) env grantTail tailPeers tailTicks
  have context : VerifierReplayContext layout ordinary entered child initial entry :=
    ⟨loaded, curve, executable, platform, projected, sys.trans stable, permitted, ram.trans frame, physicalScope⟩
  refine ⟨ready, child, returned, middle, events, instructions, final, setup, call, trace, (Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans branchEffects, context, middleView, bound, branchSeen, observed, first, suffix,
    resultView, sys.trans (stable.trans resultSys), ram.trans (frame.trans resultRAM), verifierResult, abi, status, ?_, ?_⟩
  · cases result : reference input with
    | invalidKey =>
      rw [result] at answer
      intro p inside
      exact (answer p inside).trans (congrArg (fun mem => mem.read8 p) original)
    | checked _ =>
      rw [result] at answer
      exact answer
  · intro p seen offStack offOutput
    exact (retained p seen offStack offOutput).trans (congrArg (fun mem => mem.read8 p) original)

end Discv5.IDVerify.RISCV64
