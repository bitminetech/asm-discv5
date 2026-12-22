import ImportedProofs.Secp256k1Sign.StepChangeAccessARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

open Discv5.Step.ARM64 (Entered HandlerFrame unread resume_handler invoke)

variable {p : Parameters} {mode : Step.ARM64.LinkLayout} {origin : Address}
  {c : Step.Command} {buf : OnDatagram.Buffers} {size count : Nat} {caller : State}

variable {P : BitVec 64 → Prop}

theorem StepAccess.resume
    (h : StepAccess p (invoke mode origin c caller) (unread P caller count))
    (entered : Entered mode origin buf c size (invoke mode origin c caller))
    (input : EventData (invoke mode origin c caller).mem.read8 (invoke mode origin c caller).mem.read64 ((invoke mode origin c caller).readReg64 .x1) p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ HandlerFrame P origin c caller (returnedState z.last) count := by
  obtain ⟨z,run,agreement,keep⟩ := h.run input
  refine ⟨z,run,agreement,?_⟩
  exact resume_handler entered run.returns.abi keep

end Discv5.RecordChange.ARM64
