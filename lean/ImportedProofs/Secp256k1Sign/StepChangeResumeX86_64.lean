import ImportedProofs.Secp256k1Sign.StepChangeAccessX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open X86
open Crypto.X86_64 (byteView)
open Discv5.IDSign.X86_64 (decodeChunk)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

open Discv5.Step.X86_64 (Entered HandlerFrame unread resume_handler invoke)

variable {p : Parameters} {mode : Step.X86_64.LinkLayout} {origin : Address}
  {c : Step.Command} {buf : OnDatagram.Buffers} {size count : Nat} {caller : Cpu}

variable {P : BitVec 64 → Prop}

theorem StepAccess.resume
    (h : StepAccess p (invoke mode origin c caller) (unread P caller count))
    (entered : Entered mode origin buf c size (invoke mode origin c caller))
    (off : ∀ q, unread P caller count q → ∀ k < 8, q ≠ caller.regs.rsp-8 + BitVec.ofNat 64 k)
    (input : EventData (invoke mode origin c caller).mem.read ((invoke mode origin c caller).mem.readSize .q) (invoke mode origin c caller).regs.rsi p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ HandlerFrame P origin c caller (returnedState z.last) count := by
  obtain ⟨z,run,agreement,keep⟩ := h.run input
  refine ⟨z,run,agreement,?_⟩
  exact resume_handler entered run.returns.abi off keep

end Discv5.RecordChange.X86_64
