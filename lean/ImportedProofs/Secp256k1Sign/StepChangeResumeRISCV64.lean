import ImportedProofs.Secp256k1Sign.StepChangeAccessRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

open Discv5.Step.RISCV64 (Entered HandlerFrame unread resume_handler invoke)

variable {p : Parameters} {mode : Step.RISCV64.LinkLayout} {origin : Address}
  {c : Step.Command} {buf : OnDatagram.Buffers} {size count : Nat} {caller : CPU}
  {runtime : Runtime p.layout p.copy.ordinary}

variable {P : BitVec 64 → Prop}

theorem StepAccess.resume
    (h : StepAccess p runtime (unread P caller count))
    (entered : Step.RISCV64.Entered mode origin buf c size (invoke mode origin c caller))
    (start : runtime.initial = (invoke mode origin c caller))
    (input : EventData runtime.initial.mem.read8 runtime.initial.mem.read64 (runtime.initial.reg 11) p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ HandlerFrame P origin c caller (returnedState z.last) count := by
  obtain ⟨z,run,agreement,keep⟩ := h.run input
  refine ⟨z,run,agreement,?_⟩
  have ret : WrapperReturnABI runtime.initial (returnedState z.last) := run.returns.1.abi
  rw [start] at ret keep
  exact resume_handler entered ret keep

end Discv5.RecordChange.RISCV64
