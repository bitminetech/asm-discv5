import ImportedProofs.Secp256k1Sign.StepChangeHostRISCV64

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

structure StepAccess (p : Parameters) (runtime : Runtime p.layout p.copy.ordinary) (W : Address → Prop) where
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr runtime.initial).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  entry : Admitted runtime
  resources : ∀ m, Running runtime m (saveCall runtime.initial) →
    ∃ live keep, ∃ h : StepHost p.link runtime p.bucket m p.input p.request secret scalar live keep
      p.buffer p.actual p.capacity p.used, ∀ data q, W q → StepByte (h.ticket data) q

variable {p : Parameters} {runtime : Runtime p.layout p.copy.ordinary} {W : Address → Prop}

def StepAccess.invocation (h : StepAccess p runtime W)
    (input : EventData runtime.initial.mem.read8 runtime.initial.mem.read64 (runtime.initial.reg 11) p.request) :
    Invocation p := by
  refine ⟨runtime,h.secret,h.scalar,h.nonzero,h.aligned,h.extent,h.cursor,h.entry,?_⟩
  intro m run
  obtain ⟨live,keep,host,_⟩ := h.resources m run
  exact ⟨live,keep,⟨host.ticket input⟩,host.loans input⟩

theorem StepAccess.run (h : StepAccess p runtime W)
    (input : EventData runtime.initial.mem.read8 runtime.initial.mem.read64 (runtime.initial.reg 11) p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ ∀ q, W q →
      (returnedState z.last).mem.read8 q = runtime.initial.mem.read8 q := by
  let a := h.invocation input
  obtain ⟨m,enter⟩ := h.entry.enter
  obtain ⟨live,keep,host,loan⟩ := h.resources m enter.1
  let ticket := host.ticket input
  have assets := host.loans input
  obtain ⟨same,_,release⟩ := Public.refl a
  obtain ⟨f,_,v,_,states,_,calls,run,_⟩ :=
    ticket.transactions ticket same release enter enter assets assets
  let z : ResultState := ⟨v,f,states,calls⟩
  have execution : Ran a z := ⟨m,live,keep,ticket,assets,run⟩
  exact ⟨z,execution,(Execution.result execution).1.receipt.effect,
    fun q hq => run.step_frame (loan input q hq)⟩

end Discv5.RecordChange.RISCV64
