import ImportedProofs.Secp256k1Sign.StepChangeServiceRISCV64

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

structure LoopCall (p : Parameters) (W : Address → Prop) where
  runtime : Runtime p.layout p.copy.ordinary
  access : StepAccess p runtime W
  data : EventData runtime.initial.mem.read8 runtime.initial.mem.read64 (runtime.initial.reg 11) p.request

variable {p : Parameters} {W V : Address → Prop}

def LoopCall.call (h : LoopCall p W) : Invocation p := h.access.invocation h.data

theorem LoopCall.pair (h : LoopCall p W) (k : LoopCall p V) (pub : Public h.call k.call) :
    ∃ u v, Ran h.call u ∧ Ran k.call v ∧ trace h.call u = trace k.call v ∧
      Agrees h.call u ∧ Agrees k.call v ∧ SameOutput h.call k.call u v ∧
      (∀ q, W q → (returnedState u.last).mem.read8 q = h.call.cpu.mem.read8 q) ∧
      (∀ q, V q → (returnedState v.last).mem.read8 q = k.call.cpu.mem.read8 q) := by
  obtain ⟨same,back,release⟩ := pub
  obtain ⟨m,enter⟩ := h.access.entry.enter
  obtain ⟨n,enter'⟩ := k.access.entry.enter
  obtain ⟨live,keep,host,loan⟩ := h.access.resources m enter.1
  obtain ⟨live',keep',host',loan'⟩ := k.access.resources n enter'.1
  obtain ⟨f,g,u,v,first,second,calls,left,right⟩ :=
    (host.ticket h.data).transactions (host'.ticket k.data) same release enter enter'
      (host.loans h.data) (host'.loans k.data)
  have a : Ran h.call ⟨u,f,first,calls⟩ := ⟨m,live,keep,host.ticket h.data,host.loans h.data,left⟩
  have b : Ran k.call ⟨v,g,second,calls⟩ := ⟨n,live',keep',host'.ticket k.data,host'.loans k.data,right⟩
  obtain ⟨r,one⟩ := Execution.result a
  obtain ⟨s,two⟩ := Execution.result b
  obtain ⟨seen,output⟩ := r.receipt.public s.receipt same back one two release
  refine ⟨_,_,a,b,?_,r.receipt.effect,s.receipt.effect,output,
    fun q hq => left.step_frame (loan h.data q hq),fun q hq => right.step_frame (loan' k.data q hq)⟩
  exact congrArg₂ Prod.mk (congrArg (path p.request.endpoint) release.route_eq)
    (congrArg (fun events => (events,calls)) seen)

end Discv5.RecordChange.RISCV64
