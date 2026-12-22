import ImportedProofs.Secp256k1Sign.StepChangeServiceARM64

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

structure LoopCall (p : Parameters) (W : Address → Prop) where
  cpu : State
  access : StepAccess p cpu W
  data : EventData cpu.mem.read8 cpu.mem.read64 (cpu.readReg64 .x1) p.request

variable {p : Parameters} {W V : Address → Prop}

def LoopCall.call (h : LoopCall p W) : Invocation p := h.access.invocation h.data

theorem LoopCall.pair (h : LoopCall p W) (k : LoopCall p V) (pub : Public h.call k.call) :
    ∃ u v, Ran h.call u ∧ Ran k.call v ∧ trace h.call u = trace k.call v ∧
      Agrees h.call u ∧ Agrees k.call v ∧ SameOutput h.call k.call u v ∧
      (∀ q, W q → (returnedState u.last).mem.read8 q = h.call.cpu.mem.read8 q) ∧
      (∀ q, V q → (returnedState v.last).mem.read8 q = k.call.cpu.mem.read8 q) := by
  obtain ⟨u,v,a,b,eq,one,two,out⟩ := pub.paired
  refine ⟨u,v,a,b,eq,one,two,out,?_,?_⟩
  · intro q hq
    rw [a.returns.memory]
    exact Transaction.step_frame h.call.setter a (h.access.retain h.data q hq)
  · intro q hq
    rw [b.returns.memory]
    exact Transaction.step_frame k.call.setter b (k.access.retain k.data q hq)

end Discv5.RecordChange.ARM64
