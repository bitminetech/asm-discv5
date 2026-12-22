import ImportedProofs.Secp256k1Sign.StepChangeServiceX86_64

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

structure LoopCall (p : Parameters) (W : Address → Prop) where
  cpu : Cpu
  access : StepAccess p cpu W
  data : EventData cpu.mem.read (cpu.mem.readSize .q) cpu.regs.rsi p.request

variable {p : Parameters} {W V : Address → Prop}

def LoopCall.call (h : LoopCall p W) : Invocation p := h.access.invocation h.data

theorem LoopCall.pair (h : LoopCall p W) (k : LoopCall p V) (pub : Public h.call k.call) :
    ∃ u v, Ran h.call u ∧ Ran k.call v ∧ trace h.call u = trace k.call v ∧
      Agrees h.call u ∧ Agrees k.call v ∧ SameOutput h.call k.call u v ∧
      (∀ q, W q → (returnedState u.last).mem.read q = h.call.cpu.mem.read q) ∧
      (∀ q, V q → (returnedState v.last).mem.read q = k.call.cpu.mem.read q) := by
  obtain ⟨u,v,a,b,eq,one,two,out⟩ := pub.paired
  refine ⟨u,v,a,b,eq,one,two,out,?_,?_⟩
  · intro q hq
    rw [a.returns.memory]
    exact Transaction.step_frame h.call.setter a (h.access.retain h.data q hq)
  · intro q hq
    rw [b.returns.memory]
    exact Transaction.step_frame k.call.setter b (k.access.retain k.data q hq)

end Discv5.RecordChange.X86_64
