import ImportedProofs.Discv5SendMessage.X86_64Compare

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : Cpu}
    {e e' : Event}

open Discv5.NodeAdd.X86_64 (spillAddress)

theorem Comparable.wrapper (same : Comparable c f initial other) :
    labels initial.rip l initial i = labels other.rip l other k := by
  have eq := same.start
  have ptr := same.left.sp.symm.trans same.right.sp
  have enter : firstTrace initial l.scratch.base = firstTrace other l.scratch.base := by
    have localOp : observe (afterPush initial 6) (instructionAt 6) =
        observe (afterPush other 6) (instructionAt 6) := by
      change Discv5.NodeAdd.X86_64.Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
        Discv5.NodeAdd.X86_64.Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
      rw [eq]
    rw [firstTrace,firstTrace,localOp]
    simp only [prologueTrace,prologueEvent,spillAddress,ptr,eq]
  have out : returnTrace initial = returnTrace other := by
    simp only [returnTrace,finishTrace,popTrace,popEvent,spillAddress,ptr,eq]
  unfold labels frontLabels ivLabels queueLabels
  rw [enter,out,eq,same.choices.found,same.choices.size]

end Discv5.SendMessage.X86_64
