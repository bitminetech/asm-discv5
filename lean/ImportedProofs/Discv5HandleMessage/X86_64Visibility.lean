import ImportedProofs.Discv5HandleMessage.X86_64Schedule

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open Discv5.NodeAdd.X86_64 (spillAddress)
variable {other : Cpu}

theorem edge_trace (start : initial.rip = other.rip) (ptr : initial.regs.rsp = other.regs.rsp) :
    prologue initial = prologue other ∧
    finishTrace initial = finishTrace other := by
  have localOp : observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩) =
      observe (afterPush other 6) (instructionAt ⟨6, by decide⟩) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [start]
  rw [prologue,prologue,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,start,and_self]

theorem visible_wrapper (start : initial.rip = other.rip) (ptr : initial.regs.rsp = other.regs.rsp)
    (l : Layout) (offset : Nat) (decision : Decision) :
    wrapper initial l offset decision = wrapper other l offset decision := by
  obtain ⟨enter,exit⟩ := edge_trace start ptr
  have route (target : Option Handler) : toHandler initial target = toHandler other target := by
    cases target <;> simp only [toHandler,stack,ptr,start]
  cases decision <;>
    simp only [wrapper,shortTrace,enter,exit,toBody,toDecoder,afterRoot,inspectedTrace,afterField,
      tailTrace,toIdentifier,route,stack,ptr,start]

end Discv5.HandleMessage.X86_64
