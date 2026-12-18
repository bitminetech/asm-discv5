import ImportedProofs.Discv5HandleMessage.ARM64Schedule

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (saveTrace setupTrace stack)
variable {other : State}

theorem edge_trace (start : initial.pc = other.pc) (ptr : initial.sp = other.sp) :
    prologue initial = prologue other ∧
    finishTrace initial = finishTrace other := by
  simp only [prologue,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,start,and_self]

theorem visible_wrapper (start : initial.pc = other.pc) (ptr : initial.sp = other.sp)
    (l : Layout) (offset : Nat) (decision : Decision) :
    wrapper initial l offset decision = wrapper other l offset decision := by
  obtain ⟨enter,exit⟩ := edge_trace start ptr
  have route (target : Option Handler) : toHandler initial target = toHandler other target := by
    cases target <;> simp only [toHandler,start]
  cases decision <;>
    simp only [wrapper,shortTrace,enter,exit,toBody,toDecoder,afterRoot,inspectedTrace,afterField,
      tailTrace,toIdentifier,route,start]

end Discv5.HandleMessage.ARM64
