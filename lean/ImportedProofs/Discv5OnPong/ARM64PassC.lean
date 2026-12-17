import ImportedProofs.Discv5OnPong.ARM64Leaf
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem copyId_handoff (h : Pinned l code initial (sitePC initial.pc 70) s) :
    Handoff l code initial s (copy_9Call initial.pc s) (childPC initial.pc .copy) (sitePC initial.pc 74) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem copyId_regs (ret : Returned (copy_9Call initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := by
  refine ⟨?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)

theorem retire_handoff (h : Pinned l code initial (sitePC initial.pc 74) s) :
    Handoff l code initial s (request_endCall initial.pc s) (childPC initial.pc .request_end) (sitePC initial.pc 78) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem retire_regs (ret : Returned (request_endCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := by
  refine ⟨?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)

theorem find_handoff (h : Pinned l code initial (sitePC initial.pc 78) s) :
    Handoff l code initial s (node_findCall initial.pc s) (childPC initial.pc .node_find) (sitePC initial.pc 81) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem find_regs (ret : Returned (node_findCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
  · exact ret.saved 20 (by decide) (by decide)

theorem request_handoff (h : Pinned l code initial (sitePC initial.pc 86) s) :
    Handoff l code initial s (request_startCall initial.pc s) (childPC initial.pc .request_start) (sitePC initial.pc 92) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

end Discv5.OnPong.ARM64
