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

theorem seqField_handoff (h : Pinned l code initial (sitePC initial.pc 11) s) :
    Handoff l code initial s (msg_fieldCall initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 13) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem seqItem_handoff (h : Pinned l code initial (sitePC initial.pc 13) s) :
    Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 16) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem loadId_handoff (h : Pinned l code initial (sitePC initial.pc 18) s) :
    Handoff l code initial s (load_beCall initial.pc s) (childPC initial.pc .load_be) (sitePC initial.pc 21) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem loadId_regs (ret : Returned (load_beCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
  · exact ret.saved 20 (by decide) (by decide)

theorem identify_handoff (h : Pinned l code initial (sitePC initial.pc 21) s) :
    Handoff l code initial s (request_matchCall initial.pc s) (childPC initial.pc .request_match) (sitePC initial.pc 26) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem identify_regs (ret : Returned (request_matchCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
  · exact ret.saved 20 (by decide) (by decide)

theorem ipField_handoff (h : Pinned l code initial (sitePC initial.pc 28) s) :
    Handoff l code initial s (msg_field_4Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 31) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem ipField_regs (ret : Returned (msg_field_4Call initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := by
  refine ⟨?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)

end Discv5.OnPong.ARM64
