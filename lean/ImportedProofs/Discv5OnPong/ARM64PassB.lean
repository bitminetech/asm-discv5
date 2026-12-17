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

theorem portField_handoff (h : Pinned l code initial (sitePC initial.pc 41) s) :
    Handoff l code initial s (msg_field_5Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 44) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem portField_regs (ret : Returned (msg_field_5Call initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)
  · exact ret.saved 23 (by decide) (by decide)
  · exact ret.saved 24 (by decide) (by decide)

theorem portItem_handoff (h : Pinned l code initial (sitePC initial.pc 44) s) :
    Handoff l code initial s (item_uint_6Call initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 47) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem portItem_regs (ret : Returned (item_uint_6Call initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)
  · exact ret.saved 23 (by decide) (by decide)
  · exact ret.saved 24 (by decide) (by decide)

theorem reserve_handoff (h : Pinned l code initial (sitePC initial.pc 51) s) :
    Handoff l code initial s (actionCall initial.pc s) (childPC initial.pc .action) (sitePC initial.pc 55) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem reserve_regs (ret : Returned (actionCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)
  · exact ret.saved 23 (by decide) (by decide)
  · exact ret.saved 24 (by decide) (by decide)
  · exact ret.saved 25 (by decide) (by decide)

theorem copyIP_handoff (h : Pinned l code initial (sitePC initial.pc 68) s) :
    Handoff l code initial s (copyCall initial.pc s) (childPC initial.pc .copy) (sitePC initial.pc 70) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem copyIP_regs (ret : Returned (copyCall initial.pc s) t) :
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) := by
  refine ⟨?_,?_,?_⟩
  · exact ret.saved 20 (by decide) (by decide)
  · exact ret.saved 19 (by decide) (by decide)
  · exact ret.saved 22 (by decide) (by decide)

end Discv5.OnPong.ARM64
