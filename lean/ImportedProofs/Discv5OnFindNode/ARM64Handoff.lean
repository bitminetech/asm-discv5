import ImportedProofs.Discv5OnFindNode.ARM64Launch
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem item_handoff (h : Pinned l code initial (sitePC initial.pc 30) s) :
    Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 32) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem peer_handoff (h : Pinned l code initial (sitePC initial.pc 79) s) :
    Handoff l code initial s (log_distanceCall initial.pc s) (childPC initial.pc .log_distance) (sitePC initial.pc 81) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem count_handoff (h : Pinned l code initial (sitePC initial.pc 91) s) :
    Handoff l code initial s (nodes_packCall initial.pc s) (childPC initial.pc .nodes_pack) (sitePC initial.pc 96) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

theorem send_handoff (h : Pinned l code initial (sitePC initial.pc 96) s) :
    Handoff l code initial s (nodes_pack_4Call initial.pc s) (childPC initial.pc .nodes_pack) (sitePC initial.pc 101) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fixed,h.frame⟩

end Discv5.OnFindNode.ARM64
