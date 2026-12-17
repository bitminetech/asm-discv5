import ImportedProofs.Discv5OnFindNode.X86_64Launch
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

theorem item_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 29) s) :
    Handoff l code initial s (item_uintCall initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 31) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 31)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem peer_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 72) s) :
    Handoff l code initial s (log_distanceCall initial.rip s) (childPC initial.rip .log_distance) (sitePC initial.rip 74) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 74)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem count_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 82) s) :
    Handoff l code initial s (nodes_packCall initial.rip s) (childPC initial.rip .nodes_pack) (sitePC initial.rip 87) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 87)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem send_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 87) s) :
    Handoff l code initial s (nodes_pack_4Call initial.rip s) (childPC initial.rip .nodes_pack) (sitePC initial.rip 92) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 92)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

end Discv5.OnFindNode.X86_64
