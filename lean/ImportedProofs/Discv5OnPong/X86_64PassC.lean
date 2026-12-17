import ImportedProofs.Discv5OnPong.X86_64Leaf
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

theorem copyId_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 72) s) :
    Handoff l code initial s (copy_9Call initial.rip s) (childPC initial.rip .copy) (sitePC initial.rip 76) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 76)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem copyId_regs (ret : Returned (copy_9Call initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx := by
  refine ⟨?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1

theorem retire_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 76) s) :
    Handoff l code initial s (request_endCall initial.rip s) (childPC initial.rip .request_end) (sitePC initial.rip 80) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 80)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem retire_regs (ret : Returned (request_endCall initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx := by
  refine ⟨?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1

theorem find_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 80) s) :
    Handoff l code initial s (node_findCall initial.rip s) (childPC initial.rip .node_find) (sitePC initial.rip 83) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 83)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem find_regs (ret : Returned (node_findCall initial.rip s) t) :
    t.regs.rbp = s.regs.rbp := by
  · exact ret.saved.2.1

theorem request_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 88) s) :
    Handoff l code initial s (request_startCall initial.rip s) (childPC initial.rip .request_start) (sitePC initial.rip 94) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 94)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

end Discv5.OnPong.X86_64
