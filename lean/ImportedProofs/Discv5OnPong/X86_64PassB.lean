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

theorem portField_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 42) s) :
    Handoff l code initial s (msg_field_5Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 45) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 45)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem portField_regs (ret : Returned (msg_field_5Call initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1
  · exact ret.saved.2.2.2.1
  · exact ret.saved.2.2.2.2.1

theorem portItem_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 45) s) :
    Handoff l code initial s (item_uint_6Call initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 48) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 48)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem portItem_regs (ret : Returned (item_uint_6Call initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1
  · exact ret.saved.2.2.2.1
  · exact ret.saved.2.2.2.2.1

theorem reserve_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 53) s) :
    Handoff l code initial s (actionCall initial.rip s) (childPC initial.rip .action) (sitePC initial.rip 57) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 57)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem reserve_regs (ret : Returned (actionCall initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1
  · exact ret.saved.2.2.2.1
  · exact ret.saved.2.2.2.2.1

theorem copyIP_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 70) s) :
    Handoff l code initial s (copyCall initial.rip s) (childPC initial.rip .copy) (sitePC initial.rip 72) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 72)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem copyIP_regs (ret : Returned (copyCall initial.rip s) t) :
    t.regs.rbp = s.regs.rbp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r12 = s.regs.r12 := by
  refine ⟨?_,?_,?_⟩
  · exact ret.saved.2.1
  · exact ret.saved.1
  · exact ret.saved.2.2.1

end Discv5.OnPong.X86_64
