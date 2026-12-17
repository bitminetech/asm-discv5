import ImportedProofs.Discv5OnNodes.X86_64Leaf
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

theorem totalField_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 10) s) :
    Handoff l code initial s (msg_fieldCall initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 12) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 12)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem totalItem_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 12) s) :
    Handoff l code initial s (item_uintCall initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 15) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 15)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem recordsField_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 18) s) :
    Handoff l code initial s (msg_field_2Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 21) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 21)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem loadId_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 26) s) :
    Handoff l code initial s (load_beCall initial.rip s) (childPC initial.rip .load_be) (sitePC initial.rip 29) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 29)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

end Discv5.OnNodes.X86_64
