import ImportedProofs.Discv5OnNodes.ARM64Leaf
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

theorem totalField_handoff (h : Pinned l code initial (sitePC initial.pc 11) s) :
    Handoff l code initial s (msg_fieldCall initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 13) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

theorem totalItem_handoff (h : Pinned l code initial (sitePC initial.pc 13) s) :
    Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 16) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

theorem recordsField_handoff (h : Pinned l code initial (sitePC initial.pc 18) s) :
    Handoff l code initial s (msg_field_2Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 21) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

theorem loadId_handoff (h : Pinned l code initial (sitePC initial.pc 26) s) :
    Handoff l code initial s (load_beCall initial.pc s) (childPC initial.pc .load_be) (sitePC initial.pc 29) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

end Discv5.OnNodes.ARM64
