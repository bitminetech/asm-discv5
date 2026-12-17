import ImportedProofs.Discv5OnNodes.ARM64Links

noncomputable section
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

theorem totalField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .totalField s)
    (call : Handoff l code initial s (msg_fieldCall initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 13)) :
    FieldArgs l i.query 1 (msg_fieldCall initial.pc s) := by
  obtain ⟨h,clean,full,arg⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,arg,rfl,dec⟩

theorem totalItem_args (o : Start l i d code initial)
    (w : Inv l i d code initial .totalItem s)
    (call : Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 16)) :
    ItemArgs l i.query 1 (item_uintCall initial.pc s) := by
  obtain ⟨h,clean,full,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,value,dec⟩

theorem loadId_args (w : Inv l i d code initial .loadId s) :
    LoadArgs l (load_beCall initial.pc s) := by
  obtain ⟨h,clean,full,decoded,list,seq,root⟩ := w
  refine ⟨?_,rfl⟩
  change s.readReg64 (.gpr 28) + 64#64 = _
  rw [h.work]; rfl

theorem identify_args (w : Inv l i d code initial .identify s) :
    MatchArgs l i (request_matchCall initial.pc s) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  refine ⟨h.work,?_,value,rfl⟩
  change s.readReg64 (.gpr 28) + 176#64 = _
  rw [h.work]

theorem recordsField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .recordsField s)
    (call : Handoff l code initial s (msg_field_2Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 21)) :
    FieldArgs l i.query 2 (msg_field_2Call initial.pc s) := by
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,rfl,dec⟩

end Discv5.OnNodes.ARM64
