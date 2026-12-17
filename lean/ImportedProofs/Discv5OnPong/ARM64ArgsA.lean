import ImportedProofs.Discv5OnPong.ARM64PassA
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

theorem seqField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .seqField s)
    (call : Handoff l code initial s (msg_fieldCall initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 13)) :
    FieldArgs l i.query 1 (msg_fieldCall initial.pc s) := by
  obtain ⟨h,clean,full,arg⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,arg,rfl,dec⟩

theorem seqItem_args (o : Start l i d code initial)
    (w : Inv l i d code initial .seqItem s)
    (call : Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 16)) :
    ItemArgs l i.query 1 (item_uintCall initial.pc s) := by
  obtain ⟨h,clean,full,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,value,dec⟩

theorem loadId_args (w : Inv l i d code initial .loadId s) :
    LoadArgs l (load_beCall initial.pc s) := by
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  refine ⟨?_,rfl⟩
  change s.readReg64 (.gpr 28) + 64#64 = _
  rw [h.work]; rfl

theorem identify_args (w : Inv l i d code initial .identify s) :
    MatchArgs l i (request_matchCall initial.pc s) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  refine ⟨h.work,?_,value,rfl⟩
  change s.readReg64 (.gpr 28) + 176#64 = _
  rw [h.work]

theorem ipField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .ipField s)
    (call : Handoff l code initial s (msg_field_4Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 31)) :
    FieldArgs l i.query 2 (msg_field_4Call initial.pc s) := by
  obtain ⟨h,clean,selected,seq,req⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,rfl,dec⟩

end Discv5.OnPong.ARM64
