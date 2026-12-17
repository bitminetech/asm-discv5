import ImportedProofs.Discv5OnPong.X86_64PassA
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

theorem seqField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .seqField s)
    (call : Handoff l code initial s (msg_fieldCall initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 12)) :
    FieldArgs l i.query 1 (msg_fieldCall initial.rip s) := by
  obtain ⟨h,clean,full,arg⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,arg,rfl,dec⟩

theorem seqItem_args (o : Start l i d code initial)
    (w : Inv l i d code initial .seqItem s)
    (call : Handoff l code initial s (item_uintCall initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 15)) :
    ItemArgs l i.query 1 (item_uintCall initial.rip s) := by
  obtain ⟨h,clean,full,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,value,dec⟩

theorem loadId_args (w : Inv l i d code initial .loadId s) :
    LoadArgs l (load_beCall initial.rip s) := by
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  refine ⟨?_,rfl⟩
  change s.regs.r15 + 64#64 = _
  rw [h.work]; rfl

theorem identify_args (w : Inv l i d code initial .identify s) :
    MatchArgs l i (request_matchCall initial.rip s) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  refine ⟨h.work,?_,value,rfl⟩
  change s.regs.r15 + 176#64 = _
  rw [h.work]

theorem ipField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .ipField s)
    (call : Handoff l code initial s (msg_field_4Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 32)) :
    FieldArgs l i.query 2 (msg_field_4Call initial.rip s) := by
  obtain ⟨h,clean,selected,seq,req⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,rfl,dec⟩

end Discv5.OnPong.X86_64
