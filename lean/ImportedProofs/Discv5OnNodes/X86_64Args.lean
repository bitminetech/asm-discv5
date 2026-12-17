import ImportedProofs.Discv5OnNodes.X86_64Links

noncomputable section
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

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

theorem totalField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .totalField s)
    (call : Handoff l code initial s (msg_fieldCall initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 12)) :
    FieldArgs l i.query 1 (msg_fieldCall initial.rip s) := by
  obtain ⟨h,clean,full,arg⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,arg,rfl,dec⟩

theorem totalItem_args (o : Start l i d code initial)
    (w : Inv l i d code initial .totalItem s)
    (call : Handoff l code initial s (item_uintCall initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 15)) :
    ItemArgs l i.query 1 (item_uintCall initial.rip s) := by
  obtain ⟨h,clean,full,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,value,dec⟩

theorem loadId_args (w : Inv l i d code initial .loadId s) :
    LoadArgs l (load_beCall initial.rip s) := by
  obtain ⟨h,clean,full,decoded,list,seq,root⟩ := w
  refine ⟨?_,rfl⟩
  change s.regs.r15 + 64#64 = _
  rw [h.work]; rfl

theorem identify_args (w : Inv l i d code initial .identify s) :
    MatchArgs l i (request_matchCall initial.rip s) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  refine ⟨h.work,?_,value,rfl⟩
  change s.regs.r15 + 176#64 = _
  rw [h.work]

theorem recordsField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .recordsField s)
    (call : Handoff l code initial s (msg_field_2Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 21)) :
    FieldArgs l i.query 2 (msg_field_2Call initial.rip s) := by
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,rfl,dec⟩

end Discv5.OnNodes.X86_64
