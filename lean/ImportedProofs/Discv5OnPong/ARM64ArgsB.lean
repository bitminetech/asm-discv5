import ImportedProofs.Discv5OnPong.ARM64PassB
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

theorem portField_args (o : Start l i d code initial)
    (w : Inv l i d code initial .portField s)
    (call : Handoff l code initial s (msg_field_5Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 44)) :
    FieldArgs l i.query 3 (msg_field_5Call initial.pc s) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,rfl,dec⟩

theorem portItem_args (o : Start l i d code initial)
    (w : Inv l i d code initial .portItem s)
    (call : Handoff l code initial s (item_uint_6Call initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 47)) :
    ItemArgs l i.query 3 (item_uint_6Call initial.pc s) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  exact ⟨call.toAtChild,h.work,value,dec⟩

theorem reserve_args (w : Inv l i d code initial .reserve s) :
    ActionArgs l (actionCall initial.pc s) := by
  obtain ⟨h,clean,selected,seq,req,loc,len,ptr,size,port⟩ := w
  exact ⟨h.work,rfl,rfl⟩

theorem copyIP_args (w : Inv l i d code initial .copyIP s) :
    CopyArgs (baseAt l d 32) (addr l s.mem (ipRoot l i.query)) (seen i).bytes.length (copyCall initial.pc s) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,dst,src⟩ := w
  have count : (BitVec.ofNat 64 (octets i)).toNat = (seen i).bytes.length := by
    have short := loc.size
    rw [← len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨dst,src,?_⟩
  change (s.readReg64 (.gpr 24)).toNat = _
  rw [size,count]

end Discv5.OnPong.ARM64
