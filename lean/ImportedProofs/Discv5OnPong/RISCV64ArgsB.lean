import ImportedProofs.Discv5OnPong.RISCV64PassB
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem portField_args (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .portField s)
    (call : Handoff p base l code initial s (msg_field_5Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 51)) :
    FieldArgs p l i.query 3 (msg_field_5Call s base l.scratch.base) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  have work : (msg_field_5Call s base l.scratch.base).regs.get? .x10 = some l.scratch.base := by simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other,read_put]
  have index : (msg_field_5Call s base l.scratch.base).regs.get? .x11 = some 3 := by simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other,read_put]
  have ra : (msg_field_5Call s base l.scratch.base).regs.get? .x1 = some (sitePC base 51) := by unfold msg_field_5Call called; rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨call.toAtChild,by rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl,by rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl,dec,?_,?_,?_,?_⟩
  · rw [Discv5.Model.MsgField.RISCV64.pc,call.pc]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.link,ra]; rfl

theorem portItem_args (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .portItem s)
    (call : Handoff p base l code initial s (item_uint_6Call s base (field l i.query 3) l.scratch.base) (childPC base .item_uint) (sitePC base 54)) :
    ItemArgs p l i.query 3 (item_uint_6Call s base (field l i.query 3) l.scratch.base) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  have work : (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x10 = some l.scratch.base := by simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other,read_put]
  have index : (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x11 = some (field l i.query 3) := by simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other,read_put]
  have ra : (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x1 = some (sitePC base 54) := by unfold item_uint_6Call called; rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨call.toAtChild,by rw [ItemUInt.RISCV64.scratch,work]; rfl,by rw [ItemUInt.RISCV64.item,index]; rfl,dec,?_,?_,?_⟩
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,index]; rfl
  · rw [ItemUInt.RISCV64.link,ra]; rfl

theorem reserve_args :
    ActionArgs l (actionCall s base l.scratch.base) := by
  constructor <;> simp (disch := decide) only [actionCall,called,advanceData,read_put_other,read_put] <;> rfl

theorem copyIP_args (w : Inv p base l i d code initial .copyIP s) :
    CopyArgs (baseAt l d 32) (addr l (ramView p s) (ipRoot l i.query)) (seen i).bytes.length (copyCall s base (BitVec.ofNat 64 (octets i))) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,dst,src⟩ := w
  have count : (BitVec.ofNat 64 (octets i)).toNat = (seen i).bytes.length := by
    have short := loc.size
    rw [← len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dest : (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x10 = some (baseAt l d 32) := by simp (disch := decide) only [copyCall,called,advanceData,read_put_other]; exact dst
  have source : (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x11 = some (addr l (ramView p s) (ipRoot l i.query)) := by simp (disch := decide) only [copyCall,called,advanceData,read_put_other]; exact src
  have amount : (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x12 = some (BitVec.ofNat 64 (octets i)) := by simp (disch := decide) only [copyCall,called,advanceData,read_put_other,read_put]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Copy.RISCV64.pointer,dest]; rfl
  · rw [Copy.RISCV64.sourcePointer,source]; rfl
  · rw [Copy.RISCV64.count,amount]; exact count
  · rw [Copy.RISCV64.pointer,dest]; rfl
  · rw [Copy.RISCV64.sourcePointer,source]; rfl
  · rw [Copy.RISCV64.count,amount]; rfl

end Discv5.OnPong.RISCV64
