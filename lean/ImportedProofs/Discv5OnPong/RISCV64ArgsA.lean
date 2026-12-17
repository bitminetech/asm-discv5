import ImportedProofs.Discv5OnPong.RISCV64PassA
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

theorem seqField_args (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .seqField s)
    (call : Handoff p base l code initial s (msg_fieldCall s base) (childPC base .msg_field) (sitePC base 20)) :
    FieldArgs p l i.query 1 (msg_fieldCall s base) := by
  obtain ⟨h,clean,full,arg⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  have work : (msg_fieldCall s base).regs.get? .x10 = some l.scratch.base := by simp (disch := decide) only [msg_fieldCall,called,advanceData,read_put_other]; exact arg
  have index : (msg_fieldCall s base).regs.get? .x11 = some 1 := by simp (disch := decide) only [msg_fieldCall,called,advanceData,read_put_other,read_put]
  have ra : (msg_fieldCall s base).regs.get? .x1 = some (sitePC base 20) := by unfold msg_fieldCall called; rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨call.toAtChild,by rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl,by rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl,dec,?_,?_,?_,?_⟩
  · rw [Discv5.Model.MsgField.RISCV64.pc,call.pc]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.link,ra]; rfl

theorem seqItem_args (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .seqItem s)
    (call : Handoff p base l code initial s (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) (sitePC base 23)) :
    ItemArgs p l i.query 1 (item_uintCall s base (field l i.query 1) l.scratch.base) := by
  obtain ⟨h,clean,full,value⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  have work : (item_uintCall s base (field l i.query 1) l.scratch.base).regs.get? .x10 = some l.scratch.base := by simp (disch := decide) only [item_uintCall,called,advanceData,read_put_other,read_put]
  have index : (item_uintCall s base (field l i.query 1) l.scratch.base).regs.get? .x11 = some (field l i.query 1) := by simp (disch := decide) only [item_uintCall,called,advanceData,read_put_other,read_put]
  have ra : (item_uintCall s base (field l i.query 1) l.scratch.base).regs.get? .x1 = some (sitePC base 23) := by unfold item_uintCall called; rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨call.toAtChild,by rw [ItemUInt.RISCV64.scratch,work]; rfl,by rw [ItemUInt.RISCV64.item,index]; rfl,dec,?_,?_,?_⟩
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,index]; rfl
  · rw [ItemUInt.RISCV64.link,ra]; rfl

theorem loadId_args :
    LoadArgs l (load_beCall s base l.scratch.base) := by
  constructor <;> simp (disch := decide) only [load_beCall,called,advanceData,read_put_other,read_put] <;> rfl

theorem identify_args :
    MatchArgs l i (request_matchCall s base (identifier i) l.scratch.base) := by
  constructor <;> simp (disch := decide) only [request_matchCall,called,advanceData,read_put_other,read_put]
  rfl

theorem ipField_args (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .ipField s)
    (call : Handoff p base l code initial s (msg_field_4Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 38)) :
    FieldArgs p l i.query 2 (msg_field_4Call s base l.scratch.base) := by
  obtain ⟨h,clean,selected,seq,req⟩ := w
  have dec := ((o.before.keep clean).keep call.setup.same).decoded
  have work : (msg_field_4Call s base l.scratch.base).regs.get? .x10 = some l.scratch.base := by simp (disch := decide) only [msg_field_4Call,called,advanceData,read_put_other,read_put]
  have index : (msg_field_4Call s base l.scratch.base).regs.get? .x11 = some 2 := by simp (disch := decide) only [msg_field_4Call,called,advanceData,read_put_other,read_put]
  have ra : (msg_field_4Call s base l.scratch.base).regs.get? .x1 = some (sitePC base 38) := by unfold msg_field_4Call called; rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨call.toAtChild,by rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl,by rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl,dec,?_,?_,?_,?_⟩
  · rw [Discv5.Model.MsgField.RISCV64.pc,call.pc]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.link,ra]; rfl

end Discv5.OnPong.RISCV64
