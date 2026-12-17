import ImportedProofs.Discv5OnPong.RISCV64ArgsB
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

variable {c : Driver p base l i d code initial}

theorem portField_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .portField s) (guard : Guard p base initial s)
    (host : FieldMapping p (msg_field_5Call s base l.scratch.base) i.query code) :
    Total (Step c) (Audit c) .portField s (Inv p base l i d code initial .portItem) := by
  have call : Handoff p base l code initial s (msg_field_5Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 51) :=
    portField_handoff w.1
  have arg : FieldArgs p l i.query 3 (msg_field_5Call s base l.scratch.base) := portField_args o w call
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size⟩ := w
  have path := (msg_field_5_call guard h.pc h.work (o.aligned _)).1
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.portField path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | portField alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := field_abi links.field entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.returned links.field entry child
    obtain ⟨rseq,rrequest,rptr,rsize⟩ := portField_regs ret.1
    exact ⟨.portField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      selected,rseq.trans seq,rrequest.trans req,proper,rptr.trans ptr,rsize.trans size,result⟩

theorem portItem_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .portItem s) (guard : Guard p base initial s)
    (host : ItemUInt.RISCV64.PongMapping (copyPlacement p) (item_uint_6Call s base (field l i.query 3) l.scratch.base) (childPC base .item_uint) code) :
    Total (Step c) (Audit c) .portItem s (Inv p base l i d code initial .portTest) := by
  have call : Handoff p base l code initial s (item_uint_6Call s base (field l i.query 3) l.scratch.base) (childPC base .item_uint) (sitePC base 54) :=
    portItem_handoff w.1
  have arg : ItemArgs p l i.query 3 (item_uint_6Call s base (field l i.query 3) l.scratch.base) := portItem_args o w call
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,value⟩ := w
  have path := (item_uint_6_call guard h.pc value h.work (o.aligned _)).1
  have stable : Unchanged l (ramView p initial) (ramView p (item_uint_6Call s base (field l i.query 3) l.scratch.base)) :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host call.pc
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ _ _ entry)
  refine ⟨⟨_,t,.portItem path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | portItem alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := item_abi links.item entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.status o.before.valid links.item entry child
    obtain ⟨rseq,rrequest,rptr,rsize⟩ := portItem_regs ret.1
    exact ⟨.portItem call arg stable entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      selected,rseq.trans seq,rrequest.trans req,proper,rptr.trans ptr,rsize.trans size,result⟩

end Discv5.OnPong.RISCV64
