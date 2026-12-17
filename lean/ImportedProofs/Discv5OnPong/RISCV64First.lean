import ImportedProofs.Discv5OnPong.RISCV64ArgsA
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

theorem seqField_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .seqField s) (guard : Guard p base initial s)
    (host : FieldMapping p (msg_fieldCall s base) i.query code) :
    Total (Step c) (Audit c) .seqField s (Inv p base l i d code initial .seqItem) := by
  have call : Handoff p base l code initial s (msg_fieldCall s base) (childPC base .msg_field) (sitePC base 20) :=
    seqField_handoff w.1
  have arg : FieldArgs p l i.query 1 (msg_fieldCall s base) := seqField_args o w call
  obtain ⟨h,clean,full,input⟩ := w
  have path := (msg_field_call guard h.pc (o.aligned _)).1
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.seqField path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | seqField alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := field_abi links.field entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.returned links.field entry child
    exact ⟨.seqField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,result⟩

theorem seqItem_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .seqItem s) (guard : Guard p base initial s)
    (host : ItemUInt.RISCV64.PongMapping (copyPlacement p) (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) code) :
    Total (Step c) (Audit c) .seqItem s (Inv p base l i d code initial .seqTest) := by
  have call : Handoff p base l code initial s (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) (sitePC base 23) :=
    seqItem_handoff w.1
  have arg : ItemArgs p l i.query 1 (item_uintCall s base (field l i.query 1) l.scratch.base) := seqItem_args o w call
  obtain ⟨h,clean,full,value⟩ := w
  have path := (item_uint_call guard h.pc value h.work (o.aligned _)).1
  have stable : Unchanged l (ramView p initial) (ramView p (item_uintCall s base (field l i.query 1) l.scratch.base)) :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host call.pc
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ _ _ entry)
  refine ⟨⟨_,t,.seqItem path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | seqItem alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := item_abi links.item entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.status o.before.valid links.item entry child
    exact ⟨.seqItem call arg stable entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,result⟩

theorem loadId_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .loadId s) (guard : Guard p base initial s)
    (host : LoadBE.RISCV64.PongHost (view p (load_beCall s base l.scratch.base)) (load_beCall s base l.scratch.base) (childPC base .load_be) code) :
    Total (Step c) (Audit c) .loadId s (Inv p base l i d code initial .identify) := by
  have call : Handoff p base l code initial s (load_beCall s base l.scratch.base) (childPC base .load_be) (sitePC base 28) :=
    loadId_handoff w.1
  have arg : LoadArgs l (load_beCall s base l.scratch.base) := loadId_args
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have path := (load_be_call guard h.pc h.work (o.aligned _)).1
  have data := (o.before.keep clean).keep call.setup.same
  have entry := load_entry o call arg host
  obtain ⟨t,ys,run,_⟩ := (links.load.termination _ _ _ _ entry)
  refine ⟨⟨_,t,.loadId path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | loadId alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := load_return entry child
    obtain ⟨pins,setup⟩ := call.leaf ⟨ret,(links.load.memorySafety _ _ _ _ _ _ entry child).2⟩
    have result := load_result data full arg entry child
    have rseq := loadId_regs ret
    exact ⟨.loadId call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,rseq.trans seq,result⟩

theorem identify_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .identify s) (guard : Guard p base initial s)
    (host : RequestMatch.RISCV64.PongHost code p (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match)) :
    Total (Step c) (Audit c) .identify s (Inv p base l i d code initial .matchTest) := by
  have call : Handoff p base l code initial s (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match) (sitePC base 33) :=
    identify_handoff w.1
  have arg : MatchArgs l i (request_matchCall s base (identifier i) l.scratch.base) := identify_args
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have path := (request_match_call guard h.pc value h.work (o.aligned _)).1
  have data := (o.before.keep clean).keep call.setup.same
  have entry := match_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.lookup.termination _ _ _ entry)
  refine ⟨⟨_,t,.identify path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | identify alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := match_return entry child
    obtain ⟨pins,result,same⟩ := match_post o call arg data entry child
    have rseq := identify_regs ret
    exact ⟨.identify call arg data entry child,pins,
      fun q hit => (same q hit).trans (clean q hit),
      full,decoded,rseq.trans seq,result⟩

theorem ipField_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .ipField s) (guard : Guard p base initial s)
    (host : FieldMapping p (msg_field_4Call s base l.scratch.base) i.query code) :
    Total (Step c) (Audit c) .ipField s (Inv p base l i d code initial .ipTest) := by
  have call : Handoff p base l code initial s (msg_field_4Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 38) :=
    ipField_handoff w.1
  have arg : FieldArgs p l i.query 2 (msg_field_4Call s base l.scratch.base) := ipField_args o w call
  obtain ⟨h,clean,selected,seq,req⟩ := w
  have path := (msg_field_4_call guard h.pc h.work (o.aligned _)).1
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.ipField path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | ipField alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := field_abi links.field entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.returned links.field entry child
    obtain ⟨rseq,rrequest⟩ := ipField_regs ret.1
    exact ⟨.ipField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      selected,rseq.trans seq,rrequest.trans req,result⟩

end Discv5.OnPong.RISCV64
