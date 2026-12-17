import ImportedProofs.Discv5OnNodes.RISCV64Recall

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

theorem totalField_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .totalField s) (guard : Guard p base initial s)
    (host : FieldMapping p (msg_fieldCall s base) i.query code) :
    Total (Step c) (Audit c) .totalField s (Inv p base l i d code initial .totalItem) := by
  have call : Handoff p base l code initial s (msg_fieldCall s base) (childPC base .msg_field) (sitePC base 20) :=
    totalField_handoff w.1
  have arg : FieldArgs p l i.query 1 (msg_fieldCall s base) := totalField_args o w call
  obtain ⟨h,clean,full,input⟩ := w
  have path := (msg_field_call guard h.pc (o.aligned _)).1
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.totalField path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | totalField alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := field_abi links.field entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.returned links.field entry child
    exact ⟨.totalField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,result⟩

theorem totalItem_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .totalItem s) (guard : Guard p base initial s)
    (host : ItemUInt.RISCV64.NodesMapping (copyPlacement p) (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) code) :
    Total (Step c) (Audit c) .totalItem s (Inv p base l i d code initial .totalTest) := by
  have call : Handoff p base l code initial s (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) (sitePC base 23) :=
    totalItem_handoff w.1
  have arg : ItemArgs p l i.query 1 (item_uintCall s base (field l i.query 1) l.scratch.base) := totalItem_args o w call
  obtain ⟨h,clean,full,value⟩ := w
  have path := (item_uint_call guard h.pc value h.work (o.aligned _)).1
  have stable : Unchanged l (ramView p initial) (ramView p (item_uintCall s base (field l i.query 1) l.scratch.base)) :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host call.pc
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ _ _ entry)
  refine ⟨⟨_,t,.totalItem path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | totalItem alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := item_abi links.item entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.status o.before.valid links.item entry child
    exact ⟨.totalItem call arg stable entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,result⟩

theorem loadId_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .loadId s) (guard : Guard p base initial s)
    (host : LoadBE.RISCV64.NodesHost (view p (load_beCall s base l.scratch.base)) (load_beCall s base l.scratch.base) (childPC base .load_be) code) :
    Total (Step c) (Audit c) .loadId s (Inv p base l i d code initial .identify) := by
  have call : Handoff p base l code initial s (load_beCall s base l.scratch.base) (childPC base .load_be) (sitePC base 36) :=
    loadId_handoff w.1
  have arg : LoadArgs l (load_beCall s base l.scratch.base) := loadId_args
  obtain ⟨h,clean,full,decoded,list,seq,root⟩ := w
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
    have rseq := loadId_count ret
    have rroot := loadId_root ret
    exact ⟨.loadId call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,list,rseq.trans seq,rroot.trans root,result⟩

theorem identify_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .identify s) (guard : Guard p base initial s)
    (host : RequestMatch.RISCV64.NodesHost code p (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match)) :
    Total (Step c) (Audit c) .identify s (Inv p base l i d code initial .matchTest) := by
  have call : Handoff p base l code initial s (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match) (sitePC base 41) :=
    identify_handoff w.1
  have arg : MatchArgs l i (request_matchCall s base (identifier i) l.scratch.base) := identify_args
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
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
    have rseq := identify_count ret
    have rroot := identify_root ret
    exact ⟨.identify call arg data entry child,pins,
      fun q hit => (same q hit).trans (clean q hit),
      full,decoded,list,rseq.trans seq,rroot.trans root,result⟩

theorem recordsField_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .recordsField s) (guard : Guard p base initial s)
    (host : FieldMapping p (msg_field_2Call s base l.scratch.base) i.query code) :
    Total (Step c) (Audit c) .recordsField s (Inv p base l i d code initial .present) := by
  have call : Handoff p base l code initial s (msg_field_2Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 28) :=
    recordsField_handoff w.1
  have arg : FieldArgs p l i.query 2 (msg_field_2Call s base l.scratch.base) := recordsField_args o w call
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have path := (msg_field_2_call guard h.pc h.work (o.aligned _)).1
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.recordsField path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | recordsField alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := field_abi links.field entry child
    obtain ⟨pins,setup⟩ := call.leaf ret
    have result := arg.returned links.field entry child
    have rseq := recordsField_count ret.1
    exact ⟨.recordsField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,rseq.trans seq,result⟩

end Discv5.OnNodes.RISCV64
