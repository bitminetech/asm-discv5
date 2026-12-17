import ImportedProofs.Discv5OnPong.ARM64ArgsA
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

variable {c : Driver l i d code initial}

theorem seqField_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .seqField s) (guard : Guard initial s)
    (host : FieldMapping (msg_fieldCall initial.pc s) i.query code) :
    Total (Step c) (Audit c) .seqField s (Inv l i d code initial .seqItem) := by
  have call : Handoff l code initial s (msg_fieldCall initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 13) :=
    seqField_handoff w.1
  have arg : FieldArgs l i.query 1 (msg_fieldCall initial.pc s) := seqField_args o w call
  obtain ⟨h,clean,full,input⟩ := w
  have path := msg_field_call o.entry (h.cursor o guard)
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ entry).1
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

theorem seqItem_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .seqItem s) (guard : Guard initial s)
    (host : ItemUInt.ARM64.PongMapping (item_uintCall initial.pc s) code) :
    Total (Step c) (Audit c) .seqItem s (Inv l i d code initial .seqTest) := by
  have call : Handoff l code initial s (item_uintCall initial.pc s) (childPC initial.pc .item_uint) (sitePC initial.pc 16) :=
    seqItem_handoff w.1
  have arg : ItemArgs l i.query 1 (item_uintCall initial.pc s) := seqItem_args o w call
  obtain ⟨h,clean,full,value⟩ := w
  have path := item_uint_call o.entry (h.cursor o guard)
  have stable : Unchanged l initial.mem (item_uintCall initial.pc s).mem :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ entry)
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

theorem loadId_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .loadId s) (guard : Guard initial s)
    (host : LoadBE.ARM64.PongHost (load_beCall initial.pc s) code) :
    Total (Step c) (Audit c) .loadId s (Inv l i d code initial .identify) := by
  have call : Handoff l code initial s (load_beCall initial.pc s) (childPC initial.pc .load_be) (sitePC initial.pc 21) :=
    loadId_handoff w.1
  have arg : LoadArgs l (load_beCall initial.pc s) := loadId_args w
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have path := load_be_call o.entry (h.cursor o guard)
  have data := (o.before.keep clean).keep call.setup.same
  have entry := load_entry o call arg host
  obtain ⟨t,ys,run,_⟩ := (links.load.termination _ _ entry)
  refine ⟨⟨_,t,.loadId path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | loadId alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := load_return entry child
    obtain ⟨pins,setup⟩ := call.leaf ⟨ret,(links.load.memorySafety _ _ _ _ entry child).2⟩
    have result := load_result data full arg entry child
    have rseq := loadId_regs ret
    exact ⟨.loadId call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,rseq.trans seq,result⟩

theorem identify_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .identify s) (guard : Guard initial s)
    (host : RequestMatch.ARM64.PongHost code (request_matchCall initial.pc s)) :
    Total (Step c) (Audit c) .identify s (Inv l i d code initial .matchTest) := by
  have call : Handoff l code initial s (request_matchCall initial.pc s) (childPC initial.pc .request_match) (sitePC initial.pc 26) :=
    identify_handoff w.1
  have arg : MatchArgs l i (request_matchCall initial.pc s) := identify_args w
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have path := request_match_call o.entry (h.cursor o guard)
  have data := (o.before.keep clean).keep call.setup.same
  have entry := match_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.lookup.termination _ entry)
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

theorem ipField_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .ipField s) (guard : Guard initial s)
    (host : FieldMapping (msg_field_4Call initial.pc s) i.query code) :
    Total (Step c) (Audit c) .ipField s (Inv l i d code initial .ipTest) := by
  have call : Handoff l code initial s (msg_field_4Call initial.pc s) (childPC initial.pc .msg_field) (sitePC initial.pc 31) :=
    ipField_handoff w.1
  have arg : FieldArgs l i.query 2 (msg_field_4Call initial.pc s) := ipField_args o w call
  obtain ⟨h,clean,selected,seq,req⟩ := w
  have path := msg_field_4_call o.entry (h.cursor o guard)
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ entry).1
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

end Discv5.OnPong.ARM64
