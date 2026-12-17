import ImportedProofs.Discv5OnNodes.X86_64Recall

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

variable {c : Driver l i d code initial}

theorem totalField_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .totalField s) (guard : Guard initial s)
    (host : FieldMapping auth (msg_fieldCall initial.rip s) i.query code) :
    Total (Step c) (Audit auth c) .totalField s (Inv l i d code initial .totalItem) := by
  have call : Handoff l code initial s (msg_fieldCall initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 12) :=
    totalField_handoff o w.1
  have arg : FieldArgs l i.query 1 (msg_fieldCall initial.rip s) := totalField_args o w call
  obtain ⟨h,clean,full,input⟩ := w
  have path := msg_field_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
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

theorem totalItem_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .totalItem s) (guard : Guard initial s)
    (host : ItemUInt.X86_64.NodesMapping (itemAuthority auth) (item_uintCall initial.rip s) code) :
    Total (Step c) (Audit auth c) .totalItem s (Inv l i d code initial .totalTest) := by
  have call : Handoff l code initial s (item_uintCall initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 15) :=
    totalItem_handoff o w.1
  have arg : ItemArgs l i.query 1 (item_uintCall initial.rip s) := totalItem_args o w call
  obtain ⟨h,clean,full,value⟩ := w
  have path := item_uint_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have stable : Unchanged l (byteView initial.mem) (byteView (item_uintCall initial.rip s).mem) :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ _ entry)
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

theorem loadId_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .loadId s) (guard : Guard initial s)
    (host : LoadBE.X86_64.NodesHost (loadGrant auth) (load_beCall initial.rip s) code) :
    Total (Step c) (Audit auth c) .loadId s (Inv l i d code initial .identify) := by
  have call : Handoff l code initial s (load_beCall initial.rip s) (childPC initial.rip .load_be) (sitePC initial.rip 29) :=
    loadId_handoff o w.1
  have arg : LoadArgs l (load_beCall initial.rip s) := loadId_args w
  obtain ⟨h,clean,full,decoded,list,seq,root⟩ := w
  have path := load_be_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have data := (o.before.keep clean).keep call.setup.same
  have entry := load_entry o call arg host
  obtain ⟨t,ys,run,_⟩ := (links.load.termination _ _ _ entry)
  refine ⟨⟨_,t,.loadId path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | loadId alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := load_return entry child
    obtain ⟨pins,setup⟩ := call.leaf ⟨ret,(links.load.memorySafety _ _ _ _ _ entry child).2⟩
    have result := load_result data full arg entry child
    obtain ⟨rseq,rroot⟩ := Setup_words o setup
    exact ⟨.loadId call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,list,rseq.trans seq,rroot.trans root,result⟩

theorem identify_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .identify s) (guard : Guard initial s)
    (host : RequestMatch.X86_64.NodesHost code (matchGrant auth) (request_matchCall initial.rip s)) :
    Total (Step c) (Audit auth c) .identify s (Inv l i d code initial .matchTest) := by
  have call : Handoff l code initial s (request_matchCall initial.rip s) (childPC initial.rip .request_match) (sitePC initial.rip 34) :=
    identify_handoff o w.1
  have arg : MatchArgs l i (request_matchCall initial.rip s) := identify_args w
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have path := request_match_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have data := (o.before.keep clean).keep call.setup.same
  have entry := match_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.lookup.termination _ _ entry)
  refine ⟨⟨_,t,.identify path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | identify alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    obtain ⟨pins,result,same⟩ := match_post o call arg data entry child
    obtain ⟨rseq,rroot⟩ := Setup_words o (call.setup.trans (match_frame o call entry child))
    exact ⟨.identify call arg data entry child,pins,
      fun q hit => (same q hit).trans (clean q hit),
      full,decoded,list,rseq.trans seq,rroot.trans root,result⟩

theorem recordsField_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .recordsField s) (guard : Guard initial s)
    (host : FieldMapping auth (msg_field_2Call initial.rip s) i.query code) :
    Total (Step c) (Audit auth c) .recordsField s (Inv l i d code initial .present) := by
  have call : Handoff l code initial s (msg_field_2Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 21) :=
    recordsField_handoff o w.1
  have arg : FieldArgs l i.query 2 (msg_field_2Call initial.rip s) := recordsField_args o w call
  obtain ⟨h,clean,full,decoded,seq⟩ := w
  have path := msg_field_2_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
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
    have rseq := (Setup_words o setup).1
    exact ⟨.recordsField call arg entry child,pins,
      fun q hit => (setup.same q hit).trans (clean q hit),
      full,decoded,rseq.trans seq,result⟩

end Discv5.OnNodes.X86_64
