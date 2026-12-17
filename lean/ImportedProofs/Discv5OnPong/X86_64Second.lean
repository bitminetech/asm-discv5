import ImportedProofs.Discv5OnPong.X86_64ArgsB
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

variable {c : Driver l i d code initial}

theorem portField_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .portField s) (guard : Guard initial s)
    (host : FieldMapping auth (msg_field_5Call initial.rip s) i.query code) :
    Total (Step c) (Audit auth c) .portField s (Inv l i d code initial .portItem) := by
  have call : Handoff l code initial s (msg_field_5Call initial.rip s) (childPC initial.rip .msg_field) (sitePC initial.rip 45) :=
    portField_handoff o w.1
  have arg : FieldArgs l i.query 3 (msg_field_5Call initial.rip s) := portField_args o w call
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size⟩ := w
  have path := msg_field_5_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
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

theorem portItem_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .portItem s) (guard : Guard initial s)
    (host : ItemUInt.X86_64.PongMapping (itemAuthority auth) (item_uint_6Call initial.rip s) code) :
    Total (Step c) (Audit auth c) .portItem s (Inv l i d code initial .portTest) := by
  have call : Handoff l code initial s (item_uint_6Call initial.rip s) (childPC initial.rip .item_uint) (sitePC initial.rip 48) :=
    portItem_handoff o w.1
  have arg : ItemArgs l i.query 3 (item_uint_6Call initial.rip s) := portItem_args o w call
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,value⟩ := w
  have path := item_uint_6_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have stable : Unchanged l (byteView initial.mem) (byteView (item_uint_6Call initial.rip s).mem) :=
    fun q hit => (call.setup.same q hit).trans (clean q hit)
  have entry := arg.enter o host
  obtain ⟨t,ys,run,_⟩ := (links.item.termination _ _ entry)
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

end Discv5.OnPong.X86_64
