import ImportedProofs.Discv5OnPong.X86_64ArgsC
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

theorem retire_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .retire s) (guard : Guard initial s)
    (host : RequestEnd.X86_64.PongHost auth (c.retire (request_endCall initial.rip s))) :
    Total (Step c) (Audit auth c) .retire s (Inv l i d code initial .find) := by
  have call : Handoff l code initial s (request_endCall initial.rip s) (childPC initial.rip .request_end) (sitePC initial.rip 80) :=
    retire_handoff o w.1
  have arg : EndArgs l (indexOf i) (request_endCall initial.rip s) := retire_args w
  obtain ⟨h,selected,seq,req,published⟩ := w
  have path := request_end_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have entry := end_entry o call arg published selected.hit host
  obtain ⟨ys,t,run⟩ := (links.finish.termination _ _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.retire path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | retire alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := links.finish.abi _ _ _ _ _ _ _ _ entry _ _ child
    obtain ⟨pins,closed⟩ := end_post o call published entry child
    obtain ⟨rseq,rrequest⟩ := retire_regs ret
    exact ⟨.retire call arg entry child,pins,selected,rseq.trans seq,closed,rrequest.trans req⟩

theorem request_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .request s) (guard : Guard initial s)
    (host : RequestStart.X86_64.LookupHost auth (c.request (request_startCall initial.rip s))) :
    Total (Step c) (Audit auth c) .request s (Inv l i d code initial .leave) := by
  have call : Handoff l code initial s (request_startCall initial.rip s) (childPC initial.rip .request_start) (sitePC initial.rip 94) :=
    request_handoff o w.1
  have arg : RefreshArgs l (peerOf i) (request_startCall initial.rip s) := request_args w
  obtain ⟨h,selected,closed,update,peer⟩ := w
  have path := request_start_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have entry := refresh_entry o call arg closed selected update host
  obtain ⟨ys,t,run⟩ := (links.start.termination _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.request path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | request alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    obtain ⟨pins,result⟩ := refresh_post o call closed selected update entry child
    exact ⟨.request call arg entry child,pins,result⟩

end Discv5.OnPong.X86_64
