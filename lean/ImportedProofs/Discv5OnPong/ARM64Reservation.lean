import ImportedProofs.Discv5OnPong.ARM64ArgsB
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

theorem reserve_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .reserve s) (guard : Guard initial s)
    (host : Action.ARM64.PongHost code (actionCall initial.pc s)) :
    Total (Step c) (Audit c) .reserve s (Inv l i d code initial .room) := by
  have call : Handoff l code initial s (actionCall initial.pc s) (childPC initial.pc .action) (sitePC initial.pc 55) :=
    reserve_handoff w.1
  have arg : ActionArgs l (actionCall initial.pc s) := reserve_args w
  obtain ⟨h,clean,selected,seq,req,loc,len,ptr,size,port⟩ := w
  have path := action_call o.entry (h.cursor o guard)
  have data := (o.before.keep clean).keep call.setup.same
  have entry := action_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.action.termination _ _ entry)
  refine ⟨⟨_,t,.reserve path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | reserve alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := action_return entry child
    obtain ⟨pins,borrowed,result⟩ := action_post o call arg data entry child
    obtain ⟨rseq,rrequest,rptr,rsize,rport⟩ := reserve_regs ret
    refine ⟨.reserve call arg data entry child,pins,selected,rseq.trans seq,rrequest.trans req,
      loc,len,rptr.trans ptr,rsize.trans size,rport.trans port,?_⟩
    rcases result with ⟨addr,ok⟩ | ⟨addr,short,unchanged⟩
    · exact .inl ⟨addr,⟨⟨ok.changed.room,ok.changed.used,fun q hit a b =>
        (ok.changed.untouched q hit a b).trans (clean q hit)⟩,ok.bytes⟩⟩
    · exact .inr ⟨addr,Nat.not_le.mpr short,fun q hit =>
        (unchanged q hit).trans (clean q hit)⟩

end Discv5.OnPong.ARM64
