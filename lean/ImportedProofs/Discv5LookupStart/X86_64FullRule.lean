import ImportedProofs.Discv5LookupStart.X86_64Ending
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem done_rule (o : Start l i book d code initial) (fullTable : vacant i = none)
    (w : Inv l i book d code initial (.search 4) s) (guard : Guard initial s)
    (host : DoneMapping (LookupAdvance.X86_64.doneGrant auth) (emit_doneCall initial.rip s) code) :
    Total (Step c) (Audit auth c) .done s (Inv l i book d code initial .finish) := by
  obtain ⟨parent,_,stable⟩ := w
  obtain ⟨path,called,arg⟩ := approach_emit o parent.toPinned guard
  rw [parent.sp] at path
  have ready := full_ready o parent.toPinned called stable
  have facts := queue_data arg ready
  have entry := done_entry o parent.toPinned called facts ready host
  obtain ⟨t,ys,run,_⟩ := X86_64.discv5_emit_done.equal.termination _ _ _ entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,_⟩ := done_post o parent.toPinned called ready stable fullTable facts entry child
    exact ⟨.done called arg facts entry child,ret,out⟩
end Discv5.LookupStart.X86_64
