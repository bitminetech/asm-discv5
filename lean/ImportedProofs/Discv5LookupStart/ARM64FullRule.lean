import ImportedProofs.Discv5LookupStart.ARM64Ending
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem done_rule (o : Start l i book d code initial) (fullTable : vacant i = none)
    (w : Inv l i book d code initial (.search 4) s) (guard : Guard initial s)
    (host : DoneMapping i.capacity (emit_doneCall initial.pc s) code) :
    Total (Step c) (Audit c) .done s (Inv l i book d code initial .finish) := by
  obtain ⟨parent,_,stable⟩ := w
  obtain ⟨path,called,arg⟩ := approach_emit o parent.toPinned guard
  have ready := full_ready o parent.toPinned called stable
  have facts := queue_data arg ready
  have entry := done_entry o called facts ready host
  obtain ⟨t,ys,run,_⟩ := ARM64.discv5_emit_done.equal.termination _ _ entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,_⟩ := done_post o parent.toPinned called ready stable fullTable facts entry child
    exact ⟨.done called arg facts entry child,ret,out⟩
end Discv5.LookupStart.ARM64
