import ImportedProofs.Discv5LookupAdvance.ARM64Ending
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

theorem emit_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .emit s) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+40) 8 = true)
    (host : DoneMapping i.capacity (emit_doneCall initial.pc i.found s) code) :
    Total (Step c) (Audit c) .done s (Inv l i peers d code initial .leave) := by
  obtain ⟨parent,pending⟩ := w
  have path := emit_approach o parent guard pending grant
  let u := emit_doneCall initial.pc i.found s
  obtain ⟨call,regs⟩ := emit_handoff o parent
  have ready := pending.ready.keep call.setup
  have facts := queue_data regs ready
  have entry := done_entry o call facts ready host
  obtain ⟨t,ys,run,_⟩ := ARM64.discv5_emit_done.equal.termination i.capacity u entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,publication⟩ := done_post o parent call pending facts entry child
    exact ⟨.done call facts entry child publication,ret,out⟩

end Discv5.LookupAdvance.ARM64
