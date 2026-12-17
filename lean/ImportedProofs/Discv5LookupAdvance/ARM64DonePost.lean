import ImportedProofs.Discv5LookupAdvance.ARM64Publish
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

variable {u : State}

theorem done_return {ys : EmitDone.ARM64.Transcript} (entry : EmitDone.ARM64.Entry i.capacity u)
    (run : EmitDone.ARM64.Completed u t ys) : Returned u t := by
  obtain ⟨live,pc,sp,saved⟩ := ARM64.discv5_emit_done.equal.abi i.capacity u t ys entry run
  have kept := EmitDone.ARM64.lookup_fixed ARM64.discv5_action.equal ARM64.discv5_copy.equal
    ARM64.discv5_zero.equal entry run
  exact ⟨pc,sp,live,saved,kept⟩

theorem done_post {ys : EmitDone.ARM64.Transcript}
    (o : Start l i peers d code initial) (parent : Pinned l i code initial (sitePC initial.pc 67) s) (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71))
    (state : Emitting l i d code initial.mem s.mem)
    (facts : QueueData l i u)
    (entry : EmitDone.ARM64.Entry i.capacity u) (run : EmitDone.ARM64.Completed u t ys) :
    Pinned l i code initial (sitePC initial.pc 71) t ∧ Outcome l i peers d code initial.mem t.mem (reference i) ∧
      Publication l i code u.mem t.mem := by
  have ready := state.ready.keep call.setup
  have result := ARM64.discv5_emit_done.equal.reference i.capacity u t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume o.space (done_return entry run) (publish_text ready write)
  exact ⟨pass.pins parent,state.done call.setup write,write⟩

end Discv5.LookupAdvance.ARM64
