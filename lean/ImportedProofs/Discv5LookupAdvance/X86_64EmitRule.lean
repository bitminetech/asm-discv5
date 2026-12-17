import ImportedProofs.Discv5LookupAdvance.X86_64Ending
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

theorem emit_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .emit s) (guard : Guard initial s)
    (host : DoneMapping (doneGrant auth) (emit_doneCall initial.rip i.found s) code) :
    Total (Step c) (Audit auth c) .done s (Inv l i peers d code initial .leave) := by
  obtain ⟨parent,pending⟩ := w
  have path := emit_approach o parent guard pending
  let u := emit_doneCall initial.rip i.found s
  obtain ⟨call,regs⟩ := emit_handoff o parent
  have ready := pending.ready.keep call.setup
  have facts := queue_data regs ready
  have entry := done_entry o parent call facts ready host
  obtain ⟨t,ys,run,_⟩ := X86_64.discv5_emit_done.equal.termination (doneGrant auth) i.capacity u entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,publication⟩ := done_post o parent call pending facts entry child
    exact ⟨.done call facts entry child publication,ret,out⟩

end Discv5.LookupAdvance.X86_64
