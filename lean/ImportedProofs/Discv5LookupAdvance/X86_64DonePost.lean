import ImportedProofs.Discv5LookupAdvance.X86_64Publish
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

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem done_return {ys : EmitDone.X86_64.Transcript} (entry : EmitDone.X86_64.Entry auth i.capacity u)
    (run : EmitDone.X86_64.Completed u t ys) : Returned u t := by
  obtain ⟨live,pc,sp,saved⟩ := X86_64.discv5_emit_done.equal.abi auth i.capacity u t ys entry run
  have kept := EmitDone.X86_64.lookup_fixed X86_64.discv5_action.equal X86_64.discv5_copy.equal
    X86_64.discv5_zero.equal entry run
  refine ⟨pc,sp,live,?_,kept⟩
  exact ⟨saved .rbx (by simp),saved .rbp (by simp),saved .r12 (by simp),
    saved .r13 (by simp),saved .r14 (by simp),saved .r15 (by simp)⟩

theorem done_post {ys : EmitDone.X86_64.Transcript}
    (o : Start l i peers d code initial) (parent : Pinned l i code initial (sitePC initial.rip 63) s) (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67))
    (state : Emitting l i d code (byteView initial.mem) (byteView s.mem))
    (facts : QueueData l i u)
    (entry : EmitDone.X86_64.Entry auth i.capacity u) (run : EmitDone.X86_64.Completed u t ys) :
    Pinned l i code initial (sitePC initial.rip 67) t ∧ Outcome l i peers d code (byteView initial.mem) (byteView t.mem) (reference i) ∧
      Publication l i code (byteView u.mem) (byteView t.mem) := by
  have ready := state.ready.keep call.setup
  have result := X86_64.discv5_emit_done.equal.reference auth i.capacity u t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume o.space (done_return entry run) (publish_text ready write)
  exact ⟨pass.pins parent,state.done call.setup write,write⟩

end Discv5.LookupAdvance.X86_64
