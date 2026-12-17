import ImportedProofs.Discv5LookupStart.ARM64Publish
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

open LookupAdvance (targetByte)

variable {u : State}

theorem done_return {ys : EmitDone.ARM64.Transcript} (entry : EmitDone.ARM64.Entry i.capacity u)
    (run : EmitDone.ARM64.Completed u t ys) : Returned u t := by
  obtain ⟨live,pc,sp,saved⟩ := ARM64.discv5_emit_done.equal.abi i.capacity u t ys entry run
  have kept := EmitDone.ARM64.lookup_fixed ARM64.discv5_action.equal ARM64.discv5_copy.equal
    ARM64.discv5_zero.equal entry run
  exact ⟨pc,sp,live,saved,kept⟩

theorem full_ready (o : Start l i book d code initial) (parent : Pinned l code initial (sitePC initial.pc 21) s)
    (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25))
    (stable : LookupAdvance.Unchanged l initial.mem s.mem) :
    ReadyDone l i d code (source initial) u.mem := by
  have keep : LookupAdvance.Unchanged l initial.mem u.mem :=
    fun q b => (call.setup.same q b).trans (stable q b)
  refine ⟨o.envelope,o.space,(keep.next o.before.state).data,?_,o.cap,o.used⟩
  intro j hj
  apply Eq.trans _ (o.before.target j hj)
  rcases o.input.input _ (mem_byte o.input.valid hj) with data | text
  · exact keep _ (.inl data)
  · exact (call.setup _ (.inl (.inl text))).trans (parent.text o _ text)

theorem done_post {ys : EmitDone.ARM64.Transcript}
    (o : Start l i book d code initial) (parent : Pinned l code initial (sitePC initial.pc 25) s) (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25))
    (ready : ReadyDone l i d code (source initial) u.mem)
    (stable : LookupAdvance.Unchanged l initial.mem s.mem) (fullTable : vacant i = none)
    (facts : QueueData l i initial u)
    (entry : EmitDone.ARM64.Entry i.capacity u) (run : EmitDone.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 25) t ∧ Outcome l i book d code initial.mem t.mem (reference i) ∧
      Publication l i code u.mem t.mem := by
  have result := ARM64.discv5_emit_done.equal.reference i.capacity u t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume (done_return entry run) (publish_text ready write)
  rw [reference,fullTable]
  exact ⟨pass.pins parent,.full (fun q b => (call.setup.same q b).trans (stable q b)) write,write⟩

end Discv5.LookupStart.ARM64
