import ImportedProofs.Discv5LookupStart.X86_64Publish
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

open LookupAdvance (targetByte)

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem done_return {ys : EmitDone.X86_64.Transcript} (entry : EmitDone.X86_64.Entry auth i.capacity u)
    (run : EmitDone.X86_64.Completed u t ys) : Returned u t := by
  obtain ⟨live,pc,sp,saved⟩ := X86_64.discv5_emit_done.equal.abi auth i.capacity u t ys entry run
  have kept := EmitDone.X86_64.lookup_fixed X86_64.discv5_action.equal X86_64.discv5_copy.equal
    X86_64.discv5_zero.equal entry run
  refine ⟨pc,sp,live,?_,kept⟩
  exact ⟨saved .rbx (by simp),saved .rbp (by simp),saved .r12 (by simp),
    saved .r13 (by simp),saved .r14 (by simp),saved .r15 (by simp)⟩

theorem full_ready (o : Start l i book d code initial) (parent : Pinned l code initial (sitePC initial.rip 17) s)
    (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21))
    (stable : LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)) :
    ReadyDone l i d code (source initial) (byteView u.mem) := by
  have keep : LookupAdvance.Unchanged l (byteView initial.mem) (byteView u.mem) :=
    fun q b => (call.setup.same q b).trans (stable q b)
  refine ⟨o.envelope,o.space,(keep.next o.before.state).data,?_,o.cap,o.used⟩
  intro j hj
  apply Eq.trans _ (o.before.target j hj)
  rcases o.input.input _ (mem_byte o.input.valid hj) with data | text
  · exact keep _ (.inl data)
  · exact (call.setup _ (.inl (.inl text))).trans (parent.text o _ text)

theorem done_post {ys : EmitDone.X86_64.Transcript}
    (o : Start l i book d code initial) (parent : Pinned l code initial (sitePC initial.rip 17) s) (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21))
    (ready : ReadyDone l i d code (source initial) (byteView u.mem))
    (stable : LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)) (fullTable : vacant i = none)
    (facts : QueueData l i initial u)
    (entry : EmitDone.X86_64.Entry auth i.capacity u) (run : EmitDone.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 21) t ∧ Outcome l i book d code (byteView initial.mem) (byteView t.mem) (reference i) ∧
      Publication l i code (byteView u.mem) (byteView t.mem) := by
  have result := X86_64.discv5_emit_done.equal.reference auth i.capacity u t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume (done_return entry run) (publish_text ready write)
  rw [reference,fullTable]
  exact ⟨pass.pins parent,.full (fun q b => (call.setup.same q b).trans (stable q b)) write,write⟩

end Discv5.LookupStart.X86_64
