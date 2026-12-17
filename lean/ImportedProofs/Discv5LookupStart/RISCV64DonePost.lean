import ImportedProofs.Discv5LookupStart.RISCV64Publish
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

variable {u : Machine}

theorem done_return {ys : EmitDone.RISCV64.Transcript} (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
    (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) : Returned u t := by
  obtain ⟨pc,sp,saved⟩ := RISCV64.discv5_emit_done.equal.abi p i.capacity u (childPC base .emit_done) t ys entry run
  have kept := EmitDone.RISCV64.lookup_fixed entry run
  exact ⟨pc,sp,saved,kept⟩

theorem full_ready (o : Start p base l i book d code initial) (parent : Pinned p base l code initial (sitePC base 26) s)
    (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30))
    (stable : LookupAdvance.Unchanged l (ramView p initial) (ramView p s)) :
    ReadyDone l i d code (source initial) (ramView p u) := by
  have keep : LookupAdvance.Unchanged l (ramView p initial) (ramView p u) :=
    fun q b => (call.setup.same q b).trans (stable q b)
  refine ⟨o.envelope,o.space,(keep.next o.before.state).data,?_,o.cap,o.used⟩
  intro j hj
  apply Eq.trans _ (o.before.target j hj)
  rcases o.input.input _ (mem_byte o.input.valid hj) with data | text
  · exact keep _ (.inl data)
  · exact (call.setup _ (.inl (.inl text))).trans (parent.text o _ text)

theorem done_post {ys : EmitDone.RISCV64.Transcript}
    (o : Start p base l i book d code initial) (parent : Pinned p base l code initial (sitePC base 26) s) (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30))
    (ready : ReadyDone l i d code (source initial) (ramView p u))
    (stable : LookupAdvance.Unchanged l (ramView p initial) (ramView p s)) (fullTable : vacant i = none)
    (facts : QueueData p l i initial u)
    (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done)) (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) :
    Pinned p base l code initial (sitePC base 30) t ∧ Outcome l i book d code (ramView p initial) (ramView p t) (reference i) ∧
      Publication l i code (ramView p u) (ramView p t) := by
  have result := RISCV64.discv5_emit_done.equal.reference p i.capacity u (childPC base .emit_done) t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume (done_return entry run) (publish_text ready write)
  rw [reference,fullTable]
  exact ⟨pass.pins parent,.full (fun q b => (call.setup.same q b).trans (stable q b)) write,write⟩

end Discv5.LookupStart.RISCV64
