import ImportedProofs.Discv5LookupStart.RISCV64DoneEntry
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

theorem published_bytes {ticket : Action.Reservation}
    (facts : QueueData p l i initial u) (ready : ReadyDone l i d code (source initial) (ramView p u))
    (record : EmitDone.RISCV64.Published p u ⟨ticket,EmitDone.RISCV64.targetContents p u,0⟩ t) :
    Published l i ⟨ticket,targetByte i.target,0⟩ (ramView p t) := by
  obtain ⟨_,out,used⟩ := facts.areas ready
  unfold EmitDone.RISCV64.Published at record
  rw [out,used] at record
  obtain ⟨count,header,peer,found⟩ := record
  rw [← view_word] at count found
  exact ⟨count,header,fun k hk => (peer k hk).trans (facts.contents k hk),found⟩

theorem Handoff.away_private (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30)) (o : Start p base l i book d code initial)
    {q : Address} (area : footprint l code q) (outside : ¬Below l q) :
    ¬ EmitDone.RISCV64.privatePhysical p u (p.physical q) := by
  rintro ⟨z,hit,eq⟩
  have temp := call.nested o hit
  have owned : footprint l code z := temp.area o.envelope o.space
  have same := o.linear.unique z q owned area eq
  exact outside (same ▸ temp)

theorem QueueData.away_output (facts : QueueData p l i initial u)
    (o : Start p base l i book d code initial) (ready : ReadyDone l i d code (source initial) (ramView p u))
    (alloc : completion i ≠ none) {q : Address}
    (area : footprint l code q) (free : ¬(outputArea l i).Contains q) (count : ¬(usedArea l).Contains q) :
    ¬ EmitDone.RISCV64.outputPhysical p u (p.physical q) := by
  rintro ⟨z,hit,eq⟩
  obtain ⟨_,out,used⟩ := facts.areas ready
  rw [out,used] at hit
  have action : l.actions.Contains z := hit.elim ((ready.out_inside alloc).2 z) (ready.used_inside.2 z)
  have owned : footprint l code z := (LookupAdvance.data_region o.space (.inr (.inr action))).1
  have same := o.linear.unique z q owned area eq
  subst z
  exact hit.elim free count

theorem publication (o : Start p base l i book d code initial) (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30))
    (facts : QueueData p l i initial u) (ready : ReadyDone l i d code (source initial) (ramView p u))
    (answer : EmitDone.RISCV64.Result p u t) :
    Publication l i code (ramView p u) (ramView p t) := by
  unfold EmitDone.RISCV64.Result EmitDone.RISCV64.expected at answer
  rw [facts.capacity,facts.count,facts.ticket] at answer
  unfold Publication completion
  unfold EmitDone.reference at answer ⊢
  cases h : Action.reference i.capacity i.used EmitDone.length EmitDone.kind with
  | none =>
    rw [h] at answer
    intro q area miss
    have same := answer (p.physical q) (call.away_private o area miss)
    exact congrArg (fun v => Option.getD v 0) same
  | some ticket =>
    rw [h] at answer
    refine ⟨published_bytes facts ready answer.1,?_⟩
    intro q area miss free count
    have alloc : completion i ≠ none := by
      rw [completion,EmitDone.reference,h]
      simp
    have same := answer.2 (p.physical q) (call.away_private o area miss)
      (facts.away_output o ready alloc area free count)
    exact congrArg (fun v => Option.getD v 0) same

end Discv5.LookupStart.RISCV64
