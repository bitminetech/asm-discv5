import ImportedProofs.Discv5LookupStart.ARM64Preserve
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

variable {u : State} {ys : List CandidateInsert.ARM64.Access}

theorem insert_return (ready : CandidateInsert.ARM64.Entry u) (run : CandidateInsert.ARM64.Completed u t ys) : Returned u t := by
  obtain ⟨pc,sp,live,saved⟩ := ARM64.discv5_candidate_insert.equal.abi u t ys ready run
  exact ⟨pc,sp,live,saved,CandidateInsert.ARM64.insert_fixed ready run⟩

theorem insert_frame (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45))
    (loans : Loans l k n u)
    (ready : CandidateInsert.ARM64.Entry u) (run : CandidateInsert.ARM64.Completed u t ys) :
    Mutation l (updates l k) u.mem t.mem ∧
    Retained l code u.mem t.mem := by
  have stable := (ARM64.discv5_candidate_insert.equal.memorySafety u t ys ready run).2.1
  have inside (a : Address) (hit : (updates l k).Contains a) : Reply.Data l a :=
    .inl ((lookup_inside o.space.valid k).2 a ((updates_inside o.space.valid k).2 a hit))
  have keep (q : Address) (protectedByte : borrow l code q ∨ Reply.Data l q)
      (miss : ¬ (updates l k).Contains q) :
      t.mem.read8 q = u.mem.read8 q := by
    apply Crypto.ARM64.Imported.read8_of_cell
    apply stable q
    rintro (stack | table)
    · exact (call.insert_stack o stack).separate o.envelope o.space protectedByte
    · rw [loans.patch] at table
      exact miss table
  refine ⟨fun q b => keep q (.inr b),?_⟩
  intro q b
  exact keep q (.inl b) fun hit => (o.space.text q (.inl b)).2 (.inr (inside q hit))

theorem insert_post (o : Start l i book d code initial)
    (parent : Scan l code initial k n (sitePC initial.pc 41) s) (call : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45))
    (data : Scanned l i book d (reserve l code) k n s.mem)
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (arg : InsertArgs l k n u) (ready : CandidateInsert.ARM64.Entry u) (run : CandidateInsert.ARM64.Completed u t ys) :
    Scan l code initial k n (sitePC initial.pc 45) t ∧
    Scanned l i book d (reserve l code) k (n+1) t.mem := by
  have before := call.setup.scanned data
  have loans := arg.loans before
  have answer := ARM64.discv5_candidate_insert.equal.reference u t ys ready run
  have filled := insert_entries before small hit loans.loc loans.node loans.identity answer
  obtain ⟨change,keep⟩ := insert_frame o call loans ready run
  exact ⟨(call.resume (insert_return ready run) keep).scan parent,before.insert filled change⟩

end Discv5.LookupStart.ARM64
