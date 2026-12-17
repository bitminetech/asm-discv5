import ImportedProofs.Discv5LookupStart.RISCV64Fixed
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

variable {u : Machine} {ys : List CandidateInsert.RISCV64.Access}

theorem insert_frame (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52))
    (loans : Loans p l k n u)
    (ready : CandidateInsert.RISCV64.Entry p u (childPC base .candidate_insert)) (run : CandidateInsert.RISCV64.Completed (childPC base .candidate_insert) u t ys) :
    Mutation l (updates l k) (ramView p u) (ramView p t) ∧
    Retained l code (ramView p u) (ramView p t) := by
  have stable := (RISCV64.discv5_candidate_insert.equal.memorySafety p u (childPC base .candidate_insert) t ys ready run).2.2
  have inside (a : Address) (hit : (updates l k).Contains a) : Reply.Data l a :=
    .inl ((lookup_inside o.space.valid k).2 a ((updates_inside o.space.valid k).2 a hit))
  have keep (q : Address) (protectedByte : borrow l code q ∨ Reply.Data l q)
      (miss : ¬ (updates l k).Contains q) :
      (ramView p t).read8 q = (ramView p u).read8 q := by
    have area : Reply.footprint l (reserve l code) q :=
      protectedByte.elim (fun b => .inl (.inl b)) fun b => (o.space.data b).1
    have frame := stable (p.physical q) (by
      rintro ⟨b,hb,same⟩
      have cases : Below l b ∨ (updates l k).Contains b := by
        rcases hb with one | two | table
        · exact .inl (call.insert_stack o (.inl one))
        · exact .inl (call.insert_stack o (.inr two))
        · rw [loans.patch] at table
          exact .inr table
      have owned := cases.elim (fun h => h.area o.envelope o.space)
        (fun h => (o.space.data (inside b h)).1)
      have id := o.linear.unique q b area owned same.symm
      subst b
      exact cases.elim (fun h => h.separate o.envelope o.space protectedByte) miss)
    exact congrArg (fun v => Option.getD v 0) frame
  refine ⟨fun q b => keep q (.inr b),?_⟩
  intro q b
  exact keep q (.inl b) fun hit => (o.space.text q (.inl b)).2 (.inr (inside q hit))

theorem insert_post (o : Start p base l i book d code initial)
    (parent : Scan p base l code initial k n (sitePC base 48) s) (call : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52))
    (data : Scanned l i book d (reserve l code) k n (ramView p s))
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (arg : InsertArgs l k n u) (ready : CandidateInsert.RISCV64.Entry p u (childPC base .candidate_insert)) (run : CandidateInsert.RISCV64.Completed (childPC base .candidate_insert) u t ys) :
    Scan p base l code initial k n (sitePC base 52) t ∧
    Scanned l i book d (reserve l code) k (n+1) (ramView p t) := by
  have before := call.setup.scanned data
  have loans := arg.loans before
  have answer := RISCV64.discv5_candidate_insert.equal.reference p u (childPC base .candidate_insert) t ys ready run
  have filled := insert_entries before small hit loans.loc loans.node loans.identity answer
  obtain ⟨change,keep⟩ := insert_frame o call loans ready run
  exact ⟨(call.resume (insert_return ready run) keep).scan parent,before.insert filled change⟩

end Discv5.LookupStart.RISCV64
