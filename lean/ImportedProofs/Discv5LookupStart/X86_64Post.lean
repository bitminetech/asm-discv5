import ImportedProofs.Discv5LookupStart.X86_64Fixed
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

variable {u : Cpu} {a : CandidateInsert.X86_64.Authority} {ys : List CandidateInsert.X86_64.Access}

theorem insert_frame (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39))
    (loans : Loans l k n u)
    (ready : CandidateInsert.X86_64.Entry a u) (run : CandidateInsert.X86_64.Completed u t ys) :
    Mutation l (updates l k) (byteView u.mem) (byteView t.mem) ∧
    Retained l code (byteView u.mem) (byteView t.mem) := by
  have stable := (X86_64.discv5_candidate_insert.equal.memorySafety a u t ys ready run).2
  have inside (a : Address) (hit : (updates l k).Contains a) : Reply.Data l a :=
    .inl ((lookup_inside o.space.valid k).2 a ((updates_inside o.space.valid k).2 a hit))
  have keep (q : Address) (protectedByte : borrow l code q ∨ Reply.Data l q)
      (miss : ¬ (updates l k).Contains q) :
      (byteView t.mem).read8 q = (byteView u.mem).read8 q := by
    exact stable q (fun stack => (call.insert_stack o stack).1.separate o.envelope o.space protectedByte)
      (by rw [loans.patch]; exact miss)
  refine ⟨fun q b => keep q (.inr b),?_⟩
  intro q b
  exact keep q (.inl b) fun hit => (o.space.text q (.inl b)).2 (.inr (inside q hit))

theorem insert_post (o : Start l i book d code initial)
    (parent : Scan l code initial k n (sitePC initial.rip 35) s) (call : Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39))
    (data : Scanned l i book d (reserve l code) k n (byteView s.mem))
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (arg : InsertArgs l k n u) (ready : CandidateInsert.X86_64.Entry a u) (run : CandidateInsert.X86_64.Completed u t ys) :
    Scan l code initial k n (sitePC initial.rip 39) t ∧
    Scanned l i book d (reserve l code) k (n+1) (byteView t.mem) := by
  have before := call.setup.scanned data
  have loans := arg.loans before
  have answer := X86_64.discv5_candidate_insert.equal.reference a u t ys ready run
  have filled := insert_entries before small hit loans.loc loans.node loans.identity answer
  obtain ⟨change,keep⟩ := insert_frame o call loans ready run
  exact ⟨(call.resume (insert_return ready run) keep).scan parent,before.insert filled change⟩

end Discv5.LookupStart.X86_64
