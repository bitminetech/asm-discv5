import ImportedProofs.Discv5LookupStart.ARM64Handoff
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

theorem approach_emit (o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.pc 21) s)
    (guard : Guard initial s) :
    let u := emit_doneCall initial.pc s
    Replay initial.pc (continuation initial) s (emit_doneEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25) ∧ DoneArgs l initial u :=
  ⟨emit_done_call o.entry (h.cursor o guard),emit_handoff o h⟩

theorem approach_zero (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 26) s)
    (guard : Guard initial s) :
    let u := zeroCall initial.pc s
    Replay initial.pc (continuation initial) s (zeroEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29) ∧ ZeroArgs l k u :=
  ⟨zero_call o.entry (h.toPinned.cursor o guard),zero_handoff o h⟩

theorem approach_copy (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 29) s)
    (guard : Guard initial s) :
    let u := copyCall initial.pc s
    Replay initial.pc (continuation initial) s (copyEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33) ∧ CopyArgs l k initial u :=
  ⟨copy_call o.entry (h.toPinned.cursor o guard),copy_handoff o h⟩

theorem approach_insert (o : Start l i book d code initial) (h : Scan l code initial k n (sitePC initial.pc 41) s)
    (guard : Guard initial s) :
    let u := candidate_insertCall initial.pc s
    Replay initial.pc (continuation initial) s (candidate_insertEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45) ∧ InsertArgs l k n u :=
  ⟨candidate_insert_call o.entry (h.toPinned.cursor o guard),insert_handoff o h⟩

theorem approach_launch (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 48) s)
    (guard : Guard initial s) :
    let u := lookup_advanceCall initial.pc s
    Replay initial.pc (continuation initial) s (lookup_advanceEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51) ∧ LaunchArgs l k u :=
  ⟨lookup_advance_call o.entry (h.toPinned.cursor o guard),launch_handoff o h⟩

end Discv5.LookupStart.ARM64
