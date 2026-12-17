import ImportedProofs.Discv5RequestEnd.ARM64Handoff
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem approach_find (o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.pc 14) s)
    (guard : Guard initial s) :
    let u := node_findCall initial.pc s
    Replay initial.pc (continuation initial) s (node_findEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17) ∧ FindArgs l initial u :=
  ⟨node_find_call o.entry (h.cursor o guard),find_handoff o h⟩

theorem approach_remove (o : Start l i book d code initial) (h : Located l code initial q (sitePC initial.pc 34) s)
    (guard : Guard initial s) :
    let u := node_removeCall initial.pc s
    Replay initial.pc (continuation initial) s (node_removeEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37) ∧ RemoveArgs l q u :=
  ⟨node_remove_call o.entry (h.toPinned.cursor o guard),remove_handoff o h⟩

theorem approach_search (o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.pc 52) s)
    (guard : Guard initial s) :
    let u := candidate_findCall initial.pc s
    Replay initial.pc (continuation initial) s (candidate_findEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55) ∧ SearchArgs l k initial u :=
  ⟨candidate_find_call o.entry (h.toPinned.cursor o guard),search_handoff o h⟩

theorem approach_launch (o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.pc 61) s)
    (guard : Guard initial s) :
    let u := lookup_advanceCall initial.pc s
    Replay initial.pc (continuation initial) s (lookup_advanceEvents initial.pc) u ∧
      Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 64) ∧ LaunchArgs l k u :=
  ⟨lookup_advance_call o.entry (h.toPinned.cursor o guard),launch_handoff o h⟩

end Discv5.RequestEnd.ARM64
