import ImportedProofs.Discv5RequestEnd.ARM64Pass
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

open LookupStart (Setup)

structure FindArgs (l : Layout) (initial : State) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (source initial)

theorem find_handoff (_o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.pc 14) s) :
    let u := node_findCall initial.pc s
    Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17) ∧
      FindArgs l initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.target⟩⟩

structure RemoveArgs (l : Layout) (q : Address) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = q

theorem remove_handoff (_o : Start l i book d code initial) (h : Located l code initial q (sitePC initial.pc 34) s) :
    let u := node_removeCall initial.pc s
    Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37) ∧
      RemoveArgs l q u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.loc⟩⟩

structure SearchArgs (l : Layout) (k : Fin 4) (initial : State) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = (lookupArea l k).base
  second : s.readReg64 (.gpr 1) = (source initial)

theorem search_handoff (_o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.pc 52) s) :
    let u := candidate_findCall initial.pc s
    Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55) ∧
      SearchArgs l k initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.loc,h.target⟩⟩

structure LaunchArgs (l : Layout) (k : Fin 4) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (lookupArea l k).base

theorem launch_handoff (_o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.pc 61) s) :
    let u := lookup_advanceCall initial.pc s
    Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 64) ∧
      LaunchArgs l k u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.loc⟩⟩

end Discv5.RequestEnd.ARM64
