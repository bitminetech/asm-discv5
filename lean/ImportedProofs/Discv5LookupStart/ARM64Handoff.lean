import ImportedProofs.Discv5LookupStart.ARM64Pass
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

structure DoneArgs (l : Layout) (initial : State) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (source initial)
  third : s.readReg64 (.gpr 2) = 0

theorem emit_handoff (_o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.pc 21) s) :
    let u := emit_doneCall initial.pc s
    Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25) ∧
      DoneArgs l initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.target,rfl⟩⟩

structure ZeroArgs (l : Layout) (k : Fin 4) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = (lookupArea l k).base
  second : s.readReg64 (.gpr 1) = 1848

theorem zero_handoff (_o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 26) s) :
    let u := zeroCall initial.pc s
    Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29) ∧
      ZeroArgs l k u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.loc,rfl⟩⟩

structure CopyArgs (l : Layout) (k : Fin 4) (initial : State) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = (lookupArea l k).base
  second : s.readReg64 (.gpr 1) = (source initial)
  third : s.readReg64 (.gpr 2) = 32

theorem copy_handoff (_o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 29) s) :
    let u := copyCall initial.pc s
    Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33) ∧
      CopyArgs l k initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.loc,h.target,rfl⟩⟩

structure InsertArgs (l : Layout) (k : Fin 4) (n : Nat) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (lookupArea l k).base
  third : s.readReg64 (.gpr 2) = (memberArea l n).base

theorem insert_handoff (_o : Start l i book d code initial) (h : Scan l code initial k n (sitePC initial.pc 41) s) :
    let u := candidate_insertCall initial.pc s
    Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45) ∧
      InsertArgs l k n u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.loc,h.node⟩⟩

structure LaunchArgs (l : Layout) (k : Fin 4) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (lookupArea l k).base

theorem launch_handoff (_o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 48) s) :
    let u := lookup_advanceCall initial.pc s
    Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51) ∧
      LaunchArgs l k u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ => rfl⟩,⟨h.work,h.loc⟩⟩

end Discv5.LookupStart.ARM64
