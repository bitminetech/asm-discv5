import ImportedProofs.Discv5LookupAdvance.ARM64Pass
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DistanceInput (l : Layout) (i : Input) (j : Fin 16) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = (lookupArea l i.lookup).base
  second : s.readReg64 (.gpr 1) = (candidateArea l i.lookup j).base

theorem dist_handoff (_o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.pc 46) s) :
    let u := lookup_distancesCall initial.pc s
    Handoff l code s u (childPC initial.pc .lookup_distances) (sitePC initial.pc 49) ∧
      DistanceInput l i j u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ _ => rfl⟩,⟨h.lookup,h.atNode⟩⟩

structure StartInput (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (candidateArea l i.lookup j).base
  third : s.readReg64 (.gpr 2) = (parameters l i j cand).kind
  fourth : s.readReg64 (.gpr 3) = (parameters l i j cand).count
  fifth : s.readReg64 (.gpr 4) = (parameters l i j cand).distances

theorem request_handoff (_o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.pc 53) s)
    (packed : RequestRegs l i j cand s) :
    let u := request_startCall initial.pc s
    Handoff l code s u (childPC initial.pc .request_start) (sitePC initial.pc 56) ∧
      StartInput l i j cand u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ _ => rfl⟩,⟨h.work,h.atNode,packed.1,packed.2.1,packed.2.2⟩⟩

structure DoneInput (l : Layout) (i : Input) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (lookupArea l i.lookup).base
  third : s.readReg64 (.gpr 2) = i.found

theorem emit_handoff (_o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.pc 67) s) :
    let u := emit_doneCall initial.pc i.found s
    Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71) ∧
      DoneInput l i u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    rfl,fun _ _ _ => rfl⟩,⟨h.work,h.lookup,rfl⟩⟩

end Discv5.LookupAdvance.ARM64
