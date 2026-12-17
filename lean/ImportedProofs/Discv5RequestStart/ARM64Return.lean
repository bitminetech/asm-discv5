import ImportedProofs.Discv5RequestStart.ARM64Exit
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

structure ResultState (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (initial t : State) : Prop where
  abi : Returned initial t
  value : t.readReg64 .x0 = (reference l a i initial.mem).address
  effect : Outcome l a i code initial.mem t.mem

theorem full_exit (o : Start l i a code initial)
    (h : Pinned l a code initial 32 (sitePC initial.pc 24) s)
    (guard : Guard initial s)
    (access : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) s (fullTrace initial.pc ++ finishTrace initial) v ∧ v.mem = s.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = 0 := by
  have path := (full_run o.entry (h.cursor o guard)).1
  have ep : Epilogue l initial (full initial.pc s) := by
    exact ⟨rfl,h.sp,h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image access
  have unchanged : v.mem = s.mem := by
    change v.mem = s.mem at mem
    exact mem
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  rfl

theorem found_exit (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 63) s)
    (guard : Guard initial s)
    (access : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) s ([mark initial.pc 63] ++ finishTrace initial) v ∧ v.mem = s.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = (record l j.val).base := by
  have path := (found_run o.entry (h.cursor o guard)).1
  have ep : Epilogue l initial (found initial.pc s) := by
    exact ⟨rfl,h.sp,h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image access
  have unchanged : v.mem = s.mem := by
    change v.mem = s.mem at mem
    exact mem
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  exact h.slot


end Discv5.RequestStart.ARM64
