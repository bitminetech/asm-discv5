import ImportedProofs.Discv5LookupAdvance.RISCV64Inspect
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem limit_choice {n : Nat} (fit : n ≤ 16) :
    limitNext (BitVec.ofNat 64 n) = if 3 ≤ n then 66 else 51 := by
  simp [limitNext,small_word fit]

theorem forward (_o : Start p base l i peers d code initial)
    (h : Searching p base l i code initial j.val progress (sitePC base 67) s)
    (guard : Guard p base initial s) :
    let t := askStep base (BitVec.ofNat 64 j.val) s
    BodyReplay base (link initial) s (askStepTrace base) t ∧
      Searching p base l i code initial (j.val+1) progress (sitePC base 41) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨path,_⟩ := askStep_run guard h.pc h.posReg
  have keep := travel_askStep s base (BitVec.ofNat 64 j.val)
  refine ⟨path,⟨keep.pins h.toIndexed (read_put _ _ _),?_,?_,?_⟩,rfl⟩
  · unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (next_word j.val)
  · unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.totalReg
  · unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.heldReg

theorem hold (_o : Start p base l i peers d code initial)
    (h : Searching p base l i code initial j.val progress (sitePC base 66) s)
    (guard : Guard p base initial s) :
    let t := delayed base (BitVec.ofNat 64 progress.held) s
    BodyReplay base (link initial) s (delayedTrace base) t ∧
      Searching p base l i code initial j.val progress.defer (sitePC base 67) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨path,_⟩ := delayed_run guard h.pc h.heldReg
  have keep := travel_delayed s base (BitVec.ofNat 64 progress.held)
  refine ⟨path,⟨keep.pins h.toIndexed (read_put _ _ _),?_,?_,?_⟩,rfl⟩
  · unfold delayed
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.posReg
  · unfold delayed
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.totalReg
  · unfold delayed
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (next_word progress.held)

theorem send_more (_o : Start p base l i peers d code initial)
    (h : Searching p base l i code initial j.val progress (sitePC base 64) s)
    (guard : Guard p base initial s) :
    let t := launched base (BitVec.ofNat 64 progress.pending) s
    BodyReplay base (link initial) s (launchedTrace base) t ∧
      Searching p base l i code initial j.val {progress with pending := progress.pending+1} (sitePC base 67) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨path,_⟩ := launched_run guard h.pc h.totalReg
  have keep := travel_launched s base (BitVec.ofNat 64 progress.pending)
  refine ⟨path,⟨keep.pins h.toIndexed (read_put _ _ _),?_,?_,?_⟩,rfl⟩
  · unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.posReg
  · unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (next_word progress.pending)
  · unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.heldReg

end Discv5.LookupAdvance.RISCV64
