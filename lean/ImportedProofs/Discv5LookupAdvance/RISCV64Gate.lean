import ImportedProofs.Discv5LookupAdvance.RISCV64Patch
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

theorem Searching.recount {pr : Progress} {pos : Nat} {next : Address}
    (h : Searching p base l i code initial pos progress next s)
    (active : progress.pending = pr.pending) (blocked : progress.held = pr.held) :
    Searching p base l i code initial pos pr next s := by
  refine ⟨h.toIndexed,h.posReg,?_,?_⟩
  · rw [← active]; exact h.totalReg
  · rw [← blocked]; exact h.heldReg

theorem branch_result (o : Start p base l i peers d code initial)
    (h : Focus p base l i code initial j progress (sitePC base 61) s)
    (result : s.regs.get? .x10 = some (returned l progress.free)) (guard : Guard p base initial s) :
    let u := request_startResultState base (returned l progress.free) s
    BodyReplay base (link initial) s (request_startResultTrace base) u ∧
      Focus p base l i code initial j progress (sitePC base (if progress.free.isEmpty then 66 else 62)) u ∧
      (ramView p u) = (ramView p s) ∧ Guard p base initial u := by
  obtain ⟨path,kept⟩ := request_startResult_run guard h.pc result
  have target : request_startResultTarget (returned l progress.free) =
      (if progress.free.isEmpty then 66 else 62) := by
    have test : returned l progress.free = 0#64 ↔ progress.free = [] := returned_zero o.space _
    simp [request_startResultTarget,List.isEmpty_iff,test]
  refine ⟨path,?_,rfl,fun t k m => guard t (kept.trans k) m⟩
  rw [← target]
  refine ⟨⟨⟨⟨read_put _ _ _,?_,?_,?_,?_,h.frame,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.work
  · unfold request_startResultState branchState
    unfold fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.fixed
  · unfold request_startResultState branchState
    iterate 2 refine Known.putReg ?_ _ _
    exact h.live
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.lookup
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.tag
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.posReg
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.totalReg
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.heldReg
  · unfold request_startResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.atNode

end Discv5.LookupAdvance.RISCV64
