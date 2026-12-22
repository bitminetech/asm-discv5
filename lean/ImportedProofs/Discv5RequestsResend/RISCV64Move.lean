import ImportedProofs.Discv5RequestsResend.RISCV64Head
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}


variable {q : Address}

theorem remaining_step (j : Fin 32) :
    remaining j.val - 1#64 = remaining (j.val+1) := by
  unfold remaining
  have e : 32 - j.val = 32 - (j.val+1) + 1 := by omega
  rw [e,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

open SendMessage.RISCV64 (extend_data extend_put)

theorem Searching.mark_pins (h : Searching p base l a code initial j.val q s) (v : BitVec 8) :
    Searching p base l a code initial j.val (sitePC base (markerTarget v))
      (marked base v s) :=
  by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame,?_,?_,
    fun ram => extend_put rfl (extend_put rfl (extend_data rfl (extend_data rfl (h.ambient ram))))⟩
  · simp only [marked,branchState,advanceData]
    rw [read_put]
  · simp only [marked,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · simp only [marked,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  · simp only [marked,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.slot
  · apply Eq.trans _ h.fixed
    unfold fixedRegs
    apply Prod.ext <;> simp only [marked,branchState,advanceData] <;> (repeat rw [read_put_other _ _ _ _ (by decide)])
  · unfold marked branchState
    apply Known.putReg
    apply Known.putReg
    apply Known.advance
    apply Known.advance
    exact h.live
  · simp only [marked,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.peer
  · simp only [marked,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.left

theorem Searching.self_pins (h : Searching p base l a code initial j.val q s) (slot peer : Address) :
    Searching p base l a code initial j.val (sitePC base (selfTarget slot peer))
      (selfState base slot peer s) :=
  by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame,?_,?_,
    fun ram => extend_put rfl (extend_put rfl (h.ambient ram))⟩
  · simp only [selfState,branchState]
    rw [read_put]
  · simp only [selfState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · simp only [selfState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  · simp only [selfState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.slot
  · apply Eq.trans _ h.fixed
    unfold fixedRegs
    apply Prod.ext <;> simp only [selfState,branchState] <;> (repeat rw [read_put_other _ _ _ _ (by decide)])
  · unfold selfState branchState
    apply Known.putReg
    apply Known.putReg
    exact h.live
  · simp only [selfState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.peer
  · simp only [selfState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.left

theorem Searching.nodeResult_pins (h : Searching p base l a code initial j.val q s) (v : Address) :
    Searching p base l a code initial j.val (sitePC base (nodeResultTarget v))
      (nodeResultState base v s) :=
  by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame,?_,?_,
    fun ram => extend_put rfl (extend_put rfl (h.ambient ram))⟩
  · simp only [nodeResultState,branchState]
    rw [read_put]
  · simp only [nodeResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · simp only [nodeResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  · simp only [nodeResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.slot
  · apply Eq.trans _ h.fixed
    unfold fixedRegs
    apply Prod.ext <;> simp only [nodeResultState,branchState] <;> (repeat rw [read_put_other _ _ _ _ (by decide)])
  · unfold nodeResultState branchState
    apply Known.putReg
    apply Known.putReg
    exact h.live
  · simp only [nodeResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.peer
  · simp only [nodeResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.left

theorem Searching.endpointResult_pins (h : Searching p base l a code initial j.val q s) (v : Address) :
    Searching p base l a code initial j.val (sitePC base (endpointResultTarget v))
      (endpointResultState base v s) :=
  by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame,?_,?_,
    fun ram => extend_put rfl (extend_put rfl (h.ambient ram))⟩
  · simp only [endpointResultState,branchState]
    rw [read_put]
  · simp only [endpointResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · simp only [endpointResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  · simp only [endpointResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.slot
  · apply Eq.trans _ h.fixed
    unfold fixedRegs
    apply Prod.ext <;> simp only [endpointResultState,branchState] <;> (repeat rw [read_put_other _ _ _ _ (by decide)])
  · unfold endpointResultState branchState
    apply Known.putReg
    apply Known.putReg
    exact h.live
  · simp only [endpointResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.peer
  · simp only [endpointResultState,branchState]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.left

theorem Searching.advance_pins (h : Searching p base l a code initial j.val q s) :
    Searching p base l a code initial (j.val+1) (sitePC base (loopTarget (remaining j.val)))
      (advanced base (record l j.val).base (remaining j.val) s) :=
  by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame,?_,?_,
    fun ram => extend_put rfl (extend_put rfl (extend_data rfl (extend_data rfl (h.ambient ram))))⟩
  · simp only [advanced,branchState,advanceData]
    rw [read_put]
  · simp only [advanced,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  · simp only [advanced,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.work
  · simp only [advanced,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put,record_succ]
  · apply Eq.trans _ h.fixed
    unfold fixedRegs
    apply Prod.ext <;> simp only [advanced,branchState,advanceData] <;> (repeat rw [read_put_other _ _ _ _ (by decide)])
  · unfold advanced branchState
    apply Known.putReg
    apply Known.putReg
    apply Known.advance
    apply Known.advance
    exact h.live
  · simp only [advanced,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.peer
  · simp only [advanced,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put,remaining_step]


end Discv5.RequestsResend.RISCV64
