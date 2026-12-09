import Proofs.Discv5WakeupRISCV64Termination

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stackPointer savedGpr)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

theorem restored_registers {p : Placement} {initial final : Machine} {base : Address}
    (entry : FrameEntry p initial base) (values : SavedValues initial) (frame : Frame p initial final)
    (ra : Gpr.read final .ra = some (link initial))
    (minimum : Gpr.read final .s0 = some values.minimum)
    (state : Gpr.read final .s1 = some values.state)
    (scratchReg : Gpr.read final .s10 = some values.scratch) :
    ∀ i < 13, savedGpr final i = savedGpr initial i := by
  intro i fit
  by_cases h0 : i = 0
  · subst i; exact ra.trans entry.linkReg.symm
  by_cases h1 : i = 1
  · subst i; exact minimum.trans values.originalMinimum.symm
  by_cases h2 : i = 2
  · subst i; exact state.trans values.originalState.symm
  by_cases h11 : i = 11
  · subst i; exact scratchReg.trans values.originalScratch.symm
  have cases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [savedGpr]
    exact frame.stable.1.registers _ (by decide)

/-- The completed wrapper restores the caller's stack pointer and all ABI
saved registers, and preserves tags, effects, cycles and choice state. -/
theorem abi {p : Placement} {actual : Nat} {initial final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base)
    (completed : Completed base initial final trace) :
    final.regs.get? .PC = some (link initial) ∧ final.regs.get? .x2 = initial.regs.get? .x2 ∧
    (∀ i < 13, savedGpr final i = savedGpr initial i) ∧
    final.tags = initial.tags ∧ final.sailOutput = initial.sailOutput ∧
    final.cycleCount = initial.cycleCount ∧ final.choiceState = initial.choiceState := by
  obtain ⟨values⟩ := saved_values data
  have aligned := target_even data
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  have runCompleted : Completed base initial t ⟨_, actionTrace, body⟩ :=
    .returned leading callee.pc action trailing finalPC
  obtain ⟨chosen, transcript, _, unique⟩ := completed_unique entry data values aligned
  obtain ⟨left, _⟩ := unique final trace completed
  obtain ⟨right, _⟩ := unique t _ runCompleted
  have same : final = t := left.trans right.symm
  rw [same]
  refine ⟨finalPC, ?_, restored_registers entry values finalFrame finalRA savedMinimum savedState savedScratch,
    finalFrame.stable.1.tags, finalFrame.stable.1.effects, finalFrame.stable.1.cycles, finalFrame.stable.1.choices⟩
  exact finalSP.trans entry.stackReg.symm

end Discv5.Wakeup.RISCV64
