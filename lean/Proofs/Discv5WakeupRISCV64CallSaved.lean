import Proofs.Discv5WakeupRISCV64ActionEntry

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

/-- The reached call has all ABI saved registers defined, using the caller's
saved-register assumptions and the values established by the replay. -/
theorem call_saved_registers {p : Placement} {initial before : Machine}
    (frame : Frame p initial before)
    (saved : ∀ i < 13, ∃ value, savedGpr initial i = some value)
    (ra : before.regs.get? .x1 = some returnAddress)
    (minimum : Gpr.read before .s0 = some deadline)
    (state : Gpr.read before .s1 = some stateAddress)
    (scratchReg : Gpr.read before .s10 = some scratchAddress) :
    ∀ i < 13, ∃ value, savedGpr before i = some value := by
  intro i fit
  by_cases h0 : i = 0
  · subst i; exact ⟨_, ra⟩
  by_cases h1 : i = 1
  · subst i; exact ⟨_, minimum⟩
  by_cases h2 : i = 2
  · subst i; exact ⟨_, state⟩
  by_cases h11 : i = 11
  · subst i; exact ⟨_, scratchReg⟩
  have cases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 := by omega
  obtain ⟨v, old⟩ := saved i fit
  refine ⟨v, ?_⟩
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [savedGpr] at old ⊢
    exact (frame.stable.1.registers _ (by decide)).trans old

end Discv5.Wakeup.RISCV64
