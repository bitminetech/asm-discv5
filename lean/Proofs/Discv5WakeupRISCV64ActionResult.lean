import Proofs.Discv5WakeupRISCV64ActionEntry
import Equal.Discv5ActionRISCV64

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Project the proved callee contract at the actual wakeup call boundary. -/
theorem action_result {p : Placement} {actual : Nat} {s : Machine} {base : Address}
    (entry : Discv5.Action.RISCV64.Entry p actual s (target base))
    (scratchAddr deadline : Address) (sizeReg : Gpr.read s .a2 = some 24#64)
    (deadlineReg : Gpr.read s .s0 = some deadline) (savedScratch : Gpr.read s .s10 = some scratchAddr)
    (resumeReg : s.regs.get? .x1 = some (resume base)) :
    ∃ t trace, Discv5.Action.RISCV64.Completed (target base) s t trace ∧
      Discv5.Action.RISCV64.Result p s t ∧ t.regs.get? .PC = some (resume base) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ Gpr.read t .s0 = some deadline ∧
      Gpr.read t .s10 = some scratchAddr ∧ trace.length ≤ 51 + 5 * 24 ∧
      (∀ e ∈ trace.body, Discv5.Action.RISCV64.BodyGranted p (target base) s e) ∧
      (∀ e ∈ trace.child, Discv5.Action.RISCV64.ChildGranted p (target base) s e) ∧ RAMFrame p.ordinary s t ∧
      Discv5.Action.RISCV64.Kept s t ∧ (∀ i < 13, savedGpr t i = savedGpr s i) := by
  have contract := RISCV64.discv5_action.equal
  obtain ⟨t, trace, completed, bound, unique⟩ := contract.termination p actual s (target base) entry
  obtain ⟨pc, sp, saved, ambient⟩ := contract.abi p actual s (target base) t trace entry completed
  obtain ⟨body, child, ram⟩ := contract.memorySafety p actual s (target base) t trace entry completed
  have linkEq : link s = resume base := by unfold link; rw [resumeReg]; rfl
  have current : Gpr.read t .s0 = some deadline := by
    have same := saved 1 (by decide)
    change t.regs.get? .x8 = s.regs.get? .x8 at same
    exact same.trans deadlineReg
  have scratch : Gpr.read t .s10 = some scratchAddr := by
    have same := saved 11 (by decide)
    change t.regs.get? .x26 = s.regs.get? .x26 at same
    exact same.trans savedScratch
  have size : Discv5.Action.RISCV64.size s = 24 := by
    simp [Discv5.Action.RISCV64.size, Discv5.Action.RISCV64.argSize, Gpr.read] at sizeReg ⊢
    rw [sizeReg]
    rfl
  exact ⟨t, trace, completed, contract.reference p actual s (target base) t trace entry completed,
    linkEq ▸ pc, sp, current, scratch, by simpa [size] using bound, body, child, ram, ambient, saved⟩

end Discv5.Wakeup.RISCV64
