import Proofs.Discv5WakeupRISCV64ActionLoans

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem action_payload_grants {p : Placement} {actual : Nat} {initial before after : Machine}
    {base callBase : Address} (entry : FrameEntry p initial base)
    (callee : Discv5.Action.RISCV64.Entry p actual before callBase)
    (sameBuffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial)
    (size : Discv5.Action.RISCV64.size before = 24)
    (result : Address) (pointer : Gpr.read after .a0 = some result)
    (action : Discv5.Action.RISCV64.Result p before after) :
    (result ≠ 0#64 → ∀ i < 8, CanWrite p initial (result + 16#64 + BitVec.ofNat 64 i)) ∧
    (result ≠ 0#64 → (result + 16#64).toNat % 8 = 0) ∧
    (result ≠ 0#64 → ∀ save : Saved, ∀ i < 8, ∀ j < 8,
      p.physical (save.address initial + BitVec.ofNat 64 i) ≠ p.physical (result + 16#64 + BitVec.ofNat 64 j)) := by
  by_cases isZero : result = 0#64
  · simp [isZero]
  · have nonzero := isZero
    have space : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before := by
      by_cases fits : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before
      · exact fits
      · have noAction : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
          (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
          (Discv5.Action.RISCV64.argKind before) = none := by
          unfold Discv5.Action.reference
          change ¬ Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.capacity p before -
            Discv5.Action.bufferHeader - Discv5.Action.RISCV64.used p before at fits
          simp [fits]
        unfold Discv5.Action.RISCV64.Result at action
        rw [noAction] at action
        have eq : result = 0#64 := Option.some.inj (pointer.symm.trans action.1)
        exact (nonzero eq).elim
    have yesAction := Discv5.Action.reference_fits (capacity := Discv5.Action.RISCV64.capacity p before)
      (used := Discv5.Action.RISCV64.used p before) (length := Discv5.Action.RISCV64.size before)
      (kind := Discv5.Action.RISCV64.argKind before) space
    unfold Discv5.Action.RISCV64.Result at action
    rw [yesAction] at action
    have output : result = Discv5.Action.RISCV64.output p before := Option.some.inj (pointer.symm.trans action.1)
    have region : Span (Discv5.Action.RISCV64.bufferLoan p before) (result + 16#64) 8 := by
      intro i hi
      rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Discv5.Action.RISCV64.output_span callee space (16 + i) (by rw [size]; omega)
    have aligned : (result + 16#64).toNat % 8 = 0 := by
      rw [output]
      have valid := Discv5.Action.RISCV64.output_valid callee space
      change (Discv5.Action.RISCV64.output p before).toNat + Discv5.Action.RISCV64.size before ≤ 2^64 at valid
      rw [size] at valid
      exact Discv5.Action.RISCV64.aligned_offset (off := 16) (by omega)
        (Discv5.Action.RISCV64.output_align callee space) (by decide)
    refine ⟨?_, ?_, ?_⟩
    · intro _ i hi
      exact .inr (sameBuffer ▸ region i hi)
    · intro _; exact aligned
    · intro _ save i hi j hj
      intro equal
      exact entry.platform.stackBlind (result + 16#64 + BitVec.ofNat 64 j)
        (save.address initial + BitVec.ofNat 64 i) (.inr (.inr (.inr (sameBuffer ▸ region j hj))))
        ((saved_span entry save).1 i hi) equal.symm
end Discv5.Wakeup.RISCV64
