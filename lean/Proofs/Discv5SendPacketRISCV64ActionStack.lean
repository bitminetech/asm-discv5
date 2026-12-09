import Proofs.Discv5SendPacketRISCV64ActionResult
import Proofs.Discv5SendPacketRISCV64StackMemory

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)

set_option maxRecDepth 4096

theorem action_stack_cells {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) : stackCells p s t := by
  intro a owns
  let phys := p.physical a
  have noStack : ¬(∃ b, (nestedStack s).Contains b ∧ p.physical b = phys) := by
    rintro ⟨b, nested, eq⟩
    have same := entry.platform.writeDistinct b a (.inl (.inr nested)) (.inl (.inl owns)) eq
    exact stack_nested_disjoint entry a owns (same ▸ nested)
  have same : (actionStart p s base).mem = (spillMemory p s 13).mem := by
    dsimp only [actionStart, entered, put]
    exact (prepare entry).2.memory
  have outcome := action_invocation_result entry returned
  by_cases fits : Fits p s
  · rw [if_pos fits] at outcome
    have noOutput : ¬outputPhysical p s phys := fun ⟨b, own, eq⟩ =>
      stack_buffer_disjoint entry owns (action_in_buffer entry fits own) eq.symm
    change t.mem[phys.toNat]? = _
    rw [outcome.2.2.2 phys noStack noOutput, same]
  · rw [if_neg fits] at outcome
    change t.mem[phys.toNat]? = _
    rw [outcome.2 phys noStack, same]

end Discv5.SendPacket.RISCV64
