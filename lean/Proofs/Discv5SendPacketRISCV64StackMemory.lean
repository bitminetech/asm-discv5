import Proofs.Discv5SendPacketRISCV64Spills

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)

set_option maxRecDepth 4096

def stackCells (p : Placement) (s t : Machine) : Prop :=
  ∀ a, (stack s).Contains a → t.mem[(p.physical a).toNat]? = (spillMemory p s 13).mem[(p.physical a).toNat]?

theorem stack_nested_disjoint {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (stack s).Disjoint (nestedStack s) := by
  intro a own nested
  have low := entry.stackLower
  have sp := stack_nat entry
  have bottom : ((stack s).base - 112#64).toNat = (stack s).base.toNat - 112 :=
    BitVec.toNat_sub_of_le (show 112 ≤ (stack s).base.toNat by omega)
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 112 at own
  change ((stack s).base - 112#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base - 112#64).toNat + 112 at nested
  rw [bottom] at nested
  omega

theorem stack_buffer_disjoint {p : Placement} {s : Machine} {actual : Nat} {base a b : Address}
    (entry : Entry p actual s base) (stk : (stack s).Contains a)
    (buf : (Discv5.Action.RISCV64.bufferLoan p s).Contains b) : p.physical a ≠ p.physical b := by
  intro eq
  have same := entry.platform.writeDistinct a b (.inl (.inl stk)) (.inr buf) eq
  exact (entry.stackApart a (.inl stk)).2.2 (same ▸ buf)

end Discv5.SendPacket.RISCV64
