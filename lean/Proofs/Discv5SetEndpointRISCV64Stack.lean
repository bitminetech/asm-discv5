import Proofs.Discv5SetEndpointRISCV64Memory

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem stack_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 240 :=
  BitVec.toNat_sub_of_le entry.stackBelow

theorem local_stack_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (localStack s).base.toNat = (stackPointer s).toNat - 128 :=
  BitVec.toNat_sub_of_le (show (128#64).toNat ≤ (stackPointer s).toNat by
    have h := entry.stackBelow
    simp only [BitVec.toNat_ofNat] at *
    omega)

theorem stack_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 240 ≤ 2^64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackBelow
  omega

theorem local_stack_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (localStack s).Valid := by
  change (localStack s).base.toNat + 128 ≤ 2^64
  rw [local_stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackBelow
  omega

theorem local_stack_inside {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (inside : (localStack s).Contains a) : (stack s).Contains a := by
  change (localStack s).base.toNat ≤ a.toNat ∧ a.toNat < (localStack s).base.toNat + 128 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 240
  rw [stack_nat entry, local_stack_nat entry] at *
  have low := entry.stackBelow
  omega

theorem spill_slot {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Nat) (fit : i < 13) :
    Span (stack s) (spillSlot s i) 8 ∧ (spillSlot s i).toNat % 8 = 0 := by
  have valid := local_stack_valid entry
  change (localStack s).base.toNat + 128 ≤ 2^64 at valid
  constructor
  · intro j hj
    apply local_stack_inside entry
    change (localStack s).Contains ((localStack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (localStack s).base.toNat + (8 * i + j) < 2^64 by omega)]
    change (localStack s).base.toNat ≤ (localStack s).base.toNat + (8 * i + j) ∧
      (localStack s).base.toNat + (8 * i + j) < (localStack s).base.toNat + 128
    omega
  · change ((localStack s).base + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (localStack s).base.toNat + 8 * i < 2^64 by omega), local_stack_nat entry]
    have align := entry.stackAligned
    have low := entry.stackBelow
    omega

end Discv5.SetEndpoint.RISCV64
