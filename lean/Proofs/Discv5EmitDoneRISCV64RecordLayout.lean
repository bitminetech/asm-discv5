import Proofs.Discv5EmitDoneRISCV64StackMemory

namespace Discv5.EmitDone.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option Elab.async false
set_option maxRecDepth 5000

theorem output_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    (outputRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 24 + Discv5.Action.RISCV64.used p s := by
  have valid := entry.bufferValid
  have space := Discv5.Action.RISCV64.allocation_fits (action_entry entry) (action_fits entry fits)
  have values := action_memory_values entry
  rw [values.used, values.capacity, (original_action_values entry).1, entry.capacityHeader] at space
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s + 56 ≤ actual at space
  change (Discv5.Action.RISCV64.buffer p s + BitVec.ofNat 64 (24 + Discv5.Action.RISCV64.used p s)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem count_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (countRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 16 := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  change (Discv5.Action.RISCV64.buffer p s + 16#64).toNat = _
  rw [BitVec.toNat_add]
  change ((Discv5.Action.RISCV64.buffer p s).toNat + 16) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem output_index_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) {i : Nat} (inside : i < 56) :
    ((outputRegion p s).base + BitVec.ofNat 64 i).toNat = (outputRegion p s).base.toNat + i := by
  have valid := (action_output_grant entry fits).2.1
  change (outputRegion p s).base.toNat + 56 ≤ 2^64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (outputRegion p s).base.toNat + i < 2^64 by omega)]

theorem count_index_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i : Nat} (inside : i < 8) :
    ((countRegion p s).base + BitVec.ofNat 64 i).toNat = (countRegion p s).base.toNat + i := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  have start := count_address_nat entry
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (countRegion p s).base.toNat + i < 2^64 by omega)]

theorem count_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i : Nat} (inside : i < 8) :
    (countRegion p s).Contains ((countRegion p s).base + BitVec.ofNat 64 i) := by
  change (countRegion p s).base.toNat ≤ ((countRegion p s).base + BitVec.ofNat 64 i).toNat ∧
    ((countRegion p s).base + BitVec.ofNat 64 i).toNat < (countRegion p s).base.toNat + 8
  rw [count_index_nat entry inside]
  omega

theorem output_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) {i : Nat} (inside : i < 56) :
    (outputRegion p s).Contains ((outputRegion p s).base + BitVec.ofNat 64 i) := by
  change (outputRegion p s).base.toNat ≤ ((outputRegion p s).base + BitVec.ofNat 64 i).toNat ∧
    ((outputRegion p s).base + BitVec.ofNat 64 i).toNat < (outputRegion p s).base.toNat + 56
  rw [output_index_nat entry fits inside]
  omega

theorem found_offset_addr (p : Placement) (s : Machine) (i : Nat) :
    foundAddress p s + BitVec.ofNat 64 i = (outputRegion p s).base + BitVec.ofNat 64 (48 + i) := by
  unfold foundAddress
  rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]

theorem count_before_output {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (contains : (countRegion p s).Contains a) :
    a.toNat < (outputRegion p s).base.toNat := by
  change (countRegion p s).base.toNat ≤ a.toNat ∧ a.toNat < (countRegion p s).base.toNat + 8 at contains
  rw [output_address_nat entry fits]
  rw [count_address_nat entry] at contains
  omega

theorem payload_address_in_output {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (inside : (payloadRegion p s).Contains a) :
    (outputRegion p s).base.toNat + 16 ≤ a.toNat ∧ a.toNat < (outputRegion p s).base.toNat + 48 := by
  have same : (payloadRegion p s).base = (outputRegion p s).base + BitVec.ofNat 64 16 := rfl
  change (payloadRegion p s).base.toNat ≤ a.toNat ∧ a.toNat < (payloadRegion p s).base.toNat + 32 at inside
  rw [same, output_index_nat entry fits (by decide : 16 < 56)] at inside
  omega

end Discv5.EmitDone.RISCV64
