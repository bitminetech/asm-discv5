import ImportedProofs.Secp256k1PointAffine.RISCV64.StateValues

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_slot frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside)

attribute [local irreducible] powerEntry entryState

private theorem saved_cell {s : CPU} (c : WrapperEntry s) (p : Addr) (inside : (localSaved s).Contains p) :
    (powerEntry s).mem.cells p = (enteredFrame .entry s).mem.cells p := by
  have e := power_entry s
  have start := entry_effect s
  rw [e.memory, start.memory]
  rw [localSaved_eq] at inside
  have away (off : Nat) (order : off + 8 ≤ 64) :
      8 ≤ (p - (s.reg 2 - 176#64 + BitVec.ofNat 64 off)).toNat := by
    let r := regionSlice (wrapperLocal s) off 8
    have valid := wrapperLocal_valid c
    have extent : r.Valid := regionSlice_valid _ _ _ valid (by change off + 8 ≤ 176; omega)
    apply outside_delta extent
    intro h
    exact regionSlices_disjoint _ off 8 64 104 valid order
      (by change 168 ≤ 176; decide) p ⟨h, inside⟩
  rw [write64_cells_outside _ _ _ _ (away 56 (by decide)),
    write64_cells_outside _ _ _ _ (away 48 (by decide)),
    write64_cells_outside _ _ _ _ (away 40 (by decide)),
    write64_cells_outside _ _ _ _ (away 32 (by decide))]

theorem saved_valid {s : CPU} (c : WrapperEntry s) : (localSaved s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.extent (by change 376 ≤ 384; decide)

theorem saved_address {s t : CPU} (ptr : Pointers s t) (i : Fin 13) :
    t.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val) = (localSaved s).base + BitVec.ofNat 64 (8 * i.val) := by
  rw [ptr.sp, localSaved_eq, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

theorem return_slots {s t : CPU} (c : WrapperEntry s) (ptr : Pointers s t)
    (data : Persistent s t) : Restored s t := by
  refine ⟨ptr.sp, ?_⟩
  intro i
  have same : t.mem.read64 (t.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val)) =
      (enteredFrame .entry s).mem.read64 (t.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val)) := by
    apply read64_agree
    intro j hj
    have inSaved : (localSaved s).Contains
        (t.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val) + BitVec.ofNat 64 j) := by
      rw [saved_address ptr i, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change 8 * i.val + j < 104
        have := i.isLt
        omega)
    exact (data.saved _ inSaved).trans (saved_cell c _ inSaved)
  rw [same, ptr.sp]
  exact enteredFrame_slot .entry s i

theorem return_data {s t : CPU} (n : NativeMemory s t) (ptr : Pointers s t) :
    ∀ i : Fin 13, (Access.read (t.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted t.mem = true := by
  intro i
  have r : Crypto.P256.ModPow.RISCV64.Readable t.mem (localSaved s) :=
    Readable.slice n.stackRead 272 104 (by decide) (by change 376 ≤ 384; decide)
  rw [saved_address ptr i]
  exact r.window (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 104; have := i.isLt; omega)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
