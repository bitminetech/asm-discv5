import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerGeometry

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_outside enteredFrame_slot frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct write64_cells_outside)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

theorem outside_delta {r : Region} (valid : r.Valid) {p : Addr} (apart : ¬ r.Contains p) :
    r.bytes ≤ (p - r.base).toNat := by
  apply Nat.le_of_not_gt
  intro h
  have inside := caller_region_contains_offset r valid _ h
  rw [address_reconstruct] at inside
  exact apart inside

theorem outside_slice {r : Region} (valid : r.Valid) {p : Addr} (apart : ¬ r.Contains p)
    (off len : Nat) (fits : off + len ≤ r.bytes) :
    len ≤ (p - (r.base + BitVec.ofNat 64 off)).toNat :=
  outside_delta (regionSlice_valid r off len valid fits)
    (fun hit => apart (regionSlice_inside r off len valid fits p hit))

def wrapperLocal (s : CPU) : Region := ⟨s.reg 2 - 176#64, 176⟩

theorem wrapperLocal_valid {s : CPU} (c : WrapperEntry s) : (wrapperLocal s).Valid := by
  have bound := c.stackSize
  exact Crypto.HMACSHA256.stackRegion_valid _ _ (by omega)

attribute [local irreducible] powerEntry entryState

theorem power_entry_outside {s : CPU} (c : WrapperEntry s) (p : Addr)
    (apart : ¬ (wrapperLocal s).Contains p) : (powerEntry s).mem.cells p = s.mem.cells p := by
  have e := power_entry s
  have start := entry_effect s
  have valid := wrapperLocal_valid c
  have sep (off len : Nat) (fits : off + len ≤ 176) :
      len ≤ (p - (s.reg 2 - 176#64 + BitVec.ofNat 64 off)).toNat :=
    outside_slice valid apart off len fits
  have spill : (enteredFrame .entry s).mem.cells p = s.mem.cells p :=
    enteredFrame_outside .entry s p (sep 64 104 (by decide))
  rw [e.memory, start.memory]
  rw [write64_cells_outside _ _ _ _ (sep 56 8 (by decide)),
    write64_cells_outside _ _ _ _ (sep 48 8 (by decide)),
    write64_cells_outside _ _ _ _ (sep 40 8 (by decide)),
    write64_cells_outside _ _ _ _ (sep 32 8 (by decide))]
  exact spill

theorem wrapperLocal_inside {s : CPU} (c : WrapperEntry s) (p : Addr)
    (hit : (wrapperLocal s).Contains p) : (callStack s).Contains p := by
  have localEq : wrapperLocal s = regionSlice (callStack s) 208 176 := by
    unfold wrapperLocal callStack
    rw [stackRegion_slice _ _ _ _ (by decide)]
  rw [localEq] at hit
  exact regionSlice_inside _ _ _ c.stackRead.extent (by change 384 ≤ 384; decide) p hit

theorem read64_agree {m n : Memory} {p : Addr}
    (same : ∀ i < 8, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    m.read64 p = n.read64 p := by
  change m.readSized .X64 true p = n.readSized .X64 true p
  exact Crypto.ARM64.Imported.readSized_cells_eq m n p .X64 true same

theorem limbs_region {m n : Memory} {r : Region} (width : r.bytes = 32) (extent : r.Valid)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    readLimbs m r.base = readLimbs n r.base := by
  have limbs (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_agree
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset r extent _ (by omega))
  have first := limbs 0 (by decide)
  simp only [BitVec.add_zero] at first
  unfold readLimbs
  rw [first, limbs 8 (by decide), limbs 16 (by decide), limbs 24 (by decide)]

end Discv5.Imported.Secp256k1PointAffine.RISCV64
