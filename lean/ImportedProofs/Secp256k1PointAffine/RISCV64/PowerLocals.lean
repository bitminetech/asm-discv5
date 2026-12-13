import ImportedProofs.Secp256k1PointAffine.RISCV64.ProductEffect
import ImportedProofs.Secp256k1PointAffine.RISCV64.Exit

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint regionSlice_subset
  stackRegion_slice disjoint_subsets)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_slot frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside)
open Crypto.P256.ModPow.RISCV64 (stack destination)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def localOne (s : CPU) : Region := regionSlice (callStack s) 240 32
def localSaved (s : CPU) : Region := regionSlice (callStack s) 272 104
def localInverse (s : CPU) : Region := regionSlice (callStack s) 208 32

private theorem localOne_eq {s : CPU} : localOne s = regionSlice (wrapperLocal s) 32 32 := by
  unfold localOne
  unfold callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  unfold wrapperLocal regionSlice
  congr 1
  bv_omega

theorem localSaved_eq {s : CPU} : localSaved s = regionSlice (wrapperLocal s) 64 104 := by
  unfold localSaved callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change Region.mk (s.reg 2 - 112#64) 104 = Region.mk (s.reg 2 - 176#64 + 64#64) 104
  congr 1
  bv_omega

private def oneWord (i : Nat) : Addr := if i = 0 then 1#64 else 0#64

attribute [local irreducible] powerEntry entryState Arm64.Memory.write64

private theorem one_layout (m : Memory) (a : Addr) :
    (((m.write64 a 1).write64 (a + 8#64) 0).write64 (a + 16#64) 0).write64 (a + 24#64) 0 =
    writeWords m a oneWord 4 := by
  simp only [writeWords, oneWord, Nat.mul_zero, BitVec.add_zero]
  rfl

private theorem written_one (m : Memory) (a : Addr) :
    (readLimbs ((((m.write64 a 1).write64 (a + 8#64) 0).write64 (a + 16#64) 0).write64 (a + 24#64) 0) a).value = 1 := by
  rw [one_layout]
  unfold readLimbs
  have low := writeWords_word m a oneWord 4 0 (by decide) (by decide)
  have mid : (writeWords m a oneWord 4).read64 (a + 8#64) = 0 := writeWords_word m a oneWord 4 1 (by decide) (by decide)
  have high : (writeWords m a oneWord 4).read64 (a + 16#64) = 0 := writeWords_word m a oneWord 4 2 (by decide) (by decide)
  have top : (writeWords m a oneWord 4).read64 (a + 24#64) = 0 := writeWords_word m a oneWord 4 3 (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero _] at low
  rw [low, mid, high, top]
  decide +kernel +revert

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem entry_one_value (s : CPU) :
    (readLimbs (powerEntry s).mem (localOne s).base).value = 1 := by
  have e := power_entry s
  have start := entry_effect s
  rw [e.memory, start.memory, localOne_eq]
  let m := (enteredFrame .entry s).mem
  let a := s.reg 2 - 176#64 + 32#64
  have at8 : a + 8#64 = s.reg 2 - 176#64 + 40#64 := by dsimp [a]; bv_omega
  have at16 : a + 16#64 = s.reg 2 - 176#64 + 48#64 := by dsimp [a]; bv_omega
  have at24 : a + 24#64 = s.reg 2 - 176#64 + 56#64 := by dsimp [a]; bv_omega
  have proved := written_one m a
  rw [at8, at16, at24] at proved
  exact proved

theorem power_outside_original {s t : CPU} (c : WrapperEntry s) (result : PowerReturned s t)
    (p : Addr) (away : ¬(callStack s).Contains p) : t.mem.cells p = s.mem.cells p := by
  have e := power_entry s
  exact (result.frame p (fun h => away (power_stack_inside c e p h))
    (fun h => away (power_target_inside c e p h))).trans
    (power_entry_outside c p (fun h => away (wrapperLocal_inside c p h)))

theorem power_preserves_local {s t : CPU} (c : WrapperEntry s) (result : PowerReturned s t)
    (off size : Nat) (low : 240 ≤ off) (fits : off + size ≤ 384) (p : Addr)
    (inside : (regionSlice (callStack s) off size).Contains p) :
    t.mem.cells p = (powerEntry s).mem.cells p := by
  have e := power_entry s
  apply result.frame p
  · rw [power_stack e]
    exact fun h => regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by omega) (by exact fits) p ⟨h, inside⟩
  · rw [power_target e]
    exact fun h => regionSlices_disjoint _ _ _ _ _ c.stackRead.extent low (by exact fits) p ⟨h, inside⟩

theorem power_one_value {s t : CPU} (c : WrapperEntry s) (result : PowerReturned s t) :
    (readLimbs t.mem (localOne s).base).value = 1 := by
  have valid : (localOne s).Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 272 ≤ 384; decide)
  rw [limbs_region rfl valid (power_preserves_local c result 240 32 (by decide) (by decide)), entry_one_value]

theorem power_inverse_value {s t : CPU} (result : PowerReturned s t) :
    (readLimbs t.mem (localInverse s).base).value =
      Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem ((callInput s).base + 64#64)).value inverseExponent := by
  have addr : (localInverse s).base = s.reg 2 - 176#64 := by
    unfold localInverse callStack
    rw [stackRegion_slice _ _ _ _ (by decide)]
  rw [addr]
  exact result.inverse

end Discv5.Imported.Secp256k1PointAffine.RISCV64
