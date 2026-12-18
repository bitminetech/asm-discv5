import ImportedProofs.Secp256k1ECDH.RISCV64.Progress

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PointAffine.RISCV64 (WrapperEntry callImage codeRegion)
open Secp256k1PointAffine (inverseExponent)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem Entry.affineAdmission {s u v t : CPU} {p}
    (h : Entry s) (pool : MulPool s) (result : Product s u v p)
    (call : AffineCall s.pc v t)
    (path : Progress s t)
    (fetch : ∀ i, s.mem.canExec (codeRegion (affineBase s.pc) i).base
      (codeRegion (affineBase s.pc) i).bytes = true)
    (exponent : (readLimbs s.mem (s.pc + 0x28a8#64)).value = inverseExponent) :
    WrapperEntry t := by
  have slots := affine_stack h result call
  have data := affine_input h result call
  have constants := affine_constants h pool slots data.frame exponent
  have img : ∀ q, (callImage t).Contains q → (linked s).Contains q := by
    rw [slots.image]
    exact regionSlice_inside _ _ _ h.imageRead.extent (by change _ ≤ 0x28e8; decide)
  have imValid : (callImage t).Valid := by
    rw [slots.image]
    exact regionSlice_valid _ _ _ h.imageRead.extent (by change _ ≤ 0x28e8; decide)
  exact {
    image := by rw [call.pc]; exact loaded_affine path.loaded
    codeExecutable := by
      intro i
      rw [call.pc, Arm64.Memory.canExec, allPerm_eq_of_perm path.perm]
      exact fetch i
    codeAligned := by
      rw [call.pc, affineBase, BitVec.toNat_add]
      change (s.pc.toNat + 0x1fb0) % 2 ^ 64 % 2 = 0
      have align : s.pc.toNat % 8 = 0 := h.imageRead.aligned
      omega
    returnAligned := by
      rw [slots.continuation, BitVec.toNat_add]
      change (s.pc.toNat + 0x1d4) % 2 ^ 64 % 2 = 0
      have align : s.pc.toNat % 8 = 0 := h.imageRead.aligned
      omega
    imageValid := imValid
    stackAlignment := slots.aligned
    stackRead := by
      rw [slots.scratch]
      exact Readable.slice (path.readable h.stackRead) _ _ (by decide) (by change _ ≤ 1392; decide)
    stackWrite := by
      rw [slots.scratch]
      exact Writable.slice (path.writable h.stackWrite) _ _ (by decide) (by change _ ≤ 1392; decide)
    outputRead := by
      rw [slots.output]
      exact Readable.slice (path.readable h.stackRead) _ _ (by decide) (by change _ ≤ 1392; decide)
    outputWrite := by
      rw [slots.output]
      exact Writable.slice (path.writable h.stackWrite) _ _ (by decide) (by change _ ≤ 1392; decide)
    input := by
      rw [slots.input]
      exact Readable.slice (path.readable h.stackRead) _ _ (by decide) (by change _ ≤ 1392; decide)
    field := by
      rw [slots.field]
      exact Readable.slice (path.readable h.imageRead) _ _ (by decide) (by change _ ≤ 0x28e8; decide)
    exponent := by
      rw [slots.exponent]
      exact Readable.slice (path.readable h.imageRead) _ _ (by decide) (by change _ ≤ 0x28e8; decide)
    stackSize := slots.available
    stackPoint := h.separate slots.scratch slots.input (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := h.stackAway (h.substack slots.scratch (by decide)) img
    outputPoint := fun q both => h.separate slots.input slots.output (by decide) (by decide) q both.symm
    outputCode := h.stackAway (h.substack slots.output (by decide)) img
    fieldValue := constants.fieldValue
    n0Value := constants.n0Value
    montOne := constants.montOne
    exponentValue := constants.exponentValue
    xReduced := data.x
    yReduced := data.y
    zReduced := data.z
  }

end Discv5.Imported.Secp256k1ECDH.RISCV64
