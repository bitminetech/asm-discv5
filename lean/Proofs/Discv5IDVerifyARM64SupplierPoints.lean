import Proofs.Discv5IDVerifyARM64SupplierTable

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify (NativeWindow work inverseN orderRecord)
open Crypto.Secp256k1.Verify.ARM64 (framed destination primePool PointContext ScalarContext)
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.Secp256k1.Sign (order)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModPow (encodeMont)

open Crypto.Secp256k1.PointMul.ARM64 (constants)
open Crypto.Secp256k1.PointAffine.ARM64 (modulusTable exponentTable powerBase)

theorem product_table (b : Addr) :
    constants (b + destination .multiply) = regionSlice (pool b) 0 304 := by
  change (⟨b + 1280#64 + 3408#64,304⟩ : Region) = ⟨b + 4688#64 + 0#64,304⟩
  rw [BitVec.add_assoc,BitVec.add_zero]; rfl

theorem affine_table (b : Addr) :
    modulusTable (b + destination .affine) = regionSlice (pool b) 0 104 := by
  change (⟨b + 3200#64 + 1488#64,104⟩ : Region) = ⟨b + 4688#64 + 0#64,104⟩
  rw [BitVec.add_assoc,BitVec.add_zero]; rfl

theorem affine_power (b : Addr) :
    exponentTable (b + destination .affine) = regionSlice (pool b) 336 32 := by
  change (⟨b + 3200#64 + 1824#64,32⟩ : Region) = ⟨b + 4688#64 + 336#64,32⟩
  rw [BitVec.add_assoc,BitVec.add_assoc b]; rfl

theorem affine_power_text (b : Addr) :
    wrapperCode (powerBase (b + destination .affine)) = text b (.inverse (.leaf .exponentiate)) := by rfl

theorem affine_mul_text (b : Addr) :
    multiplierCode (powerBase (b + destination .affine)) = text b (.inverse (.leaf .multiply)) := by rfl

theorem Site.multiply (z : Site base t) (data : Table (framed t).mem base) :
    Crypto.Secp256k1.Verify.ARM64.Multiply.Context (base + destination .multiply)
      (localSP t) (framed t) := by
  refine ⟨z.window,?_,?_,fun r => z.framed_code (.product r) trivial,?_,?_,?_,?_⟩
  · rw [product_table]; exact z.access.work_in.away (z.pool_clear 0 304 (by decide))
  · rw [product_table]; exact z.pool_read 0 304 (by decide)
  · rw [product_table]; simp only [regionSlice,BitVec.add_zero]; exact data.field.modulus
  · rw [product_table]; simp only [regionSlice,BitVec.add_zero]; exact data.field.inverse
  · rw [product_table]; simp only [regionSlice,BitVec.add_zero]
    change (readLimbs _ (primePool base + 40#64)).value = _
    rw [data.field.one]; decide +kernel
  · rw [product_table]; simp only [regionSlice,BitVec.add_zero]; exact data.triple

theorem Site.affine (z : Site base t) (data : Table (framed t).mem base) :
    Crypto.Secp256k1.Verify.ARM64.Affine.Context (base + destination .affine)
      (localSP t) (framed t) := by
  have h := z.aligned
  refine ⟨z.window,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i => z.framed_code (.inverse i) trivial,?_,?_,?_,?_⟩
  · rw [affine_table]; exact z.access.work_in.away (z.pool_clear 0 104 (by decide))
  · rw [affine_power]; exact z.access.work_in.away (z.pool_clear 336 32 (by decide))
  · rw [affine_power_text]; exact z.access.work_in.away (z.text_apart _)
  · rw [affine_mul_text]; exact z.access.work_in.away (z.text_apart _)
  · rw [affine_table]; change (base + 4688#64 + 0#64).toNat % 8 = 0; bv_omega
  · rw [affine_power]; change (base + 4688#64 + 336#64).toNat % 8 = 0; bv_omega
  · rw [affine_table]; exact z.pool_read 0 104 (by decide)
  · rw [affine_power]; exact z.pool_read 336 32 (by decide)
  · rw [affine_power_text]; exact z.text_valid (.inverse (.leaf .exponentiate)) trivial
  · rw [affine_mul_text]; exact z.text_valid (.inverse (.leaf .multiply)) trivial
  · rw [affine_table]; simp only [regionSlice,BitVec.add_zero]; exact data.field.modulus
  · rw [affine_table]; simp only [regionSlice,BitVec.add_zero]; exact data.field.inverse
  · rw [affine_table]; simp only [regionSlice,BitVec.add_zero]; exact data.field.one
  · rw [affine_power]; exact data.reciprocal

theorem Site.points (z : Site base t) (data : Table (framed t).mem base) :
    PointContext base (localSP t) (framed t) :=
  ⟨z.multiply data,z.affine data,z.framed_code .wrapper trivial,z.code_clear .wrapper trivial,
    fun i => z.code_clear (.product i) trivial,fun i => z.code_clear (.inverse i) trivial,
    by have := z.aligned; omega⟩

end Discv5.IDVerify.Supplier.ARM64
