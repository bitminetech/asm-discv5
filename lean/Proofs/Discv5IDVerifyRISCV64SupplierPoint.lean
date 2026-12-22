import Proofs.Discv5IDVerifyRISCV64SupplierPointAccess

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta)
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

open Crypto.Secp256k1.Verify (ClearRange Space Within work slotAt)
open Crypto.Secp256k1.Verify.RISCV64 (frame Initial framed framed_outside Launch liftStart localSP liftBase
  pointed_effect keyBuffer resultBuffer signatureBuffer messageBuffer)
open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.RISCV64 (stackBuffer outputBuffer inputBuffer modulusTable sevenTable exponentTable)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

open Crypto.Secp256k1.Verify.RISCV64 (primePool Grants request ScalarContext Invocation)
open Crypto.Secp256k1.Sign (SourceTable order digest_kept)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.Verify (NativeWindow OrderAt)
open Crypto.Secp256k1.Verify.RISCV64 (ImagesLoaded PointContext)

structure Tables (base : Addr) (m : Memory) : Prop where
  lift : LiftTable (liftBase base) m
  constants : Constants base m
  coefficient : (readLimbs m (base + 6072#64 + 272#64)).value = PointAdd.coefficient.raw.val
  infinity : (readLimbs m (base + 6072#64 + 40#64)).value = PointMul.infinity.y.raw.val
  affineExponent : (readLimbs m (base + 6408#64)).value = PointAffine.exponent
  orderAt : OrderAt m (base + 6176#64)
  orderOne : (readLimbs m (base + 6176#64 + 40#64)).value = Crypto.P256.ModPow.encodeMont order 1
  orderPower : (readLimbs m (base + 6472#64)).value = order - 2

private theorem modulus (base : Addr) : (modulusTable (liftBase base)).base = base + 6072#64 := by
  unfold modulusTable liftBase
  simp only [BitVec.add_assoc]
  rfl

theorem CallableEntry.point {s : CPU} (c : CallableEntry s) (d : Tables s.pc (framed s).mem) :
    PointContext s.pc (localSP s) (framed s) := by
  have h := c.geometry
  have all := images_loaded (s := framed s) h.retained
  have prime := d.lift.primeWord
  have inverse := d.lift.inverseWord
  have one := d.lift.oneWord
  rw [modulus] at prime inverse one
  have t := h.pool_read 6072 304 (by decide) (by decide)
  have a := h.pool_read 6072 104 (by decide) (by decide)
  have b := h.pool_read 6408 32 (by decide) (by decide)
  refine ⟨?_,?_,all.parent,h.code .main,fun _ => h.code_clear .main,
    fun r => h.code_clear (.multiply r),fun r => h.code_clear (.affine r),
    fun i => h.padded_clear (.affine (.leaf i)),(h.executable .main).align⟩
  · refine ⟨h.native,?_,?_,?_,?_,?_,?_,?_,all.product,fun i => h.code_valid (.multiply i),
      fun i => h.code (.multiply i),h.mul_geometry⟩
    all_goals simp only [PointMul.RISCV64.tableAt,BitVec.add_assoc]
    · exact t.2
    · exact ⟨t.1.extent,t.1.bytes⟩
    · exact t.1.aligned
    · exact prime
    · rw [BitVec.add_assoc] at inverse; exact inverse
    · have f := d.coefficient; rw [BitVec.add_assoc] at f; exact f
    · have f := d.infinity; rw [BitVec.add_assoc] at f; exact f
  · refine ⟨h.native,?_,?_,?_,?_,all.inverse,h.code (.affine .wrapper),
      fun r => h.code_valid (.affine (.leaf r)),fun r => (h.executable (.affine (.leaf r))).align,
      fun r => c.exec (.affine (.leaf r)),?_,?_,?_,?_⟩
    all_goals simp only [PointAffine.RISCV64.modulusTable,PointAffine.RISCV64.exponentTable,BitVec.add_assoc]
    · exact a.2
    · exact b.2
    · exact a.1
    · exact b.1
    · exact prime
    · rw [BitVec.add_assoc] at inverse; exact inverse
    · rw [BitVec.add_assoc] at one; exact one
    · exact d.affineExponent

end Discv5.IDVerify.Supplier.RISCV64
