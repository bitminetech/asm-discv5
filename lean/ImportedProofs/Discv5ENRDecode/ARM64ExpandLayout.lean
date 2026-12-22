import Proofs.Secp256k1Decompress.ARMEqual

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

/-- The pinned decompressor, both children and their shared field tables. -/
def image (b : BitVec 64) : Region := ⟨b, 0x1b90⟩

variable (b : BitVec 64)

theorem prime_slice : modulusTable b = regionSlice (image b) 6656 104 := by
  change (⟨b + 2768#64 + 3888#64, 104⟩ : Region) = ⟨b + 6656#64, 104⟩
  simp only [BitVec.add_assoc]
  rfl

theorem seven_slice : sevenTable b = regionSlice (image b) 6960 32 := by
  change (⟨b + 2768#64 + 4192#64, 32⟩ : Region) = ⟨b + 6960#64, 32⟩
  simp only [BitVec.add_assoc]
  rfl

theorem root_slice : exponentTable b = regionSlice (image b) 7024 32 := by
  change (⟨b + 2768#64 + 4256#64, 32⟩ : Region) = ⟨b + 7024#64, 32⟩
  simp only [BitVec.add_assoc]
  rfl

theorem affinePrime_slice : affineModulusTable b = regionSlice (image b) 6656 104 := by
  change (⟨b + 5168#64 + 1488#64, 104⟩ : Region) = ⟨b + 6656#64, 104⟩
  simp only [BitVec.add_assoc]
  rfl

theorem inverse_slice : affineExponentTable b = regionSlice (image b) 6992 32 := by
  change (⟨b + 5168#64 + 1824#64, 32⟩ : Region) = ⟨b + 6992#64, 32⟩
  simp only [BitVec.add_assoc]
  rfl

theorem pow_slice : wrapperCode (LiftX.ARM64.powerBase (liftBase b)) = regionSlice (image b) 5312 244 := by
  change (⟨b + 2768#64 + 2544#64, 244⟩ : Region) = ⟨b + 5312#64, 244⟩
  simp only [BitVec.add_assoc]
  rfl

theorem mul_slice : multiplierCode (LiftX.ARM64.powerBase (liftBase b)) = regionSlice (image b) 5568 896 := by
  change (⟨b + 2768#64 + 2544#64 + 256#64, 896⟩ : Region) = ⟨b + 5568#64, 896⟩
  simp only [BitVec.add_assoc]
  rfl

theorem affinePow_slice : wrapperCode (PointAffine.ARM64.powerBase (affineBase b)) = regionSlice (image b) 5312 244 := by
  change (⟨b + 5168#64 + 144#64, 244⟩ : Region) = ⟨b + 5312#64, 244⟩
  simp only [BitVec.add_assoc]
  rfl

theorem affineMul_slice : multiplierCode (PointAffine.ARM64.powerBase (affineBase b)) = regionSlice (image b) 5568 896 := by
  change (⟨b + 5168#64 + 144#64 + 256#64, 896⟩ : Region) = ⟨b + 5568#64, 896⟩
  simp only [BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.ARM64.Expand
