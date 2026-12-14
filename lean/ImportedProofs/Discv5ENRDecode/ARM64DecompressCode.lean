import ImportedProofs.Discv5ENRDecode.ARM64CodeSite

namespace Discv5.ENRDecode.ARM64

open Arm64 Discv5.Imported

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

theorem liftCode (base : BitVec 64) (r : Secp256k1LiftX.ARM64.Routine) :
    scalarCode (Secp256k1LiftX.ARM64.images base r).code = true := by
  have fixed : (Secp256k1LiftX.ARM64.images base r).code =
      (Secp256k1LiftX.ARM64.images 0 r).code := by
    cases r with
    | lift => rfl
    | arithmetic op => cases op <;> rfl
  rw [fixed]
  cases r with
  | lift => decide +kernel
  | arithmetic op => cases op <;> decide +kernel

theorem affineCode (base : BitVec 64) (r : Secp256k1PointAffine.ARM64.Image) :
    scalarCode (Secp256k1PointAffine.ARM64.images base r).code = true := by
  have fixed : (Secp256k1PointAffine.ARM64.images base r).code =
      (Secp256k1PointAffine.ARM64.images 0 r).code := by cases r <;> rfl
  rw [fixed]
  cases r <;> decide +kernel

theorem decompressCode (base : BitVec 64) (r : Secp256k1Decompress.ARM64.Routine) :
    scalarCode (Secp256k1Decompress.ARM64.images base r).code = true := by
  cases r with
  | decompress =>
    change scalarCode (Secp256k1Decompress.ARM64.images 0 .decompress).code = true
    decide +kernel
  | lift op => exact liftCode _ op
  | affine op => exact affineCode _ op

end Discv5.ENRDecode.ARM64
