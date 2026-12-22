import ImportedProofs.Discv5ENRDecode.ARM64CodeSite

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.Secp256k1

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

theorem liftCode (base : BitVec 64) (r : LiftX.ARM64.Image) :
    scalarCode (LiftX.ARM64.imageAt base r).code = true := by
  have fixed : (LiftX.ARM64.imageAt base r).code = (LiftX.ARM64.imageAt 0 r).code := by
    cases r with
    | wrapper | power => rfl
    | field op => cases op <;> rfl
  rw [fixed]
  cases r with
  | wrapper | power => decide +kernel
  | field op => cases op <;> decide +kernel

theorem affineCode (base : BitVec 64) (r : PointAffine.ARM64.Image) :
    scalarCode (PointAffine.ARM64.imageAt base r).code = true := by
  have fixed : (PointAffine.ARM64.imageAt base r).code = (PointAffine.ARM64.imageAt 0 r).code := by
    cases r with
    | wrapper => rfl
    | leaf op => cases op <;> rfl
  rw [fixed]
  cases r with
  | wrapper => decide +kernel
  | leaf op => cases op <;> decide +kernel

theorem decompressCode (base : BitVec 64) (r : Decompress.ARM64.Image) :
    scalarCode (Decompress.ARM64.imagesAt base r).code = true := by
  cases r with
  | main =>
    change scalarCode (Decompress.ARM64.imagesAt 0 .main).code = true
    decide +kernel
  | lift op => exact liftCode (Decompress.ARM64.liftBase base) op
  | affine op => exact affineCode (Decompress.ARM64.affineBase base) op

end Discv5.ENRDecode.ARM64
