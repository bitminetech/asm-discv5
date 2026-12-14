import ImportedProofs.Discv5ENRDecode.ARM64DecompressCode

namespace Discv5.ENRDecode.ARM64

open Arm64 Discv5.Imported

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

theorem addCode (base : BitVec 64) (r : Secp256k1PointAdd.ARM64.Image) :
    scalarCode (Secp256k1PointAdd.ARM64.images base r).code = true := by
  have fixed : (Secp256k1PointAdd.ARM64.images base r).code =
      (Secp256k1PointAdd.ARM64.images 0 r).code := by
    cases r with
    | wrapper => rfl
    | child op => cases op <;> rfl
  rw [fixed]
  cases r with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem doubleCode (base : BitVec 64) (r : Secp256k1PointDouble.ARM64.Image) :
    scalarCode (Secp256k1PointDouble.ARM64.images base r).code = true := by
  have fixed : (Secp256k1PointDouble.ARM64.images base r).code =
      (Secp256k1PointDouble.ARM64.images 0 r).code := by
    cases r with
    | wrapper => rfl
    | child op => cases op <;> rfl
  rw [fixed]
  cases r with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem mulCode (base : BitVec 64) (r : Secp256k1PointMul.ARM64.Image) :
    scalarCode (Secp256k1PointMul.ARM64.images base r).code = true := by
  cases r with
  | wrapper =>
    change scalarCode (Secp256k1PointMul.ARM64.images 0 .wrapper).code = true
    decide +kernel
  | add i => exact addCode _ i
  | double i => exact doubleCode _ i

theorem verifyCode (base : BitVec 64) (r : Secp256k1Verify.ARM64.Routine) :
    scalarCode (Secp256k1Verify.ARM64.images base r).code = true := by
  cases r with
  | verify =>
    change scalarCode (Secp256k1Verify.ARM64.images 0 .verify).code = true
    decide +kernel
  | lift op => exact liftCode _ op
  | affine op => exact affineCode _ op
  | pointMul i => exact mulCode _ i
  | pointAdd i => exact addCode _ i

end Discv5.ENRDecode.ARM64
