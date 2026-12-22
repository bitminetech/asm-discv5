import ImportedProofs.Discv5ENRDecode.ARM64DecompressCode

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.Secp256k1
open Discv5.IDVerify.Supplier.ARM64 (images)
open Crypto.Secp256k1.Verify.ARM64 (destination liftBase)

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem addParent : scalarCode (PointAdd.ARM64.imageAt 0 .parent).code = true := by
  decide +kernel

theorem addCode (base : BitVec 64) (r : PointAdd.ARM64.Routine) :
    scalarCode (PointAdd.ARM64.imageAt base r).code = true := by
  cases r with
  | parent => exact addParent
  | field op =>
    cases op with
    | mul => exact liftCode 0 (.field .mul)
    | add => exact liftCode 0 (.field .add)
    | sub => exact liftCode 0 (.field .sub)

private theorem doubleParent : scalarCode (PointDouble.ARM64.imageAt 0 .parent).code = true := by
  decide +kernel

theorem doubleCode (base : BitVec 64) (r : PointDouble.ARM64.Routine) :
    scalarCode (PointDouble.ARM64.imageAt base r).code = true := by
  cases r with
  | parent => exact doubleParent
  | field op =>
    cases op with
    | mul => exact liftCode 0 (.field .mul)
    | add => exact liftCode 0 (.field .add)
    | sub => exact liftCode 0 (.field .sub)

theorem mulCode (base : BitVec 64) (r : PointMul.ARM64.Image) :
    scalarCode (PointMul.ARM64.imageAt base r).code = true := by
  cases r with
  | main =>
    change scalarCode (PointMul.ARM64.imageAt 0 .main).code = true
    decide +kernel
  | add op => rw [PointMul.ARM64.imageAt]; exact addCode _ op
  | double op => rw [PointMul.ARM64.imageAt]; exact doubleCode _ op

theorem verifyCode (base : BitVec 64) (r : Discv5.IDVerify.Supplier.ARM64.Image) :
    scalarCode (images base r).code = true := by
  cases r with
  | wrapper =>
    change scalarCode (images 0 .wrapper).code = true
    decide +kernel
  | lift op => exact liftCode (liftBase base) op
  | product op => exact mulCode (base + destination .multiply) op
  | inverse op => exact affineCode (base + destination .affine) op
  | scalar j =>
    exact liftCode (liftBase base) (.field .mul)

end Discv5.ENRDecode.ARM64
