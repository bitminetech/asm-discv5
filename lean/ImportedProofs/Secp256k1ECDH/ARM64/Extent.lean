import ImportedProofs.Secp256k1ECDH.ARM64.PublicTrace

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def routine (base : Word) : Image → Region
  | .wrapper => ⟨base, (program 0).code.length⟩
  | .mul j => Secp256k1PointMul.ARM64.codeRegion (mulBase base) j
  | .lift j => Crypto.HMACSHA256.regionSlice (Secp256k1LiftX.ARM64.linkedRegion (liftBase base))
      (match j with | .lift => 0 | .arithmetic op => op.offset)
      (match j with | .lift => 476 | .arithmetic .pow => 216 | .arithmetic .mul => 872
                    | .arithmetic .add => 92 | .arithmetic .sub => 88)
  | .affine j => ⟨(images base (.affine j)).base, (images 0 (.affine j)).code.length⟩

theorem actual (base : Word) (i : Image) :
    (⟨(images base i).base, (images base i).code.length⟩ : Region) = routine base i := by
  cases i with
  | wrapper => rfl
  | mul j =>
    exact congrArg₂ Region.mk (Secp256k1PointMul.ARM64.image_base (mulBase base) j)
      (Secp256k1PointMul.ARM64.image_bytes (mulBase base) j)
  | lift j =>
    have eq := Secp256k1LiftX.ARM64.routine_extent (liftBase base) j
    refine eq.trans ?_
    cases j with
    | lift => rfl
    | arithmetic op => cases op <;> rfl
  | affine j =>
    apply congrArg (Region.mk _)
    apply congrArg List.length
    cases j <;> rfl

theorem bounds (i : Image) : (routine 0#64 i).base.toNat + (routine 0#64 i).bytes ≤ 0x1ac8 := by
  cases i with
  | wrapper => decide +kernel
  | mul j =>
    cases j with
    | wrapper => decide +kernel
    | add j | double j =>
      cases j with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
  | affine j => cases j <;> decide +kernel
  | lift j =>
    cases j with
    | lift => decide +kernel
    | arithmetic op => cases op <;> decide +kernel

theorem length_fixed (base : Word) (i : Image) :
    (routine base i).bytes = (routine 0#64 i).bytes := by
  cases i with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op <;> rfl
  | affine j => cases j <;> rfl
  | lift j =>
    cases j with
    | lift => rfl
    | arithmetic op => cases op <;> rfl

end Discv5.Imported.Secp256k1ECDH.ARM64
