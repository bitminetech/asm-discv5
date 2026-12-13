import ImportedProofs.Secp256k1PublicKey.Coordinates
import ImportedProofs.Secp256k1PointMul.ARM64.Functional
import ImportedProofs.Secp256k1PointAffine.ARM64.FunctionalReplay

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Secp256k1PointMul.ARM64 (Invocation Output destination inputPoint scalarAt outputPoint)
open Secp256k1PointAffine.ARM64 (inputAffine outputAffine)

theorem child_arithmetic {base : BitVec 64} {inv : Invocation base} {restricted mulOut affineIn affineOut : State}
    (scalar : scalarAt inv.cpu = d) (valid : validScalar d)
    (point : inputPoint inv = generator)
    (computedValid : Secp256k1PointDouble.Valid (outputPoint inv restricted))
    (computed : Secp256k1PointAdd.affine (outputPoint inv restricted) =
      Secp256k1PointMul.scalarMul (Secp256k1PointAdd.affine (inputPoint inv)) (scalarAt inv.cpu))
    (input : affineIn.readReg64 .x1 = (destination inv.cpu).base)
    (linkedMemory : affineIn.mem = mulOut.mem)
    (samePoint : outputPoint inv restricted = outputPoint inv mulOut)
    (affineResult : outputAffine affineIn affineOut = inputAffine affineIn) :
    Matches d (.valid (encodeCoordinates (outputAffine affineIn affineOut).1
      (outputAffine affineIn affineOut).2)) := by
  rw [affineResult]
  unfold inputAffine
  rw [input, linkedMemory]
  apply affine_matches valid
  rw [samePoint, point, scalar] at computed
  rw [samePoint] at computedValid
  exact ⟨computedValid, computed⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
