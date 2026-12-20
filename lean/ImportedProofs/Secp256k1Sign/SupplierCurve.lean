import Proofs.Secp256k1Sign.Arithmetic
import ImportedProofs.Secp256k1Sign.Round

namespace Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open Crypto.Secp256k1.Sign (generatorX generatorX_eq scalarCalls)
set_option maxHeartbeats 550000
set_option maxRecDepth 20000
attribute [local irreducible] Point.mul EthLib.Cryptography.Secp256k1.Point.mul

private theorem generator :
    IDVerify.toGroup Point.generator (by decide +kernel) =
      EthLib.Cryptography.Secp256k1.Point.generator.toPoint := by
  symm
  rw [EthLib.Cryptography.Secp256k1.Point.generator,
    EthLib.Cryptography.Secp256k1.Point.toPoint_affine
      EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator]
  rfl

def xValue : Point → Nat
  | .infinity => 0
  | .affine x _ => x.val

theorem generator_value (k : Fn) (pos : 0 < k.val) :
    generatorX k = xValue (Point.mul k Point.generator) := by
  have same : k.val • IDVerify.toGroup Point.generator (by decide +kernel) =
      (EthLib.Cryptography.Secp256k1.Point.mul k EthLib.Cryptography.Secp256k1.Point.generator).toPoint := by
    rw [generator]
    exact (EthLib.Cryptography.Secp256k1.Point.toPoint_mul k
      EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator).symm
  rw [generatorX_eq _ pos, IDVerify.mul_group k (p := Point.generator) (by decide +kernel),same]
  have ok := EthLib.Cryptography.Secp256k1.Point.isOnCurve_mul k
    EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator
  cases h : EthLib.Cryptography.Secp256k1.Point.mul k
      EthLib.Cryptography.Secp256k1.Point.generator with
  | infinity => rfl
  | affine x y =>
    rw [h] at ok
    rw [EthLib.Cryptography.Secp256k1.Point.toPoint_affine ok]
    rfl

theorem scalar_value (r d e k : Fn) (pos : 0 < k.val) :
    scalarCalls r.val d.val e.val k.val = (k.inv * (e + r * d)).val := by
  rw [← modular_value r d e k pos]
  have m : Crypto.Secp256k1.Sign.R2 = Secp256k1Verify.montgomeryR2 := by decide +kernel
  unfold scalarCalls modularCalls
  rw [m]
  rfl

end Discv5.Imported.Secp256k1Sign.Supplier
