import ImportedProofs.Secp256k1Sign.PinnedScan
import ImportedProofs.Secp256k1Verify.Scalar
import Proofs.Discv5IDVerifyCurve

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open Secp256k1Verify (order montgomeryR2 order_positive order_radix_coprime
  encode_mul_each child_power generator)
open Secp256k1PointMul (Affine scalarMul)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.ModPow (encodeMont decodeMont multiply_encoded)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
attribute [local irreducible] Fn.inv Point.mul

local instance : NeZero order := ⟨Nat.ne_of_gt order_positive⟩

def modularCalls (r d e k : Nat) : Nat :=
  let mul := referenceValue order
  let rr := mul r montgomeryR2
  let dd := mul d montgomeryR2
  let rd := mul rr dd
  let ee := mul e montgomeryR2
  let sum := (rd + ee) % order
  let kk := mul k montgomeryR2
  let inv := Crypto.P256.ModPow.referenceValue order kk (order - 2)
  decodeMont order (mul inv sum)

private theorem add_encoded (x y : Nat) :
    (encodeMont order x + encodeMont order y) % order = encodeMont order (x + y) := by
  unfold encodeMont
  rw [Nat.add_mul, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem modular_value (r d e k : Fn) (pos : 0 < k.val) :
    modularCalls r.val d.val e.val k.val = (k.inv * (e + r * d)).val := by
  have mul := fun a b => multiply_encoded order a b order_positive order_radix_coprime
  have quot := Secp256k1Verify.child_quotient (e.val + r.val * d.val) k.val pos k.isLt
  have reduce (x : Nat) : encodeMont order (x % order) = encodeMont order x := by
    simp only [encodeMont, Nat.mod_mul_mod]
  rw [reduce, child_power _ k.isLt, mul, Nat.mul_comm (e.val + r.val * d.val)] at quot
  unfold modularCalls
  dsimp only
  rw [encode_mul_each _ r.isLt, encode_mul_each _ d.isLt, mul, encode_mul_each _ e.isLt,
    add_encoded, encode_mul_each _ k.isLt, child_power _ k.isLt, mul, Nat.add_comm,
    decodeMont,quot,Nat.cast_add,Nat.cast_mul]
  have cast (a : Fn) : (a.val : ZMod order) = (a : ZMod order) := by
    apply ZMod.val_injective order
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show a.val < order from a.isLt)]
    rfl
  unfold Secp256k1Verify.inverse
  rw [cast,cast,cast,cast,← IDVerify.fn_inverse, mul_comm]
  rfl

theorem generator_mul (k : Fn) :
    IDVerify.affine (Point.mul k Point.generator) = scalarMul generator k.val :=
  IDVerify.affine_mul k (p := Point.generator) (by decide +kernel)

end Discv5.Imported.Secp256k1Sign
