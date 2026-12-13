import Proofs.P256ModPow.Arithmetic

namespace Discv5.Imported.Secp256k1PointAffine

open Crypto.P256.ModMul (radix)
open Crypto.P256.ModPow (decodeMont encodeMont)

def prime : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f

def inverseExponent : Nat := prime - 2

def affineCoordinate (coordinate z : Nat) : Nat :=
  (decodeMont prime coordinate * decodeMont prime z ^ inverseExponent) % prime

def affine (x y z : Nat) : Nat × Nat :=
  (affineCoordinate x z, affineCoordinate y z)

theorem prime_pos : 0 < prime := by decide +kernel

theorem record_inverse : Crypto.P256.ModMul.Modulus prime 0xd838091dd2253531 :=
  ⟨prime_pos, by decide +kernel⟩

theorem record_one : encodeMont prime 1 = 0x1000003d1 := by decide +kernel

private theorem radix_coprime : Nat.Coprime radix prime := by decide +kernel

theorem inverse_result_reduced (z : Nat) :
    Crypto.P256.ModPow.referenceValue prime z inverseExponent < prime :=
  Nat.mod_lt _ prime_pos

private theorem decode_encoded (n : Nat) : decodeMont prime (encodeMont prime n) = n % prime := by
  unfold decodeMont Crypto.P256.ModMul.referenceValue
  have one : (radix : Int) * radix.gcdA prime ≡ 1 [ZMOD prime] := by
    have bezout := Nat.gcd_eq_gcd_ab radix prime
    rw [show Nat.gcd radix prime = 1 from radix_coprime] at bezout
    have h : (radix : Int) * radix.gcdA prime + (prime : Int) * radix.gcdB prime = 1 := by
      exact_mod_cast bezout.symm
    apply Int.add_modulus_mul_modEq_iff.mp
    rw [h]
  have rep : (encodeMont prime n : Int) ≡ (n : Int) * radix [ZMOD prime] := by
    simp only [encodeMont, Int.natCast_emod, Int.natCast_mul]
    exact Int.mod_modEq _ _
  have simplify : (n : Int) * radix * radix.gcdA prime ≡ (n : Int) [ZMOD prime] := by
    rw [Int.mul_assoc]
    simpa only [Int.mul_one] using one.mul_left (n : Int)
  have eq := (rep.mul_right (radix.gcdA prime)).trans simplify
  change ((encodeMont prime n : Int) * radix.gcdA prime) % prime = (n : Int) % prime at eq
  rw [Int.natCast_one, Int.mul_one, eq, ← Int.natCast_emod]
  exact Int.toNat_natCast _

theorem multiply_then_decode (coordinate z : Nat) (coordinateReduced : coordinate < prime) :
    Crypto.P256.ModMul.referenceValue prime
      (Crypto.P256.ModMul.referenceValue prime coordinate
        (Crypto.P256.ModPow.referenceValue prime z inverseExponent)) 1 =
      affineCoordinate coordinate z := by
  let zinv := decodeMont prime z ^ inverseExponent
  have input := Crypto.P256.ModPow.decode_encode prime coordinate prime_pos radix_coprime coordinateReduced
  have montgomery :
      Crypto.P256.ModMul.referenceValue prime coordinate (encodeMont prime zinv) =
        encodeMont prime (decodeMont prime coordinate * zinv) := by
    calc
      _ = Crypto.P256.ModMul.referenceValue prime
          (encodeMont prime (decodeMont prime coordinate)) (encodeMont prime zinv) := by rw [input]
      _ = _ := Crypto.P256.ModPow.multiply_encoded _ _ _ prime_pos radix_coprime
  change decodeMont prime (Crypto.P256.ModMul.referenceValue prime coordinate (encodeMont prime zinv)) = _
  rw [montgomery, decode_encoded]
  rfl

theorem infinity (x y : Nat) : affine x y 0 = (0, 0) := by
  have zero : decodeMont prime 0 = 0 := by
    simp [decodeMont, Crypto.P256.ModMul.referenceValue]
  have exp : inverseExponent ≠ 0 := by decide +kernel
  simp [affine, affineCoordinate, zero, zero_pow exp]

end Discv5.Imported.Secp256k1PointAffine
