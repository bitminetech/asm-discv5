import ImportedProofs.Secp256k1PublicKey.Generator

namespace Discv5.Imported.Secp256k1PublicKey

open Secp256k1PointDouble (FieldElement prime montgomeryDecode)
open Crypto.P256.ModMul (radix referenceValue)
open Crypto.P256.ModPow (decodeMont)

theorem affine_prime : Secp256k1PointAffine.prime = prime := rfl

theorem decodeMont_cast (coordinate : Nat) :
    (decodeMont prime coordinate : FieldElement) = montgomeryDecode coordinate := by
  let product := (coordinate : Int) * radix.gcdA prime
  have positive : (0 : Int) < prime := by
    exact_mod_cast Secp256k1PointDouble.prime_positive
  have asInt : (decodeMont prime coordinate : Int) = product % prime := by
    unfold decodeMont referenceValue
    simp only [Int.natCast_one, Int.mul_one]
    exact Int.toNat_of_nonneg (Int.emod_nonneg product (ne_of_gt positive))
  have eq := congrArg (fun x : Int => (x : FieldElement)) asInt
  simpa only [product, Int.cast_natCast, ZMod.intCast_mod, Int.cast_mul, montgomeryDecode,
    Secp256k1PointDouble.radixInverse] using eq

theorem exponent_inverse {z : FieldElement} (hz : z ≠ 0) :
    z ^ Secp256k1PointAffine.inverseExponent = z⁻¹ := by
  rw [← one_div]
  apply (eq_div_iff hz).2
  rw [← pow_succ]
  have exponent : Secp256k1PointAffine.inverseExponent + 1 = prime - 1 := by decide +kernel
  rw [exponent, ZMod.pow_card_sub_one_eq_one hz]

theorem affineCoordinate_eq {coordinate z : Nat} (hz : montgomeryDecode z ≠ 0) :
    Secp256k1PointAffine.affineCoordinate coordinate z =
      (montgomeryDecode coordinate / montgomeryDecode z).val := by
  unfold Secp256k1PointAffine.affineCoordinate
  rw [affine_prime]
  have encoded : ((decodeMont prime coordinate *
        decodeMont prime z ^ Secp256k1PointAffine.inverseExponent : Nat) : FieldElement) =
      montgomeryDecode coordinate / montgomeryDecode z := by
    rw [Nat.cast_mul, Nat.cast_pow, decodeMont_cast, decodeMont_cast,
      exponent_inverse hz, div_eq_mul_inv]
  rw [← encoded, ZMod.val_natCast]

theorem affine_matches {d x y z : Nat}
    (hd : validScalar d)
    (hmul : Secp256k1PointMul.Accumulates generator d
      (Secp256k1PointDouble.montgomeryPoint x y z)) :
    Matches d (.valid (encodeCoordinates (Secp256k1PointAffine.affine x y z).1
      (Secp256k1PointAffine.affine x y z).2)) := by
  obtain ⟨ax, ay, hfinite⟩ := valid_generator_multiple hd
  have h := hmul.2.trans hfinite
  have hz : montgomeryDecode z ≠ 0 := by
    intro hz
    simp [Secp256k1PointAdd.affine, Secp256k1PointDouble.montgomeryPoint, hz] at h
  simp only [Secp256k1PointAdd.affine, Secp256k1PointDouble.montgomeryPoint, hz, if_false,
    Option.some.injEq, Prod.mk.injEq] at h
  simp only [generator_affine] at hfinite
  refine ⟨hd, ax, ay, hfinite, ?_⟩
  simp only [Secp256k1PointAffine.affine, affineCoordinate_eq hz, h.1, h.2]

end Discv5.Imported.Secp256k1PublicKey
