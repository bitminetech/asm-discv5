import ImportedProofs.Secp256k1Verify.Spec
import Proofs.P256ModPow.Arithmetic

namespace Discv5.Imported.Secp256k1Verify

open Crypto.P256.ModPow (decodeMont encodeMont)
open Crypto.P256.ModMul (radix)

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

def montgomeryWord : Nat := 0x4b0dff665588b13f

def montgomeryR2 : Nat := 0x9d671cd581c69bc5e697f5e45bcd07c6741496c20e7cf878896cf21467d7d140

theorem order_positive : 0 < order := order_prime.pos

theorem order_radix_coprime : Nat.Coprime radix order := by decide +kernel

theorem modulus_record : Crypto.P256.ModMul.Modulus order montgomeryWord := by
  exact ⟨order_positive, by decide +kernel⟩

theorem montgomeryR2_eq : montgomeryR2 = encodeMont order radix := by decide +kernel

theorem encode_lt (x : Nat) : encodeMont order x < order := Nat.mod_lt _ order_positive

private theorem decode_encode_mod (m x : Nat) (coprime : Nat.Coprime radix m) :
    decodeMont m (encodeMont m x) = x % m := by
  unfold decodeMont Crypto.P256.ModMul.referenceValue
  have bezout := Nat.gcd_eq_gcd_ab radix m
  rw [show Nat.gcd radix m = 1 from coprime] at bezout
  have bezoutEquality : (radix : Int) * radix.gcdA m + (m : Int) * radix.gcdB m = 1 := by
    exact_mod_cast bezout.symm
  have one : (radix : Int) * radix.gcdA m ≡ 1 [ZMOD m] := by
    apply Int.add_modulus_mul_modEq_iff.mp
    rw [bezoutEquality]
  have rep : (encodeMont m x : Int) ≡ (x : Int) * radix [ZMOD m] := by
    simp only [encodeMont, Int.natCast_emod, Int.natCast_mul]
    exact Int.mod_modEq _ _
  have cancel := (rep.mul_right (radix.gcdA m)).trans
    (show (x : Int) * radix * radix.gcdA m ≡ (x : Int) [ZMOD m] by
      rw [Int.mul_assoc]
      simpa only [Int.mul_one] using one.mul_left (x : Int))
  change ((encodeMont m x : Int) * radix.gcdA m) % m = (x : Int) % m at cancel
  rw [Int.natCast_one, Int.mul_one, cancel, ← Int.natCast_emod]
  exact Int.toNat_natCast _

private theorem decode_encoded (x : Nat) : decodeMont order (encodeMont order x) = x % order :=
  decode_encode_mod order x order_radix_coprime

theorem encode_mul_each (a : Nat) (bound : a < order) :
    Crypto.P256.ModMul.referenceValue order a montgomeryR2 = encodeMont order a := by
  conv_lhs =>
    rw [montgomeryR2_eq, ← Crypto.P256.ModPow.decode_encode order a order_positive order_radix_coprime bound]
  rw [Crypto.P256.ModPow.multiply_encoded _ _ _ order_positive order_radix_coprime]
  let decoded := decodeMont order a
  have normalize (x : Nat) : encodeMont order x = encodeMont order (x % order) := by
    unfold encodeMont
    simp only [Nat.mod_mul_mod]
  rw [normalize (decoded * radix)]
  change encodeMont order (encodeMont order decoded) = encodeMont order a
  exact congrArg (encodeMont order) (Crypto.P256.ModPow.decode_encode order a order_positive order_radix_coprime bound)

theorem inverse_eq_power {s : Nat} (positive : 0 < s) (bound : s < order) :
    inverse s = (s : ZMod order) ^ (order - 2) := by
  have nz : (s : ZMod order) ≠ 0 := by
    intro zero
    have v := congrArg ZMod.val zero
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt bound, Nat.ne_of_gt positive] at v
  have fermat := ZMod.pow_card_sub_one_eq_one nz
  unfold inverse
  apply (mul_left_cancel₀ nz)
  rw [mul_inv_cancel₀ nz, ← pow_succ', show order - 2 + 1 = order - 1 by decide +kernel, fermat]

theorem child_power (s : Nat) (bound : s < order) :
    Crypto.P256.ModPow.referenceValue order (encodeMont order s) (order - 2) =
      encodeMont order (s ^ (order - 2)) := by
  rw [Crypto.P256.ModPow.referenceValue, decode_encoded, Nat.mod_eq_of_lt bound]

theorem child_quotient (a s : Nat) (positive : 0 < s) (bound : s < order) :
    Crypto.P256.ModMul.referenceValue order
      (Crypto.P256.ModMul.referenceValue order (encodeMont order (a % order))
        (Crypto.P256.ModPow.referenceValue order (encodeMont order s) (order - 2))) 1 =
      ((a : ZMod order) * inverse s).val := by
  rw [child_power s bound, Crypto.P256.ModPow.multiply_encoded _ _ _ order_positive order_radix_coprime,
      show Crypto.P256.ModMul.referenceValue order _ 1 = decodeMont order _ from rfl,
      decode_encoded, inverse_eq_power positive bound, ← Nat.cast_pow, ← Nat.cast_mul,
      ZMod.val_natCast]
  simp only [Nat.mod_mul_mod]

end Discv5.Imported.Secp256k1Verify
