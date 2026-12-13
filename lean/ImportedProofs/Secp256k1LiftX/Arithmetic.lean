import ImportedProofs.Secp256k1LiftX.Reference

namespace Discv5.Imported.Secp256k1LiftX

open Crypto.P256.ModMul (radix)
open Crypto.P256.ModPow (decodeMont encodeMont)

def multiply := Crypto.P256.ModMul.referenceValue prime

theorem montgomeryR2 : encodeMont prime radix = 0x1000007a2000e90a1 := by
  decide +kernel

theorem modulus_inverse : Crypto.P256.ModMul.Modulus prime 0xd838091dd2253531 :=
  ⟨prime_pos, by decide +kernel⟩

theorem encode_mod (n : Nat) : encodeMont prime (n % prime) = encodeMont prime n := by
  unfold encodeMont
  exact Nat.mod_mul_mod _ _ _

theorem encode_add (a b : Nat) :
    (encodeMont prime a + encodeMont prime b) % prime = encodeMont prime (a + b) := by
  unfold encodeMont
  rw [Nat.add_mul, ← Nat.add_mod]

theorem encode_mul (a b : Nat) :
    multiply (encodeMont prime a) (encodeMont prime b) = encodeMont prime (a * b) :=
  Crypto.P256.ModPow.multiply_encoded _ _ _ prime_pos radixCoprime

theorem decode_encode (n : Nat) : decodeMont prime (encodeMont prime n) = n % prime := by
  unfold decodeMont Crypto.P256.ModMul.referenceValue
  have inverse : (radix : Int) * radix.gcdA prime ≡ 1 [ZMOD prime] := by
    have bezout := Nat.gcd_eq_gcd_ab radix prime
    rw [show Nat.gcd radix prime = 1 from radixCoprime] at bezout
    have h : (radix : Int) * radix.gcdA prime + (prime : Int) * radix.gcdB prime = 1 := by
      exact_mod_cast bezout.symm
    apply Int.add_modulus_mul_modEq_iff.mp
    rw [h]
  have encoded : (encodeMont prime n : Int) ≡ (n : Int) * radix [ZMOD prime] := by
    simp only [encodeMont, Int.natCast_emod, Int.natCast_mul]
    exact Int.mod_modEq _ _
  have cancel : (n : Int) * radix * radix.gcdA prime ≡ (n : Int) [ZMOD prime] := by
    rw [Int.mul_assoc]
    simpa only [Int.mul_one] using inverse.mul_left (n : Int)
  have result := (encoded.mul_right (radix.gcdA prime)).trans cancel
  change ((encodeMont prime n : Int) * radix.gcdA prime) % prime = (n : Int) % prime at result
  rw [Int.natCast_one, Int.mul_one, result, ← Int.natCast_emod]
  exact Int.toNat_natCast _

theorem encode_input (x : Nat) (valid : x < prime) :
    multiply x 0x1000007a2000e90a1 = encodeMont prime x := by
  have roundTrip := Crypto.P256.ModPow.decode_encode prime x prime_pos radixCoprime valid
  calc
    _ = multiply (encodeMont prime (decodeMont prime x)) (encodeMont prime radix) := by
      rw [roundTrip, montgomeryR2]
    _ = encodeMont prime (decodeMont prime x * radix) := encode_mul _ _
    _ = encodeMont prime (encodeMont prime (decodeMont prime x)) := (encode_mod _).symm
    _ = _ := congrArg (encodeMont prime) roundTrip

theorem rhs_encoded (x : Nat) :
    (multiply (multiply (encodeMont prime x) (encodeMont prime x)) (encodeMont prime x) +
      0x700001ab7) % prime = encodeMont prime (rhs x) := by
  rw [encode_mul, encode_mul, ← montgomery_seven, encode_add, rhs, encode_mod]
  rw [show x ^ 3 = x * x * x by ring]

theorem candidate_encoded (x : Nat) :
    Crypto.P256.ModPow.referenceValue prime (encodeMont prime (rhs x)) sqrtExponent =
      encodeMont prime (rootCandidate x) := by
  simp only [Crypto.P256.ModPow.referenceValue, decode_encode, rootCandidate, encode_mod]
  rw [show rhs x % prime = rhs x by simp [rhs]]

theorem square_check (x : Nat) :
    multiply (encodeMont prime (rootCandidate x)) (encodeMont prime (rootCandidate x)) =
        encodeMont prime (rhs x) ↔
      rootCandidate x ^ 2 % prime = rhs x := by
  rw [encode_mul, pow_two]
  constructor
  · intro same
    simpa only [decode_encode, rhs, Nat.mod_mod] using congrArg (decodeMont prime) same
  · intro same
    rw [← encode_mod, same]

theorem parity_operand (x : Nat) :
    multiply (encodeMont prime (rootCandidate x)) 1 = rootCandidate x := by
  change decodeMont prime (encodeMont prime (rootCandidate x)) = _
  rw [decode_encode, rootCandidate, Nat.mod_mod]

theorem subtract_zero (y : Nat) (bounded : y < prime) :
    (prime - encodeMont prime y) % prime = encodeMont prime ((prime - y) % prime) := by
  rw [encode_mod]
  have encoded : encodeMont prime y < prime := Nat.mod_lt _ prime_pos
  apply Int.ofNat.inj
  change (((prime - encodeMont prime y) % prime : Nat) : Int) =
    (encodeMont prime (prime - y) : Int)
  rw [Int.natCast_emod, Int.natCast_sub encoded.le]
  simp only [encodeMont, Int.natCast_emod, Int.natCast_mul, Int.natCast_sub bounded.le]
  rw [Int.sub_emod_emod, Int.sub_mul, Int.mul_sub_emod_self_left, Int.sub_emod_left]

theorem choose_y (tag x : Nat) (encoded : (tag = 2 ∨ tag = 3) ∧ x < prime)
    (square : multiply (encodeMont prime (rootCandidate x)) (encodeMont prime (rootCandidate x)) =
      encodeMont prime (rhs x)) :
    (liftX tag x).map montgomeryPoint =
      some ⟨encodeMont prime x,
        if multiply (encodeMont prime (rootCandidate x)) 1 % 2 = tag % 2
        then encodeMont prime (rootCandidate x)
        else (prime - encodeMont prime (rootCandidate x)) % prime, 0x1000003d1⟩ := by
  have squareMatches := (square_check x).mp square
  have rootBounded : rootCandidate x < prime := Nat.mod_lt _ prime_pos
  rw [liftX, if_pos encoded, if_pos squareMatches, parity_operand]
  by_cases same : rootCandidate x % 2 = tag % 2 <;>
    simp [montgomeryPoint, same, montgomery_one, subtract_zero, rootBounded]

end Discv5.Imported.Secp256k1LiftX
