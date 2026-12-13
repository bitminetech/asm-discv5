import ImportedProofs.Secp256k1PointDouble.Plan
import ImportedProofs.Secp256k1PointDouble.Prime
import Reference.P256ModMul

namespace Discv5.Imported.Secp256k1PointDouble

open Crypto.P256.ModMul (radix referenceValue)

instance : Fact (Nat.Prime prime) := ⟨prime_is_prime⟩

abbrev FieldElement := ZMod prime

def radixInverse : FieldElement := (radix.gcdA prime : Int)

def montgomeryDecode (value : Nat) : FieldElement := (value : FieldElement) * radixInverse

def Operation.residue : Operation → Nat → Nat → Nat
  | .add => fun a b => (a + b) % prime
  | .sub => fun a b => (a + prime - b) % prime
  | .mul => referenceValue prime

theorem prime_positive : 0 < prime := prime_is_prime.pos

theorem prime_le_radix : prime ≤ radix := by decide +kernel

theorem residue_reduced (op : Operation) (a b : Nat) : op.residue a b < prime := by
  cases op with
  | add => exact Nat.mod_lt _ prime_positive
  | sub => exact Nat.mod_lt _ prime_positive
  | mul =>
    change (((a : Int) * (b : Int) * radix.gcdA prime) % (prime : Int)).toNat < prime
    have positive : (0 : Int) < prime := by exact_mod_cast prime_positive
    have bounded := Int.emod_lt_of_pos ((a : Int) * (b : Int) * radix.gcdA prime) positive
    omega

private theorem modulus_zero : (prime : FieldElement) = 0 := ZMod.natCast_self prime

private theorem prime_radix_coprime : Nat.Coprime radix prime := by decide +kernel

private theorem inverse_correct : (radix : FieldElement) * radixInverse = 1 := by
  have bezout := Nat.gcd_eq_gcd_ab radix prime
  rw [show Nat.gcd radix prime = 1 from prime_radix_coprime] at bezout
  have eq := congrArg (fun x : Int => (x : FieldElement)) bezout
  simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, modulus_zero,
    zero_mul, add_zero, radixInverse] using eq.symm

theorem b3_reduced : 0x1500005025 < prime := by decide +kernel

theorem b3_decodes : montgomeryDecode 0x1500005025 = 21 := by
  have value : (0x1500005025 : Nat) = (21 * radix) % prime := by decide +kernel
  rw [value, montgomeryDecode, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, inverse_correct, mul_one]
  norm_num

theorem montgomery_residue (op : Operation) (a b : Nat) (rightBound : b < prime) :
    montgomeryDecode (op.residue a b) = op.eval (montgomeryDecode a) (montgomeryDecode b) := by
  cases op with
  | add =>
    simp only [Operation.residue, Operation.eval, montgomeryDecode, ZMod.natCast_mod, Nat.cast_add,
      add_mul]
  | sub =>
    have below : b ≤ a + prime := by omega
    simp only [Operation.residue, Operation.eval, montgomeryDecode, ZMod.natCast_mod,
      Nat.cast_sub below, Nat.cast_add, modulus_zero, add_zero, sub_mul]
  | mul =>
    let product := (a : Int) * (b : Int) * radix.gcdA prime
    have positive : (0 : Int) < prime := by exact_mod_cast prime_positive
    have nonnegative := Int.emod_nonneg product (ne_of_gt positive)
    have asInt : (referenceValue prime a b : Int) = product % prime :=
      Int.toNat_of_nonneg nonnegative
    have cast :
        (referenceValue prime a b : FieldElement) =
          (a : FieldElement) * (b : FieldElement) * radixInverse := by
      have eq := congrArg (fun x : Int => (x : FieldElement)) asInt
      simpa only [product, Int.cast_natCast, ZMod.intCast_mod, Int.cast_mul, radixInverse] using eq
    change (referenceValue prime a b : FieldElement) * radixInverse =
      ((a : FieldElement) * radixInverse) * ((b : FieldElement) * radixInverse)
    rw [cast]
    ring

def montgomeryPoint (x y z : Nat) : Point FieldElement :=
  ⟨montgomeryDecode x, montgomeryDecode y, montgomeryDecode z⟩

theorem calculate_doubles (x y z : Nat) (h : Valid (montgomeryPoint x y z)) :
    Doubles (montgomeryPoint x y z) (calculate (montgomeryPoint x y z)) := by
  rw [calculate_formula]
  apply formula_doubles _ h
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Discv5.Imported.Secp256k1PointDouble
