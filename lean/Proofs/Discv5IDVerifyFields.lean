import EthLibIdentity.Networking.Discv5.Identity
import ImportedProofs.Secp256k1Verify.Spec

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1PointDouble (FieldElement)
open Secp256k1Verify (order)
open Secp256k1LiftX (prime prime_is_prime)

local instance : Fact (Nat.Prime prime) := ⟨prime_is_prime⟩
local instance : Fact (Nat.Prime order) := ⟨Secp256k1Verify.order_prime⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Fin.CommRing in
private theorem pow_bits {m : Nat} [NeZero m] (fuel : Nat) (a : Fin m) (e : Nat)
    (fits : e < 2 ^ fuel) :
    EthLibIdentity.Cryptography.Secp256k1.Fin.powBits fuel a e = a ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have zero : e = 0 := by simpa using fits
    simp [zero, EthLibIdentity.Cryptography.Secp256k1.Fin.powBits]
  | succ fuel ih =>
    have halfFits : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at fits; omega
    rw [EthLibIdentity.Cryptography.Secp256k1.Fin.powBits, ih _ _ halfFits]
    have twice : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
      exact (congrArg (fun b : Fin m => b ^ (e / 2)) (pow_two a).symm).trans
        (pow_mul a 2 (e / 2)).symm
    rw [twice]
    split
    · exact (pow_succ' a (2 * (e / 2))).symm.trans (congrArg (fun k : Nat => a ^ k) (by omega))
    · congr 1
      omega

private theorem fermat_inverse {m : Nat} [NeZero m] [Fact (Nat.Prime m)]
    (two : 2 < m) (x : ZMod m) : x ^ (m - 2) = x⁻¹ := by
  by_cases h : x = 0
  · simp [h, Nat.sub_ne_zero_of_lt two]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h

theorem fp_pow (x : Fp) (exponent : Nat) (fits : exponent < 2 ^ 256) :
    (show FieldElement from x.pow exponent) = (show FieldElement from x) ^ exponent := by
  exact pow_bits 256 x exponent fits

theorem fp_inverse (x : Fp) :
    (show FieldElement from x.inv) = (show FieldElement from x)⁻¹ := by
  change (show FieldElement from x.pow (prime - 2)) = _
  rw [fp_pow x (prime - 2) (by decide +kernel)]
  exact fermat_inverse (m := prime) (by decide +kernel) x

theorem fn_pow (x : Fn) (exponent : Nat) (fits : exponent < 2 ^ 256) :
    (show ZMod order from x.pow exponent) = (show ZMod order from x) ^ exponent := by
  exact pow_bits 256 x exponent fits

theorem fn_inverse (x : Fn) :
    (show ZMod order from x.inv) = (show ZMod order from x)⁻¹ := by
  change (show ZMod order from x.pow (order - 2)) = _
  rw [fn_pow x (order - 2) (by decide +kernel)]
  exact fermat_inverse (m := order) (by decide +kernel) x

end Discv5.IDVerify
