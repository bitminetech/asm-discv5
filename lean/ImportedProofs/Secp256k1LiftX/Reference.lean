import Proofs.P256ModPow.Arithmetic

namespace Discv5.Imported.Secp256k1LiftX

open Crypto.P256.ModPow (encodeMont decodeMont)

def prime : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f

def sqrtExponent : Nat := (prime + 1) / 4

def rhs (x : Nat) : Nat := (x ^ 3 + 7) % prime

def rootCandidate (x : Nat) : Nat := rhs x ^ sqrtExponent % prime

structure ProjectivePoint where
  x : Nat
  y : Nat
  z : Nat

/-- SEC 1 §2.3.4 for the secp256k1 field, in ordinary field coordinates.
The caller decodes the 32 x-coordinate octets as an unsigned big-endian integer. -/
def liftX (tag x : Nat) : Option ProjectivePoint :=
  if (tag = 2 ∨ tag = 3) ∧ x < prime then
    let y := rootCandidate x
    if y ^ 2 % prime = rhs x then
      some ⟨x, if y % 2 = tag % 2 then y else (prime - y) % prime, 1⟩
    else none
  else none

def montgomeryPoint (p : ProjectivePoint) : ProjectivePoint :=
  ⟨encodeMont prime p.x, encodeMont prime p.y, encodeMont prime p.z⟩

theorem prime_pos : 0 < prime := by decide +kernel

theorem radixCoprime : Nat.Coprime Crypto.P256.ModMul.radix prime := by decide +kernel

theorem montgomery_one : encodeMont prime 1 = 0x1000003d1 := by decide +kernel

theorem montgomery_seven : encodeMont prime 7 = 0x700001ab7 := by decide +kernel

theorem invalid_encoding (tag x : Nat) (invalid : ¬ ((tag = 2 ∨ tag = 3) ∧ x < prime)) :
    liftX tag x = none := by simp [liftX, invalid]

theorem rejected_candidate (tag x : Nat)
    (encoded : (tag = 2 ∨ tag = 3) ∧ x < prime)
    (wrongSquare : rootCandidate x ^ 2 % prime ≠ rhs x) :
    liftX tag x = none := by simp [liftX, encoded, wrongSquare]

end Discv5.Imported.Secp256k1LiftX
