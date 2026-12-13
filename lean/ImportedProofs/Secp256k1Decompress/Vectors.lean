import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Imported.Secp256k1Decompress

open Secp256k1LiftX (prime sqrtExponent rhs rootCandidate liftX)

private def power : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    let half := power fuel b (e / 2)
    ((half * half % prime) * (if e % 2 = 0 then 1 else b)) % prime

private theorem power_eq (fuel b e : Nat) (fits : e < 2 ^ fuel) :
    power fuel b e = b ^ e % prime := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by omega
    subst e
    rfl
  | succ fuel ih =>
    have within : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at fits
      omega
    have div := Nat.mod_add_div e 2
    have factor : e = e / 2 + e / 2 + e % 2 := by omega
    rw [power, ih _ within]
    have tail : (if e % 2 = 0 then 1 else b) = b ^ (e % 2) := by
      split <;> rename_i h
      · simp [h]
      · have one : e % 2 = 1 := by omega
        simp [one]
    rw [tail]
    conv_rhs => rw [factor, pow_add, pow_add]
    rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)), Nat.mul_mod (b ^ (e / 2))]
    simpa only [Nat.mod_mod] using
      (Nat.mul_mod ((b ^ (e / 2) % prime * (b ^ (e / 2) % prime)) % prime) (b ^ (e % 2)) prime)

private def run (tag x : Nat) : Option (List UInt8) :=
  if (tag = 2 ∨ tag = 3) ∧ x < prime then
    let y := power 256 (rhs x) sqrtExponent
    if y ^ 2 % prime = rhs x then
      some (coordinateBytes x ++ coordinateBytes (if y % 2 = tag % 2 then y else (prime - y) % prime))
    else none
  else none

private theorem run_eq (tag x : Nat) : run tag x = reference tag x := by
  have checked := power_eq 256 (rhs x) sqrtExponent (by decide +kernel)
  unfold run reference liftX
  rw [show power 256 (rhs x) sqrtExponent = rootCandidate x from checked]
  split <;> rename_i valid
  · dsimp only
    split <;> rfl
  · rfl

private def gx : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private def gy : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem vectors :
    reference 2 gx = some (coordinateBytes gx ++ coordinateBytes gy) ∧
    reference 3 gx = some (coordinateBytes gx ++ coordinateBytes (prime - gy)) ∧
    reference 4 gx = none ∧
    reference 2 prime = none ∧
    reference 3 (2 ^ 256 - 1) = none ∧
    reference 2 0 = none := by
  simp only [← run_eq]
  decide +kernel

end Discv5.Imported.Secp256k1Decompress
