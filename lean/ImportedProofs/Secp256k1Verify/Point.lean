import ImportedProofs.Secp256k1Verify.Scalar
import ImportedProofs.Secp256k1LiftX.Arithmetic
import ImportedProofs.Secp256k1PointAffine.Arithmetic

namespace Discv5.Imported.Secp256k1Verify

open Secp256k1PointDouble (FieldElement Point Valid OnCurve montgomeryDecode montgomeryPoint prime)
open Secp256k1PointAdd (Adds affine)
open Secp256k1PointMul (Accumulates)
open Crypto.P256.ModPow (decodeMont encodeMont)
open Crypto.P256.ModMul (radix)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem cast_decode (value : Nat) :
    (decodeMont prime value : FieldElement) = montgomeryDecode value := by
  let product := (value : Int) * radix.gcdA prime
  have modulusPositive : (prime : Int) > 0 := by
    exact_mod_cast Secp256k1PointDouble.prime_positive
  have representative : (decodeMont prime value : Int) = product % prime := by
    change ((((value : Int) * 1 * radix.gcdA prime) % prime).toNat : Int) = product % prime
    simp only [Int.mul_one]
    exact Int.toNat_of_nonneg (Int.emod_nonneg product (ne_of_gt modulusPositive))
  have congruence := congrArg (fun x : Int => (x : FieldElement)) representative
  simpa only [product, Int.cast_natCast, ZMod.intCast_mod, Int.cast_mul, montgomeryDecode,
    Secp256k1PointDouble.radixInverse] using congruence

theorem decode_point {p : Secp256k1LiftX.ProjectivePoint} :
    let m := Secp256k1LiftX.montgomeryPoint p
    montgomeryPoint m.x m.y m.z = ⟨(p.x : FieldElement), (p.y : FieldElement), (p.z : FieldElement)⟩ := by
  dsimp only [Secp256k1LiftX.montgomeryPoint, montgomeryPoint]
  have decode (x : Nat) : montgomeryDecode (encodeMont Secp256k1LiftX.prime x) = (x : FieldElement) := by
    rw [← cast_decode]
    have roundtrip : decodeMont prime (encodeMont Secp256k1LiftX.prime x) = x % prime :=
      Secp256k1LiftX.decode_encode x
    rw [roundtrip, ZMod.natCast_mod]
  rw [decode, decode, decode]

theorem lift_valid {tag x : Nat} {p : Secp256k1LiftX.ProjectivePoint}
    (lifted : Secp256k1LiftX.liftX tag x = some p) :
    let m := Secp256k1LiftX.montgomeryPoint p
    Valid (montgomeryPoint m.x m.y m.z) ∧
    affine (montgomeryPoint m.x m.y m.z) = some ((p.x : FieldElement), (p.y : FieldElement)) := by
  dsimp only
  obtain ⟨_, _, hx, _, hz, _, equation⟩ := Secp256k1LiftX.successful_point tag x p lifted
  have equation' : p.y ^ 2 % prime = (x ^ 3 + 7) % prime := equation
  have cast := congrArg (fun n : Nat => (n : FieldElement)) equation'
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at cast
  rw [decode_point, hz]
  simp only [Nat.cast_one]
  refine ⟨⟨?_, .inr (.inr one_ne_zero)⟩, ?_⟩
  · simpa only [OnCurve, one_pow, mul_one, hx] using cast
  · simp only [affine, one_ne_zero, if_false, div_one]

def generatorProjective : Point FieldElement :=
  ⟨(generatorX : FieldElement), (generatorY : FieldElement), 1⟩

theorem generator_valid : Valid generatorProjective := by
  refine ⟨?_, .inr (.inr one_ne_zero)⟩
  change (generatorY : FieldElement) ^ 2 * 1 = (generatorX : FieldElement) ^ 3 + 7 * 1 ^ 3
  decide +kernel

theorem generator_affine : affine generatorProjective = generator := by
  simp [generatorProjective, affine, generator]

theorem generator_bytes :
    montgomeryPoint
      0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097
      0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2
      0x1000003d1 = generatorProjective := by
  have witness := @decode_point ⟨generatorX, generatorY, 1⟩
  have x : encodeMont Secp256k1LiftX.prime generatorX =
      0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097 := by decide +kernel
  have y : encodeMont Secp256k1LiftX.prime generatorY =
      0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2 := by decide +kernel
  simpa only [Secp256k1LiftX.montgomeryPoint, x, y, Secp256k1LiftX.montgomery_one,
    Nat.cast_one, generatorProjective] using witness

theorem child_sum {key a b c : Point FieldElement} {u₁ u₂ : Nat}
    (first : Accumulates generatorProjective u₁ a) (second : Accumulates key u₂ b)
    (combined : Adds a b c) :
    affine c = verificationPoint (affine key) u₁ u₂ := by
  rw [combined.2, first.2, second.2, generator_affine, verificationPoint]

private theorem power_inverse (z : FieldElement) : z ^ (prime - 2) = z⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, zero_pow (by decide +kernel : prime - 2 ≠ 0)]
  have fermat := ZMod.pow_card_sub_one_eq_one hz
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz, ← pow_succ', show prime - 2 + 1 = prime - 1 by decide +kernel, fermat]

theorem child_affine_x (x z : Nat) :
    Secp256k1PointAffine.affineCoordinate x z =
      (montgomeryDecode x / montgomeryDecode z).val := by
  let got := Secp256k1PointAffine.affineCoordinate x z
  have cast : (got : FieldElement) = montgomeryDecode x / montgomeryDecode z := by
    change (((decodeMont prime x * decodeMont prime z ^ (prime - 2)) % prime : Nat) : FieldElement) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, cast_decode, cast_decode, power_inverse,
      div_eq_mul_inv]
  rw [← cast, ZMod.val_natCast]
  exact (Nat.mod_mod _ _).symm

private theorem x_check (r : Nat) (x y z : FieldElement) (rPositive : 0 < r) :
    decide ((x / z).val % order = r) = checkPoint r (affine ⟨x, y, z⟩) := by
  unfold affine
  dsimp only
  by_cases hz : z = 0
  · rw [hz, div_zero, ZMod.val_zero, Nat.zero_mod, if_pos rfl]
    exact decide_eq_false (Nat.ne_of_lt rPositive)
  · rw [if_neg hz]
    rfl

theorem child_check (r x y z : Nat) (rPositive : 0 < r) :
    decide ((Secp256k1PointAffine.affine x y z).1 % order = r) =
      checkPoint r (affine (montgomeryPoint x y z)) := by
  change decide (Secp256k1PointAffine.affineCoordinate x z % order = r) =
    checkPoint r (affine ⟨montgomeryDecode x, montgomeryDecode y, montgomeryDecode z⟩)
  rw [child_affine_x]
  exact x_check r _ _ _ rPositive

end Discv5.Imported.Secp256k1Verify
