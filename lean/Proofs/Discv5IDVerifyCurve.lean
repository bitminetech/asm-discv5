import Proofs.Discv5IDVerifyFields
import ImportedProofs.Secp256k1PublicKey.Generator

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1PointDouble (FieldElement affineDouble)
open Secp256k1PointAdd (groupAdd secant)
open Secp256k1PointMul (Affine scalarMul)
open Secp256k1PublicKey (curve eraseProof eraseProof_add eraseProof_nsmul)
open WeierstrassCurve.Affine

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

def affine : Point → Affine
  | .infinity => none
  | .affine x y => some (x, y)

private theorem affine_injective : Function.Injective affine := by
  rintro (_ | ⟨x, y⟩) (_ | ⟨u, v⟩) eq <;> simp_all [affine]

theorem affine_onCurve (x y : Fp) :
    (Point.affine x y).isOnCurve = true ↔ curve.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change (y * y == x * x * x + b) = true ↔ _
  rw [beq_iff_eq]
  simp only [curve]
  change (y : FieldElement) * y = x * x * x + 7 ↔ _
  simp [pow_succ, mul_assoc]
  rfl

local instance : curve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr (by decide +kernel)

def toGroup (p : Point) (valid : p.isOnCurve = true) : curve.Point :=
  match p with
  | .infinity => 0
  | .affine x y => .some x y (equation_iff_nonsingular.mp ((affine_onCurve x y).mp valid))

def fromGroup : curve.Point → Point
  | .zero => .infinity
  | .some x y _ => .affine x y

theorem fromGroup_valid (p : curve.Point) : (fromGroup p).isOnCurve = true := by
  cases p with
  | zero => rfl
  | some x y h => exact (affine_onCurve x y).mpr h.1

theorem erase_toGroup (p : Point) (h : p.isOnCurve = true) :
    eraseProof (toGroup p h) = affine p := by
  cases p <;> rfl

theorem affine_fromGroup (p : curve.Point) : affine (fromGroup p) = eraseProof p := by
  cases p <;> rfl

theorem toGroup_fromGroup (p : curve.Point) :
    toGroup (fromGroup p) (fromGroup_valid p) = p := by
  cases p <;> rfl

private def inverseFp (x : FieldElement) : FieldElement := Fp.inv x

private theorem inverseFp_eq (x : FieldElement) : inverseFp x = x⁻¹ :=
  fp_inverse x

private theorem affine_coords_add (x y u v : FieldElement)
    (hp : (Point.affine x y).isOnCurve = true) (hq : (Point.affine u v).isOnCurve = true) :
    affine (Point.add (.affine x y) (.affine u v)) = groupAdd (some (x, y)) (some (u, v)) := by
  change affine (if x = u then
      if v = -y then .infinity else
        let slope : FieldElement := 3 * x * x * inverseFp (2 * y)
        let x₃ := slope * slope - x - u
        .affine x₃ (slope * (x - x₃) - y)
    else
      let slope : FieldElement := (v - y) * inverseFp (u - x)
      let x₃ := slope * slope - x - u
      .affine x₃ (slope * (x - x₃) - y)) =
      if x = u then
        if y = v ∧ y ≠ 0 then some (affineDouble x y) else none
      else some (secant x y u v)
  by_cases hx : x = u
  · subst u
    have positions : v = y ∨ v = -y := by
      have eq := curve.Y_eq_of_X_eq ((affine_onCurve x v).mp hq) ((affine_onCurve x y).mp hp) rfl
      simpa only [WeierstrassCurve.Affine.negY, curve, zero_mul, sub_zero] using eq
    have opposite_zero (same : y = -y) : y = 0 := by
      have two : (2 : FieldElement) ≠ 0 := by decide +kernel
      have zero : (2 : FieldElement) * y = 0 := by linear_combination same
      exact (mul_eq_zero.mp zero).resolve_left two
    rcases positions with same | opposite
    · subst v
      by_cases zero : y = 0
      · subst y
        simp [affine]
      · have nonOpposite : y ≠ -y := fun h => zero (opposite_zero h)
        simp only [eq_self, if_true, nonOpposite, if_false, true_and, if_pos zero, affine,
          Option.some.injEq, Prod.mk.injEq, affineDouble]
        rw [inverseFp_eq]
        constructor <;> simp only [div_eq_mul_inv] <;> ring
    · have different : ¬ (y = -y ∧ y ≠ 0) := by
        rintro ⟨equal, nonzero⟩
        exact nonzero (opposite_zero equal)
      simp only [eq_self, if_true, opposite, different, if_false, affine]
  · simp only [hx, if_false, affine, secant, Option.some.injEq, Prod.mk.injEq]
    rw [inverseFp_eq]
    constructor <;> simp only [div_eq_mul_inv] <;> ring

theorem affine_add {p q : Point} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    affine (p + q) = groupAdd (affine p) (affine q) := by
  cases p with
  | infinity => cases q <;> rfl
  | affine x y =>
    cases q with
    | infinity => rfl
    | affine u v => exact affine_coords_add x y u v hp hq

theorem group_add {p q : Point} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    p + q = fromGroup (toGroup p hp + toGroup q hq) := by
  apply affine_injective
  rw [affine_fromGroup, eraseProof_add, erase_toGroup, erase_toGroup, affine_add hp hq]

theorem mulBits_group (fuel k : Nat) (p : curve.Point) (fits : k < 2 ^ fuel) :
    Point.mulBits fuel k (fromGroup p) = fromGroup (k • p) := by
  induction fuel generalizing k p with
  | zero =>
    have zero : k = 0 := by simpa using fits
    rw [zero, zero_nsmul]
    rfl
  | succ fuel ih =>
    have halfFits : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at fits; omega
    have joined : fromGroup p + fromGroup p = fromGroup (p + p) := by
      rw [group_add (fromGroup_valid p) (fromGroup_valid p), toGroup_fromGroup]
    rw [Point.mulBits, joined, ih _ _ halfFits]
    split
    · rw [group_add (fromGroup_valid p) (fromGroup_valid _), toGroup_fromGroup, toGroup_fromGroup]
      apply congrArg fromGroup
      calc
        p + (k / 2) • (p + p) = (1 + k / 2 * 2) • p := by
          rw [add_nsmul, one_nsmul, mul_nsmul, two_nsmul, nsmul_add]
        _ = k • p := by rw [show 1 + k / 2 * 2 = k by omega]
    · rw [← two_nsmul p, ← mul_nsmul, show 2 * (k / 2) = k by omega]

theorem mul_group (k : Fn) {p : Point} (hp : p.isOnCurve = true) :
    p.mul k = fromGroup (k.val • toGroup p hp) := by
  have repr : fromGroup (toGroup p hp) = p := by
    apply affine_injective
    rw [affine_fromGroup, erase_toGroup]
  have fits : k.val < 2 ^ 256 := k.isLt.trans (by decide +kernel)
  change Point.mulBits 256 k.val p = _
  exact congrArg (Point.mulBits 256 k.val) repr.symm |>.trans (mulBits_group 256 _ _ fits)

theorem affine_mul (k : Fn) {p : Point} (hp : p.isOnCurve = true) :
    affine (p.mul k) = scalarMul (affine p) k.val := by
  rw [mul_group k hp, affine_fromGroup, eraseProof_nsmul, erase_toGroup]

theorem mul_valid (k : Fn) {p : Point} (hp : p.isOnCurve = true) :
    (p.mul k).isOnCurve = true := by
  rw [mul_group k hp]
  exact fromGroup_valid _


end Discv5.IDVerify
