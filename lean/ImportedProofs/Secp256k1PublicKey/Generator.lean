import ImportedProofs.Secp256k1PublicKey.OrderPrime
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement

namespace Discv5.Imported.Secp256k1PublicKey

open Secp256k1PointDouble (FieldElement affineDouble)
open Secp256k1PointAdd (affine groupAdd secant)
open Secp256k1PointMul (scalarMul scalarMul_zero)
open WeierstrassCurve.Affine

def curve : WeierstrassCurve.Affine FieldElement := ⟨0, 0, 0, 0, 7⟩

def eraseProof : curve.Point → Secp256k1PointMul.Affine
  | .zero => none
  | .some x y _ => some (x, y)

private theorem negY (x y : FieldElement) : curve.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, curve]

private theorem two_ne_zero : (2 : FieldElement) ≠ 0 := by decide +kernel

private theorem double_slope (x y : FieldElement) (hy : y ≠ -y) :
    curve.slope x x y y = (3 * x ^ 2) / (2 * y) := by
  rw [curve.slope_of_Y_ne rfl (by simpa only [negY] using hy)]
  simp [curve]
  ring_nf

private theorem secant_slope (x₁ x₂ y₁ y₂ : FieldElement) (hx : x₁ ≠ x₂) :
    curve.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
  rw [curve.slope_of_X_ne hx, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁, neg_div_neg_eq]

theorem eraseProof_add (P Q : curve.Point) :
    eraseProof (P + Q) = groupAdd (eraseProof P) (eraseProof Q) := by
  cases P with
  | zero => cases Q <;> rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hy : y₁ = -y₂
        · rw [Point.add_of_Y_eq rfl (by simpa only [negY] using hy)]
          change none = groupAdd (some (x₁, y₁)) (some (x₁, y₂))
          have hzero : ¬(y₁ = y₂ ∧ y₁ ≠ 0) := by
            rintro ⟨rfl, hn⟩
            apply hn
            have zero : 2 * y₁ = 0 := by linear_combination hy
            exact (mul_eq_zero.mp zero).resolve_left two_ne_zero
          simp [groupAdd, hzero]
        · have sameY : y₁ = y₂ := by
            rcases curve.Y_eq_of_X_eq h₁.1 h₂.1 rfl with eq | neg
            · exact eq
            · exact (hy (by simpa only [negY] using neg)).elim
          subst y₂
          have hn : y₁ ≠ 0 := by
            intro zero
            apply hy
            simp [zero]
          rw [Point.add_self_of_Y_ne (by simpa only [negY] using hy)]
          simp only [eraseProof, groupAdd, eq_self, true_and, if_true, if_pos hn,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, negY, double_slope x₁ y₁ hy,
            affineDouble, Option.some.injEq, Prod.mk.injEq]
          constructor <;> (simp [curve]; ring)
      · rw [Point.add_of_X_ne hx]
        simp only [eraseProof, groupAdd, if_neg hx, secant_slope _ _ _ _ hx,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, negY, secant, Option.some.injEq, Prod.mk.injEq]
        constructor
        · simp [curve]
        · simp [curve]
          ring

def standardGenerator : curve.Point := .some generatorX generatorY (by
  rw [curve.nonsingular_iff]
  constructor
  · rw [WeierstrassCurve.Affine.equation_iff]
    have h := generator_valid.1
    simpa [curve, generator, Secp256k1PointDouble.OnCurve] using h
  · right
    change (generatorY : FieldElement) ≠ -(generatorY : FieldElement) - 0 * generatorX - 0
    decide +kernel)

theorem eraseProof_generator : eraseProof standardGenerator = affine generator := by
  rw [generator_affine]
  rfl

private theorem groupAdd_none (p : Secp256k1PointMul.Affine) :
    groupAdd p none = p := by
  rcases p with _ | ⟨x, y⟩ <;> rfl

theorem eraseProof_nsmul (P : curve.Point) (n : Nat) :
    eraseProof (n • P) = scalarMul (eraseProof P) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp [scalarMul_zero, Point.zero_def, eraseProof]
    · have small : n / 2 < n := by omega
      let bit := decide (n % 2 = 1)
      have split : n = 2 * (n / 2) + bit.toNat := by
        unfold bit
        by_cases h : n % 2 = 1 <;> simp [h] <;> omega
      conv_lhs => rw [split]
      conv_rhs => rw [split, Secp256k1PointMul.scalarMul_bit]
      rw [add_nsmul, two_mul, add_nsmul, eraseProof_add, eraseProof_add, ih _ small]
      cases bit
      · simp only [Bool.toNat_false, zero_nsmul, Point.zero_def, eraseProof, Bool.false_eq_true, if_false]
        apply groupAdd_none
      · simp

theorem generator_has_order : addOrderOf standardGenerator = order := by
  haveI : Fact order.Prime := ⟨order_prime⟩
  apply addOrderOf_eq_prime
  · have h := (eraseProof_nsmul standardGenerator order).trans
        (eraseProof_generator ▸ generator_order_multiple)
    cases candidate : order • standardGenerator with
    | zero => exact Point.zero_def.symm
    | some x y q => simp [candidate, eraseProof] at h
  · intro h
    have impossible := congrArg eraseProof h
    change some ((generatorX : FieldElement), (generatorY : FieldElement)) = none at impossible
    cases impossible

theorem valid_generator_multiple {d : Nat} (valid : validScalar d) :
    ∃ x y : FieldElement, scalarMul (affine generator) d = some (x, y) := by
  have nonzero : d • standardGenerator ≠ 0 := by
    intro h
    have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rw [generator_has_order] at divides
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd valid.1 divides)) valid.2
  have h := eraseProof_nsmul standardGenerator d
  rw [eraseProof_generator] at h
  cases candidate : d • standardGenerator with
  | zero => exact (nonzero (candidate.trans Point.zero_def.symm)).elim
  | some x y curvePoint => exact ⟨x, y, by simpa only [candidate, eraseProof] using h.symm⟩

end Discv5.Imported.Secp256k1PublicKey
