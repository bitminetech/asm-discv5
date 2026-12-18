import ImportedProofs.Secp256k1PublicKey.Generator
import ImportedProofs.Secp256k1PointAdd.Projective
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Discv5.Imported.Secp256k1ECDH

open Secp256k1PublicKey (curve order standardGenerator generator_has_order order_prime)
open Secp256k1PointDouble (prime FieldElement)
open WeierstrassCurve.Affine

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- The parity count follows the secp256k1 order argument in asm-crypto
cfb4c8606595428acb1c2ce186e5e92b5838d382. Here the group is the one
already used to check the linked point multiplier and generator. -/
private def compressed : curve.Point → Option (FieldElement × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val % 2 = 1))

private theorem square {x y : FieldElement} (h : curve.Nonsingular x y) :
    y ^ 2 = x ^ 3 + 7 := by
  have he := (equation_iff _ _).mp h.1
  simpa only [curve, zero_mul, add_zero] using he

private theorem injective : Function.Injective compressed := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) same
  · rfl
  · cases same
  · cases same
  simp only [compressed, Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, parity⟩ := same
  have eq : y = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((square h).trans (square k).symm) with e | e
    · exact e
    by_cases zero : v = 0
    · simpa [zero] using e
    have bit := decide_eq_decide.mp parity
    rw [e, ZMod.neg_val, if_neg zero] at bit
    have odd : prime % 2 = 1 := by decide +kernel
    have lt := ZMod.val_lt v
    omega
  subst v
  rfl

local instance : Finite curve.Point := Finite.of_injective _ injective

private theorem card_bound : Nat.card curve.Point ≤ 2 * prime + 1 := by
  have bound := Nat.card_le_card_of_injective _ injective
  rwa [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm] at bound

private theorem no_two (p : curve.Point) : addOrderOf p ≠ 2 := by
  intro two
  have twice : (2 : Nat) • p = 0 := two ▸ addOrderOf_nsmul_eq_zero p
  cases p with
  | zero => rw [← Point.zero_def, addOrderOf_zero] at two; contradiction
  | some x y h =>
    rw [two_nsmul] at twice
    have neg := eq_neg_of_add_eq_zero_left twice
    rw [Point.neg_some, Point.some.injEq] at neg
    have eq : y = -y := by simpa [WeierstrassCurve.Affine.negY, curve] using neg.2
    have zero : y = 0 := by
      have yz : 2 * y = 0 := by linear_combination eq
      exact (mul_eq_zero.mp yz).resolve_left (by decide +kernel)
    have he := square h
    rw [zero] at he
    apply Secp256k1PointAdd.cube_ne_neg_seven x
    linear_combination -he

theorem prime_order : Nat.card curve.Point = order := by
  obtain ⟨k, hk⟩ : order ∣ Nat.card curve.Point :=
    generator_has_order ▸ addOrderOf_dvd_natCard standardGenerator
  have bound := card_bound
  have pos : 0 < Nat.card curve.Point := Nat.card_pos
  have gap : 2 * prime + 1 < 3 * order := by decide +kernel
  have small : k < 3 := by
    by_contra! big
    have large := Nat.mul_le_mul_right order big
    rw [Nat.mul_comm k order] at large
    omega
  have nonzero : k ≠ 0 := by intro zero; simp [zero] at hk; omega
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · simpa using hk
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨p, two⟩ := exists_prime_addOrderOf_dvd_card' 2 (hk ▸ dvd_mul_left 2 _)
    exact (no_two p two).elim

theorem shared_nonzero (p : curve.Point) (peer : p ≠ 0) (d : Nat)
    (valid : 0 < d ∧ d < order) : d • p ≠ 0 := by
  haveI : Fact order.Prime := ⟨order_prime⟩
  have div := addOrderOf_dvd_natCard p
  rw [prime_order] at div
  have exactOrder := addOrderOf_eq_prime (addOrderOf_dvd_iff_nsmul_eq_zero.mp div) peer
  intro zero
  have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rw [exactOrder] at divides
  exact Nat.not_dvd_of_pos_of_lt valid.1 valid.2 divides

end Discv5.Imported.Secp256k1ECDH
