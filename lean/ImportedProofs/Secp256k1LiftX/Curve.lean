import ImportedProofs.Secp256k1LiftX.Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

namespace Discv5.Imported.Secp256k1LiftX

open EthLib.Cryptography

local instance : Fact (Nat.Prime prime) := ⟨prime_is_prime⟩

private theorem rhs_cast (x : Nat) : (rhs x : ZMod prime) = (x : ZMod prime) ^ 3 + 7 := by
  simp [rhs, ZMod.natCast_mod]

private theorem rhs_field_nonzero (x : Nat) : (rhs x : ZMod prime) ≠ 0 := by
  intro vanishes
  rw [rhs_cast] at vanishes
  have negative : (x : ZMod prime) ^ 3 = -(7 : ZMod prime) := eq_neg_iff_add_eq_zero.mpr vanishes
  have sevenNonzero : (7 : ZMod prime) ≠ 0 := by
    intro zero
    have impossible : ¬ prime ∣ 7 := by decide +kernel
    exact impossible ((ZMod.natCast_eq_zero_iff 7 prime).mp zero)
  have xNonzero : (x : ZMod prime) ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide), zero_eq_neg] at negative
    exact sevenNonzero negative
  have power := ZMod.pow_card_sub_one_eq_one xNonzero
  have asNat : -(7 : ZMod prime) = ((prime - 7 : Nat) : ZMod prime) := by
    rw [Nat.cast_sub (by decide : 7 ≤ prime), ZMod.natCast_self, zero_sub]
    rfl
  rw [asNat] at negative
  have computed := congrArg (fun a : ZMod prime => a ^ ((prime - 1) / 3)) negative
  change ((x : ZMod prime) ^ 3) ^ ((prime - 1) / 3) =
    ((prime - 7 : Nat) : ZMod prime) ^ ((prime - 1) / 3) at computed
  rw [← pow_mul, show 3 * ((prime - 1) / 3) = prime - 1 by decide +kernel, power] at computed
  exact PowMod.natCast_pow_div_ne_one prime (prime - 7) 3 (by decide +kernel) computed.symm

private theorem candidate_cast (x : Nat) :
    (rootCandidate x : ZMod prime) = (rhs x : ZMod prime) ^ sqrtExponent := by
  simp [rootCandidate, ZMod.natCast_mod]

theorem square_test_iff_curve (x : Nat) :
    rootCandidate x ^ 2 % prime = rhs x ↔ ∃ y : ZMod prime, y ^ 2 = (x : ZMod prime) ^ 3 + 7 := by
  rw [← rhs_cast]
  have rhsBound : rhs x < prime := Nat.mod_lt _ prime_pos
  have castEquivalence : rootCandidate x ^ 2 % prime = rhs x ↔
      (rootCandidate x : ZMod prime) ^ 2 = (rhs x : ZMod prime) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt rhsBound]
  rw [castEquivalence]
  constructor
  · exact fun square => ⟨(rootCandidate x : ZMod prime), square⟩
  · rintro ⟨y, square⟩
    have yNonzero : y ≠ 0 := by
      intro zero
      rw [zero, zero_pow (by decide)] at square
      exact rhs_field_nonzero x square.symm
    calc
      (rootCandidate x : ZMod prime) ^ 2 = ((y ^ 2) ^ sqrtExponent) ^ 2 := by
        rw [candidate_cast, square]
      _ = y ^ (prime - 1 + 2) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
      _ = (rhs x : ZMod prime) := by rw [pow_add, ZMod.pow_card_sub_one_eq_one yNonzero, one_mul, square]

theorem successful_point (tag x : Nat) (point : ProjectivePoint) (valid : liftX tag x = some point) :
    (tag = 2 ∨ tag = 3) ∧ x < prime ∧ point.x = x ∧ point.y < prime ∧
    point.z = 1 ∧ point.y % 2 = tag % 2 ∧ point.y ^ 2 % prime = rhs x := by
  unfold liftX at valid
  split at valid
  next encoding =>
    dsimp only at valid
    split at valid
    next square =>
      injection valid with pointEq
      subst point
      have bound : rootCandidate x < prime := Nat.mod_lt _ prime_pos
      have candidateNonzero : rootCandidate x ≠ 0 := by
        intro zero
        rw [zero] at square
        have rhsZero : rhs x = 0 := by simpa using square.symm
        exact rhs_field_nonzero x (by rw [rhsZero]; simp)
      refine ⟨encoding.1, encoding.2, rfl, ?_, rfl, ?_, ?_⟩
      all_goals by_cases parity : rootCandidate x % 2 = tag % 2
      · simpa only [if_pos parity] using bound
      · simp only [if_neg parity]
        exact Nat.mod_lt _ prime_pos
      · simpa only [if_pos parity] using parity
      · simp only [if_neg parity]
        have odd : prime % 2 = 1 := by decide +kernel
        have below : prime - rootCandidate x < prime := by omega
        rw [Nat.mod_eq_of_lt below]
        omega
      · simpa only [if_pos parity] using square
      · simp only [if_neg parity]
        have below : prime - rootCandidate x < prime := by omega
        rw [Nat.mod_eq_of_lt below]
        have casted : ((prime - rootCandidate x : Nat) : ZMod prime) =
            -(rootCandidate x : ZMod prime) := by
          rw [Nat.cast_sub bound.le, ZMod.natCast_self, zero_sub]
        have equalSquare :
            (((prime - rootCandidate x : Nat) : ZMod prime) ^ 2) = (rootCandidate x : ZMod prime) ^ 2 := by
          rw [casted, neg_sq]
        rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at equalSquare
        exact equalSquare.trans square
    next => contradiction
  next => contradiction

theorem liftable_iff (tag x : Nat) :
    (∃ point, liftX tag x = some point) ↔
      (tag = 2 ∨ tag = 3) ∧ x < prime ∧ ∃ y : ZMod prime, y ^ 2 = (x : ZMod prime) ^ 3 + 7 := by
  constructor
  · rintro ⟨point, found⟩
    obtain ⟨tagValid, xValid, _, _, _, _, _⟩ := successful_point tag x point found
    refine ⟨tagValid, xValid, (square_test_iff_curve x).mp ?_⟩
    by_contra! wrong
    rw [rejected_candidate tag x ⟨tagValid, xValid⟩ wrong] at found
    contradiction
  · rintro ⟨tagValid, xValid, root⟩
    have square := (square_test_iff_curve x).mpr root
    rw [liftX, if_pos ⟨tagValid, xValid⟩, if_pos square]
    exact ⟨_, rfl⟩

end Discv5.Imported.Secp256k1LiftX
