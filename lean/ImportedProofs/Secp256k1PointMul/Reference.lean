import ImportedProofs.Secp256k1PointAdd.Projective
import Std.Tactic.BVDecide

namespace Discv5.Imported.Secp256k1PointMul

open Secp256k1PointDouble (Point FieldElement Valid Doubles affineDouble)
open Secp256k1PointAdd (Adds affine groupAdd)

abbrev Affine := Option (FieldElement × FieldElement)

/-- Natural-number multiplication via the secant-and-tangent group law.
The recursion removes the lowest bit, then evaluates that prefix before
doubling it and adding the base when the removed bit is set. -/
def scalarMul (base : Affine) (scalar : Nat) : Affine :=
  if scalar = 0 then none
  else
    let processed := scalarMul base (scalar / 2)
    let twice := groupAdd processed processed
    if scalar % 2 = 0 then twice else groupAdd twice base
termination_by scalar
decreasing_by omega

theorem scalarMul_zero (base : Affine) : scalarMul base 0 = none := by
  rw [scalarMul]
  rfl

theorem scalarMul_bit (base : Affine) (processed : Nat) (bit : Bool) :
    scalarMul base (2 * processed + bit.toNat) =
      let current := scalarMul base processed
      let twice := groupAdd current current
      if bit then groupAdd twice base else twice := by
  cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, if_false, if_true]
  · cases processed with
    | zero => simp [scalarMul_zero, groupAdd]
    | succ processed =>
      rw [scalarMul]
      have hn : 2 * (processed + 1) ≠ 0 := by omega
      have hd : (2 * (processed + 1)) / 2 = processed + 1 := by omega
      have hb : (2 * (processed + 1)) % 2 = 0 := by omega
      simp [hn, hd, hb]
  · rw [scalarMul]
    have hd : (2 * processed + 1) / 2 = processed := by omega
    simp [hd]

/-- The buffer initialiser starts the scalar multiplication at infinity. -/
def infinity : Point FieldElement := ⟨0, 1, 0⟩

theorem infinity_valid : Valid infinity := by
  simp [Valid, Secp256k1PointDouble.OnCurve, infinity]

theorem affine_infinity : affine infinity = none := by rfl

/-- The projective doubling contract implements addition of a point to itself
in the affine group law, including infinity. -/
theorem Doubles.affine_eq {p q : Point FieldElement} (h : Doubles p q) :
    affine q = groupAdd (affine p) (affine p) := by
  by_cases hz : p.z = 0
  · simp [affine, groupAdd, hz, h.2.1 (Or.inl hz)]
  by_cases hy : p.y = 0
  · simp [affine, groupAdd, hz, hy, h.2.1 (Or.inr hy)]
  obtain ⟨hqz, hxy⟩ := h.2.2 hz hy
  simp [affine, groupAdd, hz, hqz, div_ne_zero hy hz, hxy]

/-- The invariant connects an accumulator after a public number of iterations
to the integer prefix of the input already consumed. -/
def Accumulates (base : Point FieldElement) (processed : Nat) (current : Point FieldElement) : Prop :=
  Valid current ∧ affine current = scalarMul (affine base) processed

theorem Accumulates.initial (base : Point FieldElement) : Accumulates base 0 infinity :=
  ⟨infinity_valid, affine_infinity.trans (scalarMul_zero _).symm⟩

theorem Accumulates.step {base current twice candidate : Point FieldElement} {processed : Nat}
    (h : Accumulates base processed current) (hd : Doubles current twice)
    (ha : Adds twice base candidate) (bit : Bool) :
    Accumulates base (2 * processed + bit.toNat) (if bit then candidate else twice) := by
  have twiceAffine := (Doubles.affine_eq hd).trans (congrArg₂ groupAdd h.2 h.2)
  rw [Accumulates, scalarMul_bit]
  cases bit
  · exact ⟨hd.1, twiceAffine⟩
  · exact ⟨ha.1, ha.2.trans (congrArg (fun p => groupAdd p (affine base)) twiceAffine)⟩

/-- A secret bit selects one limb using the xor-and-xor sequence in the
wrapper, with zero or all ones as mask. -/
def selectLimb (bit : Bool) (original candidate : BitVec 64) : BitVec 64 :=
  original ^^^ ((candidate ^^^ original) &&& -(if bit then 1 else 0))

theorem selectLimb_eq (bit : Bool) (original candidate : BitVec 64) :
    selectLimb bit original candidate = if bit then candidate else original := by
  cases bit
  · simp [selectLimb]
  · change original ^^^ ((candidate ^^^ original) &&& BitVec.allOnes 64) = candidate
    rw [BitVec.and_allOnes, BitVec.xor_comm candidate original, ← BitVec.xor_assoc]
    simp

end Discv5.Imported.Secp256k1PointMul
