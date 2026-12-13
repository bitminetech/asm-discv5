import ImportedProofs.Secp256k1Verify.OrderPrime

namespace Discv5.Imported.Secp256k1Verify

open Secp256k1PointDouble (FieldElement)
open Secp256k1LiftX (liftX)

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

def inverse (s : Nat) : ZMod order := (s : ZMod order)⁻¹

def reference (input : Input) : Result :=
  match liftX input.tag input.x with
  | none => .invalidKey
  | some key =>
    .checked (if signatureAllowed input.r input.s then
      let w := inverse input.s
      let u₁ := ((input.hash : ZMod order) * w).val
      let u₂ := ((input.r : ZMod order) * w).val
      checkPoint input.r (verificationPoint (some ((key.x : FieldElement), (key.y : FieldElement))) u₁ u₂)
    else false)

theorem signatureAllowed_iff (r s : Nat) :
    signatureAllowed r s = true ↔ 0 < r ∧ r < order ∧ 0 < s ∧ s < order ∧ s ≤ halfOrder := by
  have half_lt_order : halfOrder < order := by decide +kernel
  simp only [signatureAllowed, decide_eq_true_eq]
  exact ⟨fun ⟨hr, hrn, hs, hsh⟩ => ⟨hr, hrn, hs, hsh.trans_lt half_lt_order, hsh⟩,
    fun ⟨hr, hrn, hs, _, hsh⟩ => ⟨hr, hrn, hs, hsh⟩⟩

theorem invalid_key_priority (input : Input) (key : liftX input.tag input.x = none) :
    reference input = .invalidKey := by
  simp [reference, key]

theorem invalid_signature (input : Input) {key : Secp256k1LiftX.ProjectivePoint}
    (admitted : liftX input.tag input.x = some key)
    (invalid : signatureAllowed input.r input.s = false) :
    reference input = .checked false := by
  simp [reference, admitted, invalid]

theorem valid_iff (input : Input) :
    reference input = .checked true ↔
      ∃ key, liftX input.tag input.x = some key ∧
        signatureAllowed input.r input.s = true ∧
        ∃ x y : FieldElement,
          verificationPoint (some ((key.x : FieldElement), (key.y : FieldElement)))
            ((input.hash : ZMod order) / (input.s : ZMod order)).val
            ((input.r : ZMod order) / (input.s : ZMod order)).val = some (x, y) ∧
          x.val % order = input.r := by
  cases keyResult : liftX input.tag input.x with
  | none => simp [reference, keyResult]
  | some key =>
    cases allowed : signatureAllowed input.r input.s with
    | false => simp [reference, keyResult, allowed]
    | true =>
      simp only [reference, keyResult, allowed, if_true, Result.checked.injEq,
        Option.some.injEq, exists_eq_left', true_and]
      simp only [div_eq_mul_inv, inverse]
      generalize verificationPoint _ _ _ = point
      cases point with
      | none => simp [checkPoint]
      | some xy =>
        obtain ⟨x, y⟩ := xy
        simp [checkPoint]

end Discv5.Imported.Secp256k1Verify
