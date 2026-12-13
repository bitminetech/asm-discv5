import Proofs.Discv5IDVerifyCurve

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1Verify (order halfOrder checkPoint verificationPoint inverse)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

attribute [local irreducible] Fn.inv inverse Point.mul Secp256k1Verify.signatureAllowed

local instance : NeZero order := ⟨Nat.ne_of_gt (by decide +kernel)⟩

private def pointResult (r : Nat) : Point → Bool
  | .infinity => false
  | .affine x _ => x.val % Fn.modulus == r

private theorem pointResult_eq (r : Nat) (point : Point) :
    pointResult r point = checkPoint r (affine point) := by
  cases point <;> rfl

theorem verify_signature (q : Point) (onCurve : q.isOnCurve = true)
    (nonzero : q ≠ .infinity) (hash : Vector UInt8 32) (r s : Nat) :
    (Ecdsa.isLowS s && Ecdsa.verify q hash r s) =
      (if Secp256k1Verify.signatureAllowed r s then
        checkPoint r (verificationPoint (affine q)
          (((Ecdsa.hashToInt hash : Nat) : ZMod order) * inverse s).val
          ((r : ZMod order) * inverse s).val)
      else false) := by
  have hOrder : order = Fn.modulus := rfl
  have hHalf : halfOrder = Fn.modulus / 2 := by decide +kernel
  unfold Ecdsa.verify Ecdsa.isLowS
  by_cases hr : 0 < r ∧ r < Fn.modulus
  · rw [dif_pos hr]
    by_cases hs : 0 < s ∧ s < Fn.modulus
    · rw [dif_pos hs, if_pos ⟨nonzero, onCurve⟩]
      by_cases low : s ≤ Fn.modulus / 2
      · have allowed : Secp256k1Verify.signatureAllowed r s = true :=
          (Secp256k1Verify.signatureAllowed_iff r s).mpr
            ⟨hr.1, hOrder ▸ hr.2, hs.1, hOrder ▸ hs.2, hHalf ▸ low⟩
        simp only [decide_eq_true low, Bool.true_and, allowed, if_true]
        let scalar : Fn := ⟨s, hs.2⟩
        let coeff : Fn := ⟨r, hr.2⟩
        let message : Fn := Fin.ofNat _ (Ecdsa.hashToInt hash)
        let w : Fn := Fn.inv scalar
        let u₁ : Fn := message * w
        let u₂ : Fn := coeff * w
        let point := Point.mul u₁ Point.generator + Point.mul u₂ q
        have gValid : Point.generator.isOnCurve = true := by decide +kernel
        have scalarEq : (scalar : ZMod order) = (s : ZMod order) := by
          apply ZMod.val_injective order
          change s = (s : ZMod order).val
          rw [ZMod.val_natCast]
          exact (Nat.mod_eq_of_lt (hOrder ▸ hs.2)).symm
        have coeffEq : (coeff : ZMod order) = (r : ZMod order) := by
          apply ZMod.val_injective order
          change r = (r : ZMod order).val
          rw [ZMod.val_natCast]
          exact (Nat.mod_eq_of_lt (hOrder ▸ hr.2)).symm
        have inv : (w : ZMod order) = inverse s := by
          have asInverse : inverse s = (s : ZMod order)⁻¹ := by unfold inverse; rfl
          exact (fn_inverse scalar).trans
            ((congrArg (fun value : ZMod order => value⁻¹) scalarEq).trans asInverse.symm)
        have messageEq : (message : ZMod order) = (Ecdsa.hashToInt hash : ZMod order) := rfl
        have u1 : u₁.val = ((Ecdsa.hashToInt hash : ZMod order) * inverse s).val := by
          have mapped : (u₁ : ZMod order) = (Ecdsa.hashToInt hash : ZMod order) * inverse s := by
            change (message : ZMod order) * (w : ZMod order) = _
            rw [messageEq, inv]
            rfl
          exact congrArg (ZMod.val (n := order)) mapped
        have u2 : u₂.val = ((r : ZMod order) * inverse s).val := by
          have mapped : (u₂ : ZMod order) = (r : ZMod order) * inverse s := by
            change (coeff : ZMod order) * (w : ZMod order) = _
            rw [coeffEq, inv]
            rfl
          exact congrArg (ZMod.val (n := order)) mapped
        have gAffine : affine Point.generator = Secp256k1Verify.generator := rfl
        have rebuilt : affine point = verificationPoint (affine q) u₁.val u₂.val := by
          simp only [point, affine_add (mul_valid u₁ gValid) (mul_valid u₂ onCurve),
            affine_mul u₁ gValid, affine_mul u₂ onCurve, gAffine]
          rfl
        rw [← u1, ← u2]
        change pointResult r point = checkPoint r (verificationPoint (affine q) u₁.val u₂.val)
        rw [← rebuilt, pointResult_eq]
      · have rejected : Secp256k1Verify.signatureAllowed r s = false := by
          apply Bool.eq_false_iff.mpr
          intro allowed
          apply low
          exact hHalf ▸ ((Secp256k1Verify.signatureAllowed_iff r s).mp allowed).2.2.2.2
        simp [low, rejected]
    · have rejected : Secp256k1Verify.signatureAllowed r s = false := by
        apply Bool.eq_false_iff.mpr
        intro allowed
        obtain ⟨_, _, positive, below, _⟩ := (Secp256k1Verify.signatureAllowed_iff r s).mp allowed
        exact hs ⟨positive, hOrder ▸ below⟩
      simp [dif_neg hs, rejected]
  · have rejected : Secp256k1Verify.signatureAllowed r s = false := by
      apply Bool.eq_false_iff.mpr
      intro allowed
      obtain ⟨positive, below, _⟩ := (Secp256k1Verify.signatureAllowed_iff r s).mp allowed
      exact hr ⟨positive, hOrder ▸ below⟩
    simp [dif_neg hr, rejected]

end Discv5.IDVerify
