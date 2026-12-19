import ImportedProofs.Secp256k1Sign.Bridge
import ImportedProofs.Secp256k1Verify.Spec

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Secp256k1Verify (signatureAllowed signatureAllowed_iff halfOrder order)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] Fn.inv Point.mul

def acceptable : Raw → Prop
  | .error reason => reason = .unrecoverableNonce
  | .ok (r,s,_) => r ≠ 0 ∧ s ≠ 0

theorem candidate_acceptable (d e : Fn) (t : Nat) (out : Raw)
    (eq : candidate d e t = some out) : acceptable out := by
  unfold candidate at eq
  split at eq
  · dsimp only at eq
    unfold classify at eq
    split at eq
    · contradiction
    · dsimp only at eq
      split at eq
      · contradiction
      · rename_i good
        split at eq
        · cases eq; rfl
        · cases eq
          exact ⟨fun h => good (.inl h),fun h => good (.inr h)⟩
  · contradiction

theorem scan_acceptable (d e : Fn) (n : Nat) (s : NonceState) (result : Raw)
    (done : scan d e n s none = some result) : acceptable result := by
  induction n generalizing s with
  | zero => cases done
  | succ n ih =>
    rw [scan] at done
    dsimp only [Option.or] at done
    cases eq : candidate d e (nonceNext s).1 with
    | none => rw [eq] at done; exact ih _ done
    | some out =>
      rw [eq,preserve] at done
      cases done
      exact candidate_acceptable _ _ _ _ eq

private theorem positive (x : Fn) (nz : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun h => nz (Fin.ext h)

theorem neg_value (x : Fn) (nz : x ≠ 0) : (-x).val = Fn.modulus - x.val := by
  have h := positive x nz
  change (Fn.modulus - x.val) % Fn.modulus = _
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

def resultAllowed : Raw → Prop
  | .error reason => reason = .noNonce ∨ reason = .unrecoverableNonce
  | .ok (r,s,_) => signatureAllowed r.val s.val = true

theorem normalized (result : Raw) (ok : acceptable result) : resultAllowed (normalize result) := by
  cases result with
  | error reason => exact Or.inr ok
  | ok triple =>
    obtain ⟨r,s,odd⟩ := triple
    have hr := positive r ok.1
    have hs := positive s ok.2
    have half : halfOrder = Fn.modulus / 2 := by decide +kernel
    have oddOrder : Fn.modulus = 2 * halfOrder + 1 := by decide +kernel
    rw [normalize,isLowS]
    split
    · rename_i low
      exact (signatureAllowed_iff _ _).mpr ⟨hr,r.isLt,hs,s.isLt,by
        rw [half]; exact of_decide_eq_true low⟩
    · rename_i high
      have h : ¬ s.val ≤ Fn.modulus / 2 := fun h => high (decide_eq_true h)
      have lt := s.isLt
      apply (signatureAllowed_iff _ _).mpr
      rw [neg_value _ ok.2]
      exact ⟨hr,r.isLt,by omega,show Fn.modulus - s.val < Fn.modulus by omega,by omega⟩

theorem signing_outcomes (d : Fn) (hash : Vector UInt8 32) (valid : d ≠ 0) :
    resultAllowed (Ecdsa.sign d hash) := by
  rw [← run_exact,run,if_neg valid]
  cases eq : scan d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash) none with
  | none => exact Or.inl rfl
  | some out => exact normalized out (scan_acceptable _ _ _ _ _ eq)

end Discv5.Imported.Secp256k1Sign
