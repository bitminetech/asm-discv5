import ImportedProofs.Secp256k1Sign.SupplierNonce
import ImportedProofs.Secp256k1Sign.SupplierCurve

namespace Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Crypto.Secp256k1.Sign (Result Pick)
open Crypto.Secp256k1

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
attribute [local irreducible] Point.mul Fn.inv Sign.generatorX Sign.scalarCalls

def translate : Raw → Result
  | .error .unrecoverableNonce => .unrecoverable
  | .error .noNonce => .noNonce
  | .error _ => .invalidKey
  | .ok (r,s,_) => .signature r s

def finishRaw (entry : Option Raw) := translate (normalize (finish entry))

private theorem candidate_eq (d e : Fn) (t : Nat) :
    Sign.finish (Sign.candidate d e t) = finishRaw (candidate d e t) ∧
    (Sign.candidate d e t = none ↔ candidate d e t = none) := by
  rw [← Sign.computed_eq,Sign.computed,candidate]
  dsimp only
  by_cases h : 0 < t ∧ t < Fn.modulus
  · let k : Fn := ⟨t,h.2⟩
    have arg : Sign.operand t = k := by
      unfold Sign.operand
      rw [dif_pos (show 0 < t ∧ t < Sign.order from h)]
      rfl
    rw [if_pos (show 0 < t ∧ t < Sign.order from h),dif_pos h,arg,generator_value k h.1]
    change _ = finishRaw (classify d e k (Point.mul k Point.generator)) ∧
      (_ ↔ classify d e k (Point.mul k Point.generator) = none)
    cases Point.mul k Point.generator with
    | infinity =>
      simp only [xValue, Nat.zero_mod, true_or, if_true, classify]
      exact ⟨rfl,by simp⟩
    | affine x y =>
      have modval : x.val % Sign.order = (Fin.ofNat Fn.modulus x.val).val := rfl
      have z (a : Fn) : a.val = 0 ↔ a = 0 :=
        ⟨fun h => Fin.ext h, fun h => by rw [h];rfl⟩
      have canon (a : Fn) : (Fin.ofNat Sign.order a.val : Fn) = a :=
        Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have xEq : Fin.ofNat EthLib.Cryptography.Secp256k1.Fp.modulus x.val = x :=
        Fin.ext (Nat.mod_eq_of_lt x.isLt)
      simp only [xEq,xValue,modval,scalar_value _ d e k h.1,z,canon,classify]
      split
      · exact ⟨rfl,by simp⟩
      · split
        · rename_i high
          rw [Sign.finish,if_pos (show EthLib.Cryptography.Secp256k1.Fn.modulus ≤ x.val from high)]
          exact ⟨rfl,by simp⟩
        · rename_i low
          rw [Sign.finish,if_neg (show ¬EthLib.Cryptography.Secp256k1.Fn.modulus ≤ x.val from low)]
          simp only [finishRaw,finish,Option.getD,normalize,show EthLib.Cryptography.Secp256k1.Ecdsa.isLowS = isLowS from rfl]
          split <;> exact ⟨rfl,by simp⟩
  · rw [if_neg (show ¬(0 < t ∧ t < Sign.order) from h),dif_neg h]
    exact ⟨rfl,by simp⟩

theorem scan_eq (d e : Fn) (n : Nat) (s : NonceState) (ok : Initialized s) :
    Sign.finish (Sign.scan d e n (state s) none) = finishRaw (scan d e n s none) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨first,_,_,ready⟩ := next_calls ok
    have init : Initialized (nonceNext s).2 := ⟨ok.1,first.resultSize⟩
    rw [Sign.scan,scan,next s ok]
    dsimp only [Option.or]
    rw [reject _ init]
    obtain ⟨eq,same⟩ := candidate_eq d e (nonceNext s).1
    cases cand : candidate d e (nonceNext s).1 with
    | none =>
      rw [same.mpr cand]
      exact ih _ ready
    | some out =>
      rw [cand] at eq same
      cases supplier : Sign.candidate d e (nonceNext s).1 with
      | none => have bad := same.mp supplier; cases bad
      | some pick =>
        rw [supplier] at eq
        rw [preserve,Sign.scan_exact]
        exact eq

end Discv5.Imported.Secp256k1Sign.Supplier
