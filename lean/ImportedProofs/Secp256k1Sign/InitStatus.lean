import ImportedProofs.Secp256k1Sign.InitCapacity

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Discv5.Imported.Secp256k1Sign.Supplier (result translate report localStatus)
open Crypto.Secp256k1 (Sign.Result)
open RecordBuild (payload digest)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul Fn.inv nonceNext nonceReject nonceSeed digest

private theorem candidate (d e : Fn) (n : Nat) (s : NonceState) :
    translate (signWith d e n s) ≠ .invalidKey := by
  induction n generalizing s with
  | zero => rw [signWith]; simp [translate]
  | succ n ih =>
    rw [signWith]
    dsimp only
    split
    · split
      · exact ih _
      · split
        · exact ih _
        · split <;> simp [translate]
    · exact ih _

private theorem allowed (d : Fn) (valid : d ≠ 0) (hash : Vector UInt8 32) :
    translate (Ecdsa.sign d hash) ≠ .invalidKey := by
  rw [Ecdsa.sign,if_neg valid]
  have ok := candidate d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash)
  cases h : signWith d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash) with
  | error err => rw [h] at ok; exact ok
  | ok out =>
    obtain ⟨r,s,odd⟩ := out
    simp only [bind,Except.bind]
    split <;> simp [translate]

variable {c : Config} {d : Fn}

theorem signing_valid (ok : c.scalar = some d) (hash : Vector UInt8 32) :
    Crypto.Secp256k1.Sign.reference c.key hash ≠ .invalidKey := by
  obtain ⟨val,positive,lt⟩ := scalar_some ok
  have h : ofBytesBE c.key.toList < Fn.modulus := val.symm ▸ lt
  rw [result _ _ h,show (⟨ofBytesBE c.key.toList,h⟩ : Fn) = d from Fin.ext val]
  exact allowed _ (fun z => (Nat.ne_of_gt positive) (congrArg Fin.val z)) _

theorem sign_outcomes (ok : c.scalar = some d) :
    let built := RecordBuild.reference (c.record d) c.key
    (built.1 ∈ [22,23] ∧ built.2 = none) ∨ ∃ wire, built = (0,some wire) := by
  obtain ⟨_,_,bound⟩ := room ok
  let r := Crypto.Secp256k1.Sign.reference c.key (digest (c.record d))
  have valid : r ≠ .invalidKey := signing_valid ok _
  rw [← RecordBuild.reference_eq]
  cases h : r.output with
  | none =>
    rw [(RecordBuild.no_signature _ r h).1,if_neg (by omega)]
    cases hr : r with
    | invalidKey => exact (valid hr).elim
    | noNonce | unrecoverable => left; decide
    | signature => rw [hr] at h; cases h
  | some sig =>
    rw [RecordBuild.size_precedence _ (ordered ok).1 r sig h,if_pos (by omega)]
    exact .inr ⟨_,rfl⟩

theorem link (ok : c.scalar = some d) :
    reference c = let built := RecordBuild.reference (c.record d) c.key
                  (built.1,built.2.map (start c d)) := by
  obtain ⟨val,_,lt⟩ := scalar_some ok
  have h : ofBytesBE c.key.toList < Fn.modulus := val.symm ▸ lt
  have size := (room ok).2.2
  rw [reference,ok,RecordBuild.reference,if_neg (by omega),dif_pos h,
      show (⟨ofBytesBE c.key.toList,h⟩ : Fn) = d from Fin.ext val]

theorem outcomes (c : Config) :
    (reference c = (2,none) ∧ c.scalar = none) ∨
    ∃ d, c.scalar = some d ∧ (reference c = (22,none) ∨ reference c = (23,none) ∨
      ∃ wire, reference c = (0,some (start c d wire)) ∧ wire.size ≤ 300) := by
  cases h : c.scalar with
  | none => exact .inl ⟨by rw [reference,h],rfl⟩
  | some d =>
    refine .inr ⟨d,rfl,?_⟩
    rw [link h]
    dsimp only
    rcases sign_outcomes h with ⟨codes,empty⟩ | ⟨wire,success⟩
    · rw [empty]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at codes
      rcases codes with code | code
      · rw [code]; exact .inl rfl
      · rw [code]; exact .inr (.inl rfl)
    · rw [success]
      refine .inr (.inr ⟨wire,rfl,?_⟩)
      exact (RecordBuild.success _ (ordered h).1 _ _ (congrArg Prod.snd success)).2.1

end Discv5.Init
