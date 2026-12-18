import ImportedProofs.Discv5OnHandshake.Lookup
import ImportedProofs.Discv5OnHandshake.Keys
import ImportedProofs.Discv5OnHandshake.Wire

namespace Discv5.OnHandshake
open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {i : Input} {j : Nat} {source : Source} {keys : SessionKeys} {clear : ByteArray}

/-- All guards preceding the first session write. -/
structure Accepted (i : Input) (j : Nat) (source : Source) (keys : SessionKeys)
    (clear : ByteArray) : Prop where
  challenge : (probe i).selected = some j
  peer : resolve i = some source
  signature : IDVerify.reference (identity i j source) = .checked true
  key : DeriveKeys.reference (derivation i j) = some keys
  tag : authenticated i keys
  message : clear = plaintext i keys

private theorem after_signature (d : Decoded i) (index : Nat) (src : Source)
    (found : (probe i).selected = some index) (resolved : resolve i = some src)
    (signature : IDVerify.reference (identity i index src) = .checked true)
    (result : Option SessionKeys) (key : DeriveKeys.reference (derivation i index) = result)
    (h : afterKdf i index src result = .accepted j source keys clear) :
    Accepted i j source keys clear := by
  cases result with
  | none => cases h
  | some k =>
    by_cases valid : authenticated i k
    · simp only [afterKdf,opened d valid, Decision.accepted.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨found,resolved,signature,key,valid,rfl⟩
    · simp only [afterKdf,rejected d valid, reduceCtorEq] at h

theorem accepted_iff (d : Decoded i) :
    reference i = .accepted j source keys clear ↔ Accepted i j source keys clear := by
  constructor
  · intro h
    unfold reference at h
    split at h
    · cases h
    · rename_i index found
      split at h
      · cases h
      · rename_i src resolved
        unfold verify at h
        split at h
        · rename_i signature
          exact after_signature d index src found resolved signature _ rfl h
        · cases h
  · rintro ⟨challenge,peer,signature,key,tag,rfl⟩
    simp only [reference,challenge,peer,verify,signature,key,afterKdf,opened d tag]

theorem committed (d : Decoded i) (ok : reference i = .accepted j source keys clear) :
    j < 32 ∧ j ∉ (probe i).cleared ∧
    1 ≤ clear.size ∧ clear.size ≤ 1094 ∧
    effects i = (probe i).cleared.map Effect.expire ++
      ([.install (selected i) (payload i keys), .consume j] ++ routing i source ++
        [.dispatch (HandleMessage.reference clear.data.toList)]) := by
  have accept := (accepted_iff d).mp ok
  obtain ⟨bound,_,untouched⟩ := matching accept.challenge
  have len := accept.tag.1
  have plain := plaintext_size d keys
  have := d.suffix
  have := congrArg ByteArray.size accept.message
  refine ⟨bound,untouched,by omega,by omega,?_⟩
  rw [effects,ok,commit]

theorem unchanged (d : Decoded i)
    (bad : ∀ j source keys clear, ¬ Accepted i j source keys clear) :
    effects i = (probe i).cleared.map Effect.expire := by
  unfold effects
  cases h : reference i with
  | accepted j source keys clear => exact (bad j source keys clear ((accepted_iff d).mp h)).elim
  | _ => simp [commit]

end Discv5.OnHandshake
