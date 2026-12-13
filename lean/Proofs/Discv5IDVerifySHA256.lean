import EthLibIdentity.Cryptography.Proofs.Hash.Sha256
import Reference.SHA256
import Reference.Discv5IDVerify

namespace Discv5.IDVerify

private def convert (s : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) : EthLib.Cryptography.Hash.Sha256.Spec.State :=
  ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

private theorem schedule (input : Vector (BitVec 32) 16) (t : Nat) :
    EthLibIdentity.Cryptography.Hash.Sha256.Spec.messageWord input t = EthLib.Cryptography.Hash.Sha256.Spec.messageWord input t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases early : t < 16
    · rw [EthLibIdentity.Cryptography.Hash.Sha256.Spec.messageWord, EthLib.Cryptography.Hash.Sha256.Spec.messageWord,
        dif_pos early, dif_pos early]
    · rw [EthLibIdentity.Cryptography.Hash.Sha256.Spec.messageWord, EthLib.Cryptography.Hash.Sha256.Spec.messageWord,
        dif_neg early, dif_neg early, ih _ (by omega), ih _ (by omega),
        ih _ (by omega), ih _ (by omega)]
      rfl

private theorem rounds (input : Vector (BitVec 32) 16)
    (initial : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) (n : Nat) :
    convert (EthLibIdentity.Cryptography.Hash.Sha256.Spec.rounds input initial n) =
      EthLib.Cryptography.Hash.Sha256.Spec.rounds input (convert initial) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have oneRound (s : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) (k w : BitVec 32) :
        convert (EthLibIdentity.Cryptography.Hash.Sha256.Spec.step s k w) = EthLib.Cryptography.Hash.Sha256.Spec.step (convert s) k w := rfl
    rw [EthLibIdentity.Cryptography.Hash.Sha256.Spec.rounds, EthLib.Cryptography.Hash.Sha256.Spec.rounds, oneRound, ih, schedule]
    rfl

private theorem compression (input : Vector (BitVec 32) 16)
    (initial : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) :
    convert (EthLibIdentity.Cryptography.Hash.Sha256.Spec.compression input initial) =
      EthLib.Cryptography.Hash.Sha256.Spec.compression input (convert initial) := by
  have checked := rounds input initial 64
  simp only [EthLibIdentity.Cryptography.Hash.Sha256.Spec.compression, EthLib.Cryptography.Hash.Sha256.Spec.compression, ← checked]
  simp only [convert]
  congr 1 <;> apply BitVec.add_comm

private theorem blocks (message : ByteArray) (initial : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) (n : Nat) :
    convert (EthLibIdentity.Cryptography.Hash.Sha256.Spec.blocks message initial n) =
      EthLib.Cryptography.Hash.Sha256.Spec.blocks message (convert initial) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [EthLibIdentity.Cryptography.Hash.Sha256.Spec.blocks, EthLib.Cryptography.Hash.Sha256.Spec.blocks, compression, ih]
    rfl

theorem sha256_specs_agree (message : ByteArray) :
    EthLibIdentity.Cryptography.Hash.Sha256.Spec.hash message = EthLib.Cryptography.Hash.Sha256.Spec.hash message := by
  have padding : EthLibIdentity.Cryptography.Hash.Sha256.Spec.padded message = EthLib.Cryptography.Hash.Sha256.Spec.padded message := rfl
  have initial : convert EthLibIdentity.Cryptography.Hash.Sha256.Spec.initial = EthLib.Cryptography.Hash.Sha256.Spec.initial := rfl
  have digest (s : EthLibIdentity.Cryptography.Hash.Sha256.Spec.State) : EthLibIdentity.Cryptography.Hash.Sha256.Spec.digest s =
      EthLib.Cryptography.Hash.Sha256.Spec.digest (convert s) := rfl
  rw [EthLibIdentity.Cryptography.Hash.Sha256.Spec.hash, EthLib.Cryptography.Hash.Sha256.Spec.hash, digest, blocks, initial, padding]

def Input.preimage (input : Input) : ByteArray :=
  "discovery v5 identity proof".toUTF8 ++ ⟨input.challenge.toArray⟩ ++
    input.ephemeralKey ++ ⟨input.destination.toArray⟩

theorem Input.preimage_size (input : Input) : input.preimage.size = 155 := by
  rw [Input.preimage, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
    ephemeralKey_size]
  simp only [ByteArray.size, Vector.size_toArray]
  decide +kernel

theorem linked_digest (input : Input) :
    Crypto.Reference.digest input.preimage = input.digest := by
  have fits : input.preimage.size < 2 ^ 61 := by rw [input.preimage_size]; decide
  have sha := (EthLibIdentity.Cryptography.Hash.Sha256.hash_eq_spec input.preimage fits).trans
    ((sha256_specs_agree input.preimage).trans (EthLib.Cryptography.Hash.Sha256.hash_eq_spec input.preimage fits).symm)
  rw [Crypto.Reference.digest, if_neg (Nat.not_le_of_lt fits)]
  unfold Input.digest EthLibIdentity.Networking.Discv5.idSignatureHash
  change EthLib.Cryptography.Hash.Sha256.hash32 input.preimage =
    Vector.ofFn (fun i => (EthLibIdentity.Cryptography.Hash.Sha256.hash input.preimage).data[i.val]?.getD 0)
  rw [sha]
  apply Vector.ext
  intro i bound
  simp [EthLib.Cryptography.Hash.Sha256.hash32]

end Discv5.IDVerify
