import Reference.Discv5OnHandshake
import Proofs.Discv5DeriveKeysReference

namespace Discv5.OnHandshake
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open DeriveKeys (material splitKeys)

variable {i : Input} {j : Nat} {keys : SessionKeys}

theorem lengths (h : DeriveKeys.reference (derivation i j) = some keys) :
    keys.initiatorKey.size = 16 ∧ keys.recipientKey.size = 16 := by
  obtain ⟨code,secret,call⟩ := DeriveKeys.ecdh_total (derivation i j)
  rw [(DeriveKeys.linked_reference call).1] at h
  cases secret with
  | none => contradiction
  | some secret =>
    have eq : splitKeys (material (derivation i j) secret) = keys := Option.some.inj h
    rw [← eq]
    simp [splitKeys, ByteArray.size_extract, DeriveKeys.material_size]

theorem directions (h : DeriveKeys.reference (derivation i j) = some keys) (k : Nat) (hk : k < 16) :
    (payload i keys).readKey k = (DeriveKeys.encode keys)[k]!.toBitVec ∧
    (payload i keys).writeKey k = (DeriveKeys.encode keys)[16+k]!.toBitVec ∧
    (payload i keys).readKey k = (readKey keys)[k].toBitVec := by
  obtain ⟨left,right⟩ := lengths h
  have len : (DeriveKeys.encode keys).size = 32 := by simp [DeriveKeys.encode, left, right]
  have first : k < keys.initiatorKey.size := by omega
  have last : k < keys.recipientKey.size := by omega
  have one : k < (DeriveKeys.encode keys).size := by omega
  have two : 16+k < (DeriveKeys.encode keys).size := by omega
  simp only [payload, SessionPut.inserted, readKey, Vector.getElem_ofFn,
    getElem!_pos keys.initiatorKey k first, getElem!_pos keys.recipientKey k last,
    getElem!_pos (DeriveKeys.encode keys) k one, getElem!_pos (DeriveKeys.encode keys) (16+k) two]
  simp [DeriveKeys.encode, left, hk]
  rw [ByteArray.getElem_append_right (by omega)]
  simp [left]

end Discv5.OnHandshake
