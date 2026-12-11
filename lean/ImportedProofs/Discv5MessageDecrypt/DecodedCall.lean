import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.MessageDecrypt

open Crypto.Reference

def authLength (clear : ByteArray) : Nat := 256 * clear[37]!.toNat + clear[38]!.toNat

/-- The independent packet-decoder success criteria before the association
and nonce are copied into the caller's Header. -/
structure DecoderAcceptance (packet clear : ByteArray) : Prop where
  packetMin : 63 ≤ packet.size
  packetMax : packet.size ≤ 1280
  protocol : clear.extract 16 22 = ⟨#[100, 105, 115, 99, 118, 53]⟩
  version : clear[22]! ≠ 0 ∨ clear[23]! ≠ 0
  authFits : authLength clear ≤ packet.size - 39
  authLimit : authLength clear ≤ 473
  flag :
    (clear[24]! = 0 ∧ authLength clear = 32 ∧ 48 ≤ packet.size - 39) ∨
    (clear[24]! = 1 ∧ authLength clear = 24) ∨
    (clear[24]! = 2 ∧ 131 ≤ authLength clear ∧ authLength clear - 131 ≤ 300 ∧
      clear[71]! = 64 ∧ clear[72]! = 33)

theorem unmask_size (packet : ByteArray) (localId : EthLib.Base.Bytes32) (iv : 16 ≤ packet.size) :
    (unmask packet localId iv).size = min packet.size 512 := by
  simp only [unmask, ByteArray.size_append, ByteArray.size_extract, aes128CtrXor_size,
    Nat.min_eq_left iv, Nat.sub_zero]
  have min16 : 16 ≤ min 512 packet.size := Nat.le_min.mpr ⟨by decide, iv⟩
  omega

def decodedOutput (clear : ByteArray) (hasStatic : 39 ≤ clear.size) : Header :=
  ⟨clear.extract 0 (39 + authLength clear), EthLib.Base.readBytes clear 25 12 (by omega)⟩

/-- For the same packet and local node ID, decoder acceptance establishes the
header supplied to the opener. The unmasked prefix extent follows from the
CTR reference length, independently of the caller's buffer capacity. -/
theorem accepted_decoder_matches (packet : ByteArray) (localId : EthLib.Base.Bytes32)
    (iv : 16 ≤ packet.size) (accepted : DecoderAcceptance packet (unmask packet localId iv)) :
    ∃ hasStatic : 39 ≤ (unmask packet localId iv).size,
      MatchingDecode packet (decodedOutput (unmask packet localId iv) hasStatic) := by
  let clear := unmask packet localId iv
  have extent : clear.size = min packet.size 512 := unmask_size packet localId iv
  have hasStatic : 39 ≤ clear.size := by
    rw [extent]
    exact Nat.le_min.mpr ⟨by have := accepted.packetMin; omega, by decide⟩
  have authFits : 39 + authLength clear ≤ packet.size := by
    have grant : authLength clear ≤ packet.size - 39 := accepted.authFits
    have := accepted.packetMin
    omega
  have authFitsClear : 39 + authLength clear ≤ clear.size := by
    rw [extent]
    exact Nat.le_min.mpr ⟨authFits, by have bound : authLength clear ≤ 473 := accepted.authLimit; omega⟩
  refine ⟨hasStatic, localId, iv, accepted.packetMin, accepted.packetMax, hasStatic, accepted.protocol,
    accepted.version, authFits, accepted.authLimit, authFitsClear, ?_, rfl, rfl⟩
  rcases accepted.flag with ⟨flag, auth, minimum⟩ | flag | ⟨flag, lower, upper, signature, key⟩
  · exact .inl ⟨flag, auth, by omega⟩
  · exact .inr (.inl flag)
  · refine .inr (.inr ⟨flag, lower, ?_, signature, key⟩)
    change authLength (unmask packet localId iv) ≤ 431
    omega

end Discv5.MessageDecrypt
