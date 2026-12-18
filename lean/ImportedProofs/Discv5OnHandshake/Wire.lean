import Reference.Discv5OnHandshake

namespace Discv5.OnHandshake
open MessageDecrypt Crypto.Reference
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {i : Input}

/-- The caller establishes these relations by successful flag-two decoding.
    The untrusted record and sealed suffix still require authentication. -/
structure Decoded (i : Input) where
  iv : 16 ≤ i.packet.size
  prefixOk : DecodedPrefix i.packet (unmask i.packet i.recipient iv) i.header
  flag : (unmask i.packet i.recipient iv)[24]! = 2
  sender : i.sender.toList = (i.header.associated.extract 39 71).data.toList
  signature : (i.decoded.toList.drop 96).take 64 =
    (i.header.associated.extract 73 137).data.toList
  ephemeralKey : (ephemeral i).toList = (i.header.associated.extract 137 170).data.toList
  record : i.record = i.header.associated.extract 170 i.header.associated.size

theorem Decoded.matching (d : Decoded i) : MatchingDecode i.packet i.header :=
  ⟨i.recipient,d.iv,d.prefixOk⟩

theorem Decoded.bounds (d : Decoded i) :
    170 ≤ i.header.associated.size ∧ i.header.associated.size ≤ 470 ∧
    i.header.associated.size ≤ i.packet.size ∧ i.packet.size ≤ 1280 := by
  refine ⟨?_,?_,d.prefixOk.associated_bounds.2.2,d.prefixOk.packetMax⟩ <;>
    rw [d.prefixOk.associated_size] <;>
    rcases d.prefixOk.flags with msg | who | hs
  all_goals first | exact False.elim (by have := d.flag.symm.trans msg.1; contradiction)
                  | exact False.elim (by have := d.flag.symm.trans who.1; contradiction)
                  | have := hs.2.1; have := hs.2.2.1; omega

theorem Decoded.record_size (d : Decoded i) :
    i.record.size + 170 = i.header.associated.size ∧ i.record.size ≤ 300 := by
  rw [d.record, ByteArray.size_extract, Nat.min_self]
  have := d.bounds
  omega

theorem Decoded.suffix (d : Decoded i) :
    (sealed i.packet i.header).size = i.packet.size - (170 + i.record.size) ∧
    (sealed i.packet i.header).size ≤ 1110 := by
  rw [d.prefixOk.sealed_size.1]
  have := d.bounds
  have := d.record_size
  omega

def authenticated (i : Input) (keys : SessionKeys) :=
  17 ≤ (sealed i.packet i.header).size ∧
    gcmTagMatches (aes128Expand (readKey keys)) i.header.nonce
      (sealed i.packet i.header) i.header.associated

def plaintext (i : Input) (keys : SessionKeys) :=
  gcmCiphertext (aes128Expand (readKey keys)) i.header.nonce
    (gcmEncryptedPayload (sealed i.packet i.header))

variable {keys : SessionKeys}

theorem plaintext_size (d : Decoded i) (key : SessionKeys) :
    (plaintext i key).size = i.packet.size - (186 + i.record.size) := by
  rw [plaintext, gcmCiphertext_size, gcmEncryptedPayload_size, d.suffix.1]
  omega

theorem opened (d : Decoded i) (auth : authenticated i keys) :
    attempt i keys = (0,some ⟨1304,24,plaintext i keys⟩) := by
  have := d.suffix
  exact openMessage_accepted _ _ d.matching auth.1 (by omega) auth.2

theorem rejected (d : Decoded i) (bad : ¬ authenticated i keys) :
    attempt i keys = (7,none) := by
  by_cases short : (sealed i.packet i.header).size < 17
  · exact openMessage_short _ _ short
  have := d.suffix
  exact openMessage_rejected _ _ d.matching (by omega) (by omega)
    (fun tag => bad ⟨by omega,tag⟩)

end Discv5.OnHandshake
