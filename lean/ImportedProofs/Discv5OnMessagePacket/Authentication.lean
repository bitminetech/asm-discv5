import ImportedProofs.Discv5OnMessagePacket.Expiry

namespace Discv5.OnMessagePacket

open MessageDecrypt Crypto.Reference

variable {i : Input} {j : Nat}

/-- Successful ordinary decode of this packet with the recipient's masking key. -/
structure Decoded (i : Input) where
  localId : EthLib.Base.Bytes32
  iv : 16 ≤ i.packet.size
  prefixOk : DecodedPrefix i.packet (unmask i.packet localId iv) i.header
  ordinary : (unmask i.packet localId iv)[24]! = 0
  sender : i.sender.toList = (i.header.associated.extract 39 71).data.toList

theorem Decoded.matching (d : Decoded i) : MatchingDecode i.packet i.header :=
  ⟨d.localId,d.iv,d.prefixOk⟩

theorem Decoded.bounds (d : Decoded i) :
    i.header.associated.size = 71 ∧ 87 ≤ i.packet.size ∧ i.packet.size ≤ 1280 := by
  rw [d.prefixOk.associated_size]
  rcases d.prefixOk.flags with msg | who | handshake
  · rw [msg.2.1]
    exact ⟨rfl,msg.2.2,d.prefixOk.packetMax⟩
  · have bad := d.ordinary.symm.trans who.1
    contradiction
  · have bad := d.ordinary.symm.trans handshake.1
    contradiction

theorem Decoded.suffix (d : Decoded i) :
    (sealed i.packet i.header).size = i.packet.size - 71 ∧
    16 ≤ (sealed i.packet i.header).size ∧ (sealed i.packet i.header).size ≤ 1209 := by
  rw [d.prefixOk.sealed_size.1,d.bounds.1]
  have := d.bounds
  omega

def authenticated (i : Input) (j : Nat) :=
  17 ≤ (sealed i.packet i.header).size ∧
    gcmTagMatches (aes128Expand (i.readKey j)) i.header.nonce
      (sealed i.packet i.header) i.header.associated

def plaintext (i : Input) (j : Nat) :=
  gcmCiphertext (aes128Expand (i.readKey j)) i.header.nonce
    (gcmEncryptedPayload (sealed i.packet i.header))

theorem plaintext_size (d : Decoded i) (j : Nat) :
    (plaintext i j).size = i.packet.size - 87 := by
  rw [plaintext,gcmCiphertext_size,gcmEncryptedPayload_size,d.suffix.1,Nat.sub_sub]

theorem opened (d : Decoded i) (auth : authenticated i j) :
    attempt i j = (0,some ⟨1304,24,plaintext i j⟩) := by
  have := d.suffix
  exact openMessage_accepted _ _ d.matching auth.1 (by omega) auth.2

theorem rejected (d : Decoded i) (bad : ¬ authenticated i j) :
    attempt i j = (7,none) := by
  by_cases short : (sealed i.packet i.header).size < 17
  · exact openMessage_short _ _ short
  have := d.suffix
  exact openMessage_rejected _ _ d.matching (by omega) (by omega)
    (fun tag => bad ⟨by omega,tag⟩)

theorem payload (d : Decoded i) (auth : authenticated i j) :
    1 ≤ (plaintext i j).size ∧ (plaintext i j).size ≤ 1193 ∧
    (⟨1304,24,plaintext i j⟩ : ByteList).WellFormed ∧
    openTypedMessage i.packet i.header (i.readKey j) 1304 =
      some (EthLib.Networking.Discv5.Message.decode (plaintext i j)) := by
  have suf := d.suffix
  have len := auth.1
  have size := plaintext_size d j
  refine ⟨by omega,by omega,⟨Nat.le_refl _,by change 24 % 8 = 0; decide,by change 24 ≤ 1304; decide,?_⟩,openTypedMessage_eq (opened d auth)⟩
  change (plaintext i j).size ≤ 1304 - 24
  omega

end Discv5.OnMessagePacket
