import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeCheck

namespace Discv5.PacketDecode.X86_64

open EthLibPacket.Networking.Discv5 (Authdata)

theorem v4_handshake_fields (bytes : List UInt8) :
    v4Auth 2 bytes = if handshakeFits bytes then
      (Authdata.vectorOf 32 (bytes.take 32)).map (fun id =>
        .handshake id ⟨((bytes.drop 34).take 64).toArray⟩ ⟨((bytes.drop 98).take 33).toArray⟩
          ⟨(bytes.drop 131).toArray⟩)
      else none := by
  by_cases short : bytes.length < 34
  · rw [handshake_short bytes short, if_neg (fun h => Nat.not_le_of_lt (by omega) h.1)]
  have sig : 32 < bytes.length := by omega
  have key : 33 < bytes.length := by omega
  have peeled : bytes.drop 32 = bytes[32] :: bytes[33] :: bytes.drop 34 := by
    rw [List.drop_eq_getElem_cons sig, List.drop_eq_getElem_cons key]
  rw [v4_handshake bytes (bytes.drop 34) bytes[32] bytes[33] peeled]
  have equivalent :
      (bytes[32] = 64 ∧ bytes[33] = 33 ∧ 97 ≤ (bytes.drop 34).length ∧ (bytes.drop 34).length ≤ 397) ↔
      handshakeFits bytes := by
    unfold handshakeFits
    rw [getElem?_pos bytes 32 sig, getElem?_pos bytes 33 key, List.length_drop]
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨signature, publicKey, minimum, maximum⟩
      exact ⟨by omega, signature, publicKey, by omega⟩
    · rintro ⟨minimum, signature, publicKey, maximum⟩
      exact ⟨signature, publicKey, by omega, by omega⟩
  by_cases accepted : handshakeFits bytes
  · rw [if_pos accepted, if_pos (equivalent.mpr accepted)]
    simp only [List.drop_drop]
  · rw [if_neg accepted, if_neg (fun h => accepted (equivalent.mp h))]

theorem handshake_field_lengths {bytes : List UInt8} (h : handshakeFits bytes) :
    (bytes.take 32).length = 32 ∧ ((bytes.drop 34).take 64).length = 64 ∧
      ((bytes.drop 98).take 33).length = 33 ∧ (bytes.drop 131).length = bytes.length - 131 := by
  have lower := h.1
  simp only [List.length_take, List.length_drop]
  exact ⟨Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), trivial⟩

end Discv5.PacketDecode.X86_64
