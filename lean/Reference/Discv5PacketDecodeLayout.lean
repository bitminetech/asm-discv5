import Reference.Discv5PacketDecodeAuth

namespace Discv5.PacketDecode

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

theorem decoded_size (node : NodeId) (iv : Block) (packet : ByteArray)
    (minimum : 63 ≤ packet.size) :
    47 ≤ (mask node iv (masked packet)).length ∧
      (mask node iv (masked packet)).length = min 496 (packet.size - 16) := by
  rw [unmasked_agrees, Array.length_toList]
  change 47 ≤ (unmasked node iv ⟨(masked packet).toArray⟩).size ∧
    (unmasked node iv ⟨(masked packet).toArray⟩).size = _
  rw [unmasked_length, show (⟨(masked packet).toArray⟩ : ByteArray).size = (masked packet).length
    from List.size_toArray, masked_length]
  omega

theorem decodeClear_after_static (size : Nat) (iv : Block) (plain : List UInt8)
    (id : plain.take 6 = PROTOCOL_ID) (version : (plain.drop 6).take 2 ≠ [0, 0])
    {flag : UInt8} (discriminator : plain[8]? = some flag)
    {nonce : Vector UInt8 12} (nonceBytes : Authdata.vectorOf 12 ((plain.drop 9).take 12) = some nonce) :
    decodeClear size iv plain =
      if (flag ≠ 1 ∧ size < 87) ∨ size < 39 + authSize plain ∨ 473 < authSize plain then none
      else (v4Auth flag ((plain.drop 23).take (authSize plain))).map
        fun auth => ⟨iv, nonce, auth, iv.toList ++ plain.take (23 + authSize plain)⟩ := by
  unfold decodeClear
  rw [if_neg (not_not_intro id), if_neg version, discriminator]
  change (do
    let nonce ← Authdata.vectorOf 12 ((plain.drop 9).take 12)
    _) = _
  rw [nonceBytes]
  let bad := (flag ≠ 1 ∧ size < 87) ∨ size < 39 + authSize plain ∨ 473 < authSize plain
  change (if bad then none else _) = (if bad then none else _)
  by_cases failure : bad
  · rw [if_pos failure, if_pos failure]
  · rw [if_neg failure, if_neg failure]
    unfold v4Auth
    cases (Authdata.decode flag ((plain.drop 23).take (authSize plain))).toOption with
    | none => rfl
    | some auth =>
      cases auth with
      | message => rfl
      | whoareyou => rfl
      | handshake _ signature key record =>
        let malformed := signature.size ≠ 64 ∨ key.size ≠ 33 ∨ 300 < record.size
        change (if malformed then none else _) = (if malformed then none else _).map _
        by_cases rejected : malformed <;> simp only [rejected, if_true, if_false] <;> rfl

theorem authentication_extent (packet : ByteArray) (n : Nat)
    (fits : 39 + n ≤ packet.size) (bounded : n ≤ 473) :
    23 + n ≤ min 496 (packet.size - 16) := by omega

theorem associated_size (iv : Block) (plain : List UInt8) (n : Nat)
    (fits : 23 + n ≤ plain.length) :
    (iv.toList ++ plain.take (23 + n)).length = 39 + n := by
  simp only [List.length_append, Vector.length_toList, List.length_take, Nat.min_eq_left fits]
  omega

theorem sequence_matches_big_endian (bytes : List UInt8) :
    (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE bytes)).toBitVec =
      BitVec.ofNat 64 (bytes.foldl (fun acc octet => 256 * acc + octet.toNat) 0) := by
  rw [EthLibPacket.Base.ByteOrder.ofBE_eq_foldl]
  rfl

end Discv5.PacketDecode
