import Reference.Discv5PacketDecodePrefix

namespace Discv5.PacketDecode

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

def fromPacket (plain : List UInt8) (packet : Packet) : Header :=
  ⟨packet.maskingIv, packet.header.nonce, packet.header.authdata,
    packet.maskingIv.toList ++ plain.take (23 + authSize plain)⟩

/-- Agreement of the two envelope policies on the fields read by the codecs.
The obligations apply only when the preceding shared parse stages succeed. -/
structure CommonPolicy (size : Nat) (plain rest : List UInt8) : Prop where
  version : plain.take 6 = PROTOCOL_ID →
    ((plain.drop 6).take 2 ≠ [0, 0] ↔ (plain.drop 6).take 2 = VERSION)
  validStatic : ∀ flag, plain[8]? = some flag → 23 + authSize plain ≤ rest.length →
    (flag ≠ 1 → 87 ≤ size) ∧ authSize plain ≤ 473 ∧
    (flag = 1 → rest.drop (23 + authSize plain) = [])
  v4Fields : ∀ flag id signature ephemeralKey record, plain[8]? = some flag →
    23 + authSize plain ≤ rest.length →
    Authdata.decode flag ((plain.drop 23).take (authSize plain)) =
      .ok (.handshake id signature ephemeralKey record) →
    signature.size = 64 ∧ ephemeralKey.size = 33 ∧ record.size ≤ 300

private theorem protocolVersion (plain : List UInt8) :
    plain.take 8 = PROTOCOL_ID ++ VERSION ↔
      plain.take 6 = PROTOCOL_ID ∧ (plain.drop 6).take 2 = VERSION := by
  have splitEight : plain.take 8 = plain.take 6 ++ (plain.drop 6).take 2 := by
    conv => lhs; rw [← List.take_append_drop 6 plain, List.take_append]
    by_cases length : 6 ≤ plain.length
    · simp [List.length_take, Nat.min_eq_left length, List.take_take]
    · have a : (plain.take 6).length ≤ 8 := by simp only [List.length_take]; omega
      rw [List.take_of_length_le a, List.drop_eq_nil_of_le (by omega : plain.length ≤ 6)]
      simp
  constructor
  · intro accepted
    constructor
    · have h := congrArg (List.take 6) accepted
      simpa only [List.take_take, show min 6 8 = 6 by decide] using h
    · have h := congrArg (List.drop 6) accepted
      rwa [List.drop_take, show 8 - 6 = 2 by decide] at h
  · rintro ⟨proto, version⟩
    rw [splitEight, proto, version]

attribute [local simp] Option.map_none Option.map_some

private theorem decodeClear_matches (packet : ByteArray) (destId : NodeId) (iv : Block)
    (bounds : ¬(packet.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.size))
    (first : Authdata.vectorOf 16 (packet.data.toList.take 16) = some iv)
    (policy : CommonPolicy packet.size (mask destId iv (packet.data.toList.drop 16))
      (packet.data.toList.drop 16)) :
    decodeClear packet.size iv (mask destId iv (packet.data.toList.drop 16)) =
      (Packet.decode destId packet).toOption.map
        (fromPacket (mask destId iv (packet.data.toList.drop 16))) := by
  let rest := packet.data.toList.drop 16
  let plain := mask destId iv rest
  have restLength : rest.length = packet.size - 16 := by
    simp only [rest, List.length_drop, Array.length_toList]
    rfl
  have low : 16 ≤ packet.size := by
    have h : ¬ packet.size < MIN_PACKET_SIZE := fun short => bounds (.inl short)
    change ¬ packet.size < 63 at h
    omega
  unfold Packet.decode
  simp only [Bind.bind, Except.bind, if_neg bounds, first, pure, Pure.pure, Except.pure,
    STATIC_HEADER_SIZE]
  have authEq : EthLibPacket.Base.ByteOrder.ofBE (((mask destId iv (packet.data.toList.drop 16)).drop 21).take 2) =
      authSize (mask destId iv (packet.data.toList.drop 16)) := rfl
  simp only [authEq]
  change rest.length = packet.size - 16 at restLength
  generalize clearEq : mask destId iv (packet.data.toList.drop 16) = clear at policy ⊢
  generalize restEq : packet.data.toList.drop 16 = tail at policy ⊢
  have tailLength : tail.length = packet.size - 16 := by simpa only [rest, restEq] using restLength
  clear clearEq restEq restLength plain rest
  unfold decodeClear
  by_cases hProto : clear.take 6 = PROTOCOL_ID
  · rw [if_neg (not_not_intro hProto)]
    by_cases hVersion : (clear.drop 6).take 2 = VERSION
    · have localVersion := (policy.version hProto).mpr hVersion
      have upstreamVersion := (protocolVersion clear).mpr ⟨hProto, hVersion⟩
      rw [if_neg localVersion, if_pos upstreamVersion]
      cases hFlag : clear[8]? with
      | none => rfl
      | some flag =>
        cases hNonce : Authdata.vectorOf 12 ((clear.drop 9).take 12) with
        | none => rfl
        | some nonce =>
          let reject := (flag ≠ 1 ∧ packet.size < 87) ∨ packet.size < 39 + authSize clear ∨
            473 < authSize clear
          change (if reject then none else _) = _
          by_cases fits : 23 + authSize clear ≤ tail.length
          · obtain ⟨minSize, maxAuth, noSuffix⟩ := policy.validStatic flag hFlag fits
            have enough : ¬reject := by
              dsimp only [reject]
              intro bad
              rcases bad with ⟨nf, short⟩ | short | large
              · exact (Nat.not_lt.mpr (minSize nf)) short
              · omega
              · omega
            rw [if_neg enough]
            simp only [if_neg (Nat.not_lt.mpr fits)]
            cases hAuth : Authdata.decode flag ((clear.drop 23).take (authSize clear)) with
            | error error => rfl
            | ok auth =>
              have noLeftover : ¬ (flag = 1 ∧ tail.drop (23 + authSize clear) ≠ []) := by
                exact fun ⟨yes, nonempty⟩ => nonempty (noSuffix yes)
              simp only [Except.toOption, if_neg noLeftover]
              cases auth with
              | message => rfl
              | whoareyou => rfl
              | handshake id signature ephemeralKey record =>
                obtain ⟨sig, key, size⟩ := policy.v4Fields flag id signature ephemeralKey record hFlag fits hAuth
                change (if signature.size ≠ 64 ∨ ephemeralKey.size ≠ 33 ∨ 300 < record.size then none else _) = _
                rw [if_neg (by omega : ¬ (signature.size ≠ 64 ∨ ephemeralKey.size ≠ 33 ∨ 300 < record.size))]
                rfl
          · have short : packet.size < 39 + authSize clear := by omega
            have bad : reject := .inr (.inl short)
            rw [if_pos bad]
            simp only [if_pos (Nat.lt_of_not_ge fits)]
            rfl
    · have rejected : (clear.drop 6).take 2 = [0, 0] :=
        Decidable.byContradiction fun different => hVersion ((policy.version hProto).mp different)
      have upstreamRejected : clear.take 8 ≠ PROTOCOL_ID ++ VERSION :=
        fun yes => hVersion ((protocolVersion clear).mp yes).2
      rw [if_pos rejected, if_neg upstreamRejected]
      rfl
  · have upstreamRejected : clear.take 8 ≠ PROTOCOL_ID ++ VERSION :=
      fun yes => hProto ((protocolVersion clear).mp yes).1
    rw [if_pos hProto, if_neg upstreamRejected]
    rfl

/-- The full pinned packet decoder and the header ABI agree on their common
envelope policy, after projecting away the sealed message. -/
theorem reference_matches_packet (packet : ByteArray) (destId : NodeId) (iv : Block)
    (first : Authdata.vectorOf 16 (packet.data.toList.take 16) = some iv)
    (policy : CommonPolicy packet.size (mask destId iv (packet.data.toList.drop 16))
      (packet.data.toList.drop 16)) :
    reference destId packet = (Packet.decode destId packet).toOption.map
      (fromPacket (mask destId iv (packet.data.toList.drop 16))) := by
  rw [reference_full_unmask]
  by_cases bounds : packet.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.size
  · simp only [bounds, if_true, Packet.decode, Bind.bind, Except.bind, Except.toOption, Option.map_none]
  · simp only [if_neg bounds, first]
    exact decodeClear_matches packet destId iv bounds first policy

end Discv5.PacketDecode
