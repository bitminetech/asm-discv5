import EthLib.Networking.Discv5.Message
import Reference.Discv5MsgFinish
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.MsgFinish

open EthLib.Serialization.Rlp EthLib.Networking.Discv5

def nativeBytes (bytes : ByteArray) : List (BitVec 8) :=
  bytes.data.toList.map UInt8.toBitVec

theorem truncate_type (kind : UInt8) : (BitVec.ofNat 64 kind.toNat).truncate 8 = kind.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (kind.toNat % 2^64) % 2^8 = kind.toNat
  have bound := kind.toNat_lt
  rw [Nat.mod_eq_of_lt (show kind.toNat < 2^64 by omega), Nat.mod_eq_of_lt bound]

theorem ethlib_message_body (message : Message) (payload : ByteArray)
    (encodedFields : joinEncodings message.fields = .ok payload) (fits : payload.size < 2^64) :
    (message.encode.map nativeBytes) =
      .ok (body (BitVec.ofNat 64 message.type.toNat) (nativeBytes payload)) := by
  have number : (BitVec.ofNat 64 payload.size).toNat = payload.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have byteCount : (nativeBytes payload).length = payload.size := by
    change (payload.data.toList.map UInt8.toBitVec).length = payload.data.size
    rw [List.length_map, Array.length_toList]
  have encodedHeader := Discv5.RLPHeader.lengthPrefix_ethlib .list (BitVec.ofNat 64 payload.size)
  rw [number] at encodedHeader
  cases headerResult : lengthPrefix .list payload.size with
  | error e =>
    rw [headerResult] at encodedHeader
    contradiction
  | ok prefixBytes =>
    have headerBytes : header (BitVec.ofNat 64 payload.size) = nativeBytes prefixBytes := by
      unfold header Discv5.RLPHeader.ethlibReference
      change (Discv5.RLPHeader.readEthLib (lengthPrefix .list (BitVec.ofNat 64 payload.size).toNat)).toOption.getD [] = _
      rw [number, headerResult]
      rfl
    unfold Message.encode
    rw [encode]
    simp only [encodedFields, headerResult, Except.bind, bind, pure, Except.map]
    rw [body, byteCount, headerBytes, truncate_type]
    simp [Except.pure, nativeBytes, ByteArray.data_append, Array.toList_append, List.map_append]

theorem ethlib_message_descriptor (kind : BitVec 64) (message : Message) (payload : ByteArray)
    (fields : joinEncodings message.fields = .ok payload) (fits : payload.size < 2^64)
    (typeByte : kind.truncate 8 = message.type.toBitVec) :
    .ok (reference kind (nativeBytes payload)) =
      message.encode.map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) := by
  have byteMap : message.encode.map (fun bytes =>
      littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
        littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) =
      (message.encode.map nativeBytes).map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord bytes.length ++ bytes) := by
    cases message.encode <;> rfl
  rw [byteMap, ethlib_message_body message payload fields fits]
  have exactBody : body kind (nativeBytes payload) =
      body (BitVec.ofNat 64 message.type.toNat) (nativeBytes payload) := by
    simp only [body, typeByte, truncate_type]
  unfold reference
  rw [exactBody]
  rfl

end Discv5.MsgFinish
