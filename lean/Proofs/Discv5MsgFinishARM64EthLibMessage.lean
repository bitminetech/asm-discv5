import Equal.Discv5MsgFinishARM64
import Proofs.Discv5MsgFinishEthLibMessage

namespace Discv5.MsgFinish.ARM64

open Arm64 EthLib.Networking.Discv5 EthLib.Serialization.Rlp

/-- When the native payload contains the typed message's encoded fields,
the native output consists of its buffer descriptor and EthLib's message bytes. -/
theorem ethlib_message_output {s t : State} {trace : List Access}
    (entry : Entry s) (completed : Completed s t trace) (message : Message) (payload : ByteArray)
    (fields : joinEncodings message.fields = .ok payload) (fits : payload.size < 2^64)
    (payloadBytes : readPayload s = nativeBytes payload)
    (typeByte : (kind s).truncate 8 = message.type.toBitVec) :
    .ok (Copy.ARM64.readBytes t.mem (destination s) (output s).size) =
      message.encode.map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) := by
  rw [ARM64.discv5_msg_finish.equal.reference s t trace entry completed]
  have byteMap : message.encode.map (fun bytes =>
      littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
        littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) =
      (message.encode.map nativeBytes).map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord bytes.length ++ bytes) := by
    cases message.encode <;> rfl
  rw [byteMap, ethlib_message_body message payload fields fits]
  unfold encoded reference
  rw [payloadBytes]
  have exactBody : body (kind s) (nativeBytes payload) =
      body (BitVec.ofNat 64 message.type.toNat) (nativeBytes payload) := by
    simp only [body, typeByte, truncate_type]
  rw [exactBody]
  rfl

end Discv5.MsgFinish.ARM64
