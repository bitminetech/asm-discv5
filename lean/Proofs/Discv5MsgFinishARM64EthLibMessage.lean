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
  unfold encoded
  rw [payloadBytes]
  exact ethlib_message_descriptor (kind s) message payload fields fits typeByte

end Discv5.MsgFinish.ARM64
