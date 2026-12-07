import Equal.Discv5MsgFinishX86_64
import Proofs.Discv5MsgFinishEthLibMessage

namespace Discv5.MsgFinish.X86_64

open X86 EthLib.Networking.Discv5 EthLib.Serialization.Rlp

/-- When the native payload contains the typed message's encoded fields,
the native output consists of its buffer descriptor and EthLib's message bytes. -/
theorem ethlib_message_output {g : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry g s) (completed : Completed s t trace) (message : Message) (fieldsBytes : ByteArray)
    (fields : joinEncodings message.fields = .ok fieldsBytes) (fits : fieldsBytes.size < 2^64)
    (payloadBytes : payload s = nativeBytes fieldsBytes)
    (typeByte : (kind s).truncate 8 = message.type.toBitVec) :
    .ok (Copy.X86_64.readBytes t.mem (destination s) (output s).size) =
      message.encode.map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) := by
  rw [X86_64.discv5_msg_finish.equal.reference g s t trace entry completed]
  unfold encoded
  rw [payloadBytes]
  exact ethlib_message_descriptor (kind s) message fieldsBytes fields fits typeByte

end Discv5.MsgFinish.X86_64
