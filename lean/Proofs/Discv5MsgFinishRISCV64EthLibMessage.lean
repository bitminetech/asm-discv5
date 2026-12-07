import Equal.Discv5MsgFinishRISCV64
import Proofs.Discv5MsgFinishEthLibMessage

namespace Discv5.MsgFinish.RISCV64

open Discv5.Baseline EthLib.Networking.Discv5 EthLib.Serialization.Rlp
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Machine)

/-- With the typed message's encoded fields in the native payload, the Sail
execution produces the buffer descriptor and EthLib's message bytes. -/
theorem ethlib_message_output {p : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry p s base) (completed : Completed base s t trace) (message : Message) (fieldsBytes : ByteArray)
    (fields : joinEncodings message.fields = .ok fieldsBytes) (fits : fieldsBytes.size < 2^64)
    (payloadBytes : payload p s = nativeBytes fieldsBytes)
    (typeByte : (kind s).truncate 8 = message.type.toBitVec) :
    .ok (Copy.RISCV64.inputBytes (layout p) t (output s).size (destination s)) =
      message.encode.map (fun bytes =>
        littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
          littleEndianWord (nativeBytes bytes).length ++ nativeBytes bytes) := by
  rw [RISCV64.discv5_msg_finish.equal.reference p s base t trace entry completed]
  unfold encoded
  rw [payloadBytes]
  exact ethlib_message_descriptor (kind s) message fieldsBytes fields fits typeByte

end Discv5.MsgFinish.RISCV64
