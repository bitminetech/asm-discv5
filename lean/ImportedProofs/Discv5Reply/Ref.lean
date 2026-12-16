import ImportedProofs.Discv5SendMessage.Inputs
import Proofs.Discv5MsgFinishEthLibMessage
import Proofs.Discv5BucketARM64Memory

namespace Discv5.Reply

open SendMessage MsgFinish
open EthLib.Networking.Discv5 (Message)

/-- The payload is the concatenation of encoded fields, before the list prefix. -/
structure Request where
  kind : Word
  payload : List (BitVec 8)

structure Assembled (r : Request) (i : Input) : Prop where
  room : fits r.payload.length
  bytes : nativeBytes i.plaintext = body r.kind r.payload

variable {r : Request} {i : Input}

theorem native_size (b : ByteArray) : (nativeBytes b).length = b.size := by
  unfold nativeBytes
  rw [List.length_map,Array.length_toList]
  rfl

theorem Assembled.size (h : Assembled r i) : i.plaintext.size ≤ 1280 := by
  rw [← native_size,h.bytes,body,List.length_append,List.length_cons,Nat.add_comm _ 1]
  exact h.room.2

theorem Assembled.wellFormed (h : Assembled r i) :
    (Crypto.Reference.ByteList.mk 1304 24 i.plaintext).WellFormed :=
  ⟨Nat.le_refl 24,by change 24 % 8 = 0; decide,by change 24 ≤ 1304; decide,h.size⟩

theorem Assembled.ethlib (h : Assembled r i) (message : Message) (payload : ByteArray)
    (fields : EthLib.Serialization.Rlp.joinEncodings message.fields = .ok payload)
    (data : r.payload = nativeBytes payload) (kind : r.kind.truncate 8 = message.type.toBitVec) :
    message.encode.map nativeBytes = .ok (nativeBytes i.plaintext) := by
  have bound := h.room.1
  rw [data,native_size] at bound
  rw [ethlib_message_body message payload fields bound,h.bytes,data]
  simp only [body,kind,truncate_type]

end Discv5.Reply
