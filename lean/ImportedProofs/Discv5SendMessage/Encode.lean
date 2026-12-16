import ImportedProofs.Discv5SendMessage.Draw
import ImportedProofs.Discv5PacketEncode.Calls

namespace Discv5.SendMessage

open PacketEncode (authdata totalLength prepare resultBytes clear)
open EthLibPacket.Networking.Discv5 (Authdata)

variable (i : Input) (m : Material)

theorem message_auth : authdata (packet i m) = .ok (.message i.localId) := rfl

theorem message_length :
    totalLength (packet i m) (.message i.localId) = 87 + m.message.size := by
  change 39 + 32 + (m.message.size + 16) = _
  omega

theorem prepare_message (fit : m.message.size ≤ 1193) :
    prepare (packet i m) = .ok (.message i.localId) := by
  have cap : (packet i m).capacity = 1304 := rfl
  have limit : ¬ 1280 < 87 + m.message.size := by omega
  have room : ¬ 1304 < 24 + (87 + m.message.size) := by omega
  simp [prepare,message_auth,message_length,cap,limit,room,bind,Except.bind,pure,Except.pure]

theorem oversize (large : 1193 < m.message.size) :
    PacketEncode.reference (packet i m) = .error .invalidPacket := by
  apply PacketEncode.failure
  have limit : 1280 < 87 + m.message.size := by omega
  simp [prepare,message_auth,message_length,limit,bind,Except.bind]

def wire := resultBytes (packet i m) (.message i.localId)

theorem encoded (fit : m.message.size ≤ 1193) :
    PacketEncode.reference (packet i m) =
      .ok ⟨clear (packet i m) (.message i.localId),wire i m⟩ ∧
    (wire i m).size = 87 + m.message.size := by
  obtain ⟨bytes,size,_⟩ := PacketEncode.native_reference (prepare_message i m fit)
  exact ⟨bytes,size.trans (message_length i m)⟩

theorem probe_packet :
    prepare (packet i (probe i)) = .ok (.message i.localId) ∧
    (wire i (probe i)).size = 91 := by
  have fit : (probe i).message.size ≤ 1193 := by rw [probe_size]; decide
  exact ⟨prepare_message i _ fit,by rw [(encoded i _ fit).2,probe_size]⟩

theorem not_queued (large : 1193 < (material i).message.size) :
    (reference i).send = none := by
  change enqueue i (PacketEncode.reference (packet i (material i))) = none
  rw [oversize i _ large]
  rfl

theorem queue_result (fit : (material i).message.size ≤ 1193) :
    (reference i).send = SendPacket.reference i.capacity i.used i.destination i.padding
      (wire i (material i)) := by
  change enqueue i (PacketEncode.reference (packet i (material i))) = _
  rw [(encoded i _ fit).1]
  rfl

end Discv5.SendMessage
