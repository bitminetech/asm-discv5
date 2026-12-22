import ImportedProofs.Secp256k1Sign.DatagramAcceptance
import ImportedProofs.Secp256k1Sign.DatagramAuthFields
import ImportedProofs.Discv5OnMessagePacket.Authentication

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open MessageDecrypt (unmask)

variable {i : Input} {d : Delivery} {id : NodeId}

/-- Retain the node tables and queue values. Packet, header, sender and
    endpoint come from the event and its successful decode. -/
def messageInput (i : Input) (d : Delivery) (id : NodeId) (base : OnMessagePacket.Input) :
    OnMessagePacket.Input :=
  { base with
    packet := i.packet
    header := opening d.header
    sender := id
    endpoint := i.sender.udp
    padding := fun _ => 0 }

def messageDecoded (yes : reference i = some d) (msg : d.header.authdata = .message id)
    (base : OnMessagePacket.Input) : OnMessagePacket.Decoded (messageInput i d id base) := by
  have w := wire_of_decode (i := i) ((delivery i d).mp yes).1
  have fit : 16 ≤ i.packet.size := by have := w.range; omega
  have c : Clear d.header (plaintext i d.header) (unmask i.packet i.node fit) := ⟨w.unmasked fit⟩
  have fields := w.shape
  rw [msg,AuthShape] at fields
  exact ⟨i.node,fit,w.opened fit,(c.flag w).trans fields.1,w.sender msg⟩

theorem message_sender (yes : reference i = some d) (valid : i.Valid)
    (port : i.sender.port.toNat < 65536) (id : NodeId) (base : OnMessagePacket.Input) :
    (messageInput i d id base).endpoint.wellFormed ∧
      (messageInput i d id base).address = d.sender :=
  ⟨i.sender.wellFormed,(Endpoint.typed valid.1 port).trans ((delivery i d).mp yes).2.1.symm⟩

end Discv5.OnDatagram
