import ImportedProofs.Secp256k1Sign.DatagramDecisionTrace

namespace Discv5.OnDatagram

/-- Public network envelope and branch on the address family. Sender bytes
    and the entire remaining node state may differ between invocations. -/
structure SamePacket (i j : Input) : Prop where
  node : i.node = j.node
  packet : i.packet = j.packet
  ipv4 : i.sender.family = 4 ↔ j.sender.family = 4

theorem SamePacket.public {i j : Input} (h : SamePacket i j) : Public i j := by
  refine ⟨h.ipv4,congrArg ByteArray.size h.packet,?_⟩
  rw [reference,reference,h.node,h.packet]
  cases PacketDecode.reference j.node j.packet <;> rfl

theorem Public.destination {i j : Input} {d e : Delivery}
    (h : Public i j) (left : reference i = some d) (right : reference j = some e) :
    d.destination = e.destination := by
  have flag := h.flag
  rw [left,right] at flag
  exact Option.some.inj flag

end Discv5.OnDatagram
