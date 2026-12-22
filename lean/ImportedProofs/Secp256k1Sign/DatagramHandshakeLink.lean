import ImportedProofs.Secp256k1Sign.DatagramAcceptance
import ImportedProofs.Secp256k1Sign.DatagramAuthFields
import ImportedProofs.Discv5OnHandshake.Visible

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open MessageDecrypt (unmask)

variable {i : Input} {d : Delivery} {id : NodeId} {sig key record : ByteArray}

def handshakeInput (i : Input) (d : Delivery) (id : NodeId) (record : ByteArray)
    (decoded : Vector UInt8 1064) (base : OnHandshake.Input) : OnHandshake.Input :=
  { base with
    packet := i.packet
    header := opening d.header
    sender := id
    recipient := i.node
    endpoint := Vector.ofFn fun k => UInt8.ofBitVec (d.sender k)
    decoded := decoded
    record := record }

def handshakeDecoded (yes : reference i = some d)
    (hs : d.header.authdata = .handshake id sig key record) (base : OnHandshake.Input)
    (decoded : Vector UInt8 1064)
    (sign : (decoded.toList.drop 96).take 64 = sig.data.toList)
    (eph : (decoded.toList.drop 160).take 33 = key.data.toList) :
    OnHandshake.Decoded (handshakeInput i d id record decoded base) := by
  have w := wire_of_decode (i := i) ((delivery i d).mp yes).1
  have fit : 16 ≤ i.packet.size := by have := w.range; omega
  have c : Clear d.header (plaintext i d.header) (unmask i.packet i.node fit) := ⟨w.unmasked fit⟩
  have fields := w.shape
  rw [hs,AuthShape] at fields
  obtain ⟨sender,signature,ephemeral,enr⟩ := w.fields hs
  refine ⟨fit,w.opened fit,(c.flag w).trans fields.1,sender,sign.trans signature,?_,enr⟩
  rw [← OnHandshake.ephemeral_slice]
  exact eph.trans ephemeral

theorem handshake_sender (yes : reference i = some d) (id : NodeId) (record : ByteArray)
    (decoded : Vector UInt8 1064) (base : OnHandshake.Input) (k : Fin 32) :
    (handshakeInput i d id record decoded base).endpoint[k].toBitVec = i.sender.canonical k := by
  simp [handshakeInput,((delivery i d).mp yes).2.1]

end Discv5.OnDatagram
