import ImportedProofs.Secp256k1Sign.DatagramArrivalRISCV64

namespace Discv5

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout Word)
open OnDatagram (Buffers Delivered MessageLoan HandshakeLoan messageInput
  messageDecoded message_sender receivedHandshake)
open PacketEncode (SameBytes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {b : Buffers} {i : OnDatagram.Input} {d : OnDatagram.Delivery} {id : NodeId}
  {l : Layout} {code : Word → Prop} {out : SendMessage.Input} {dir : HandleMessage.Directory}
  {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage}
  {initial : LogDistance.RISCV64.Machine}

variable {addr : OnDatagram.RISCV64.LinkLayout} {ip sp : Word}

namespace OnMessagePacket.RISCV64

theorem serve_datagram {base : OnMessagePacket.Input}
    (c : Driver p linked l code out dir initial)
    (a : OnDatagram.RISCV64.Entered addr ip sp b i d p initial)
    (loan : MessageLoan b i d (PacketEncode.RISCV64.ramView p initial) l out dir id base)
    (arch : l.isa = .riscv64) (off : c.offset = 24)
    (host : Host c (messageInput i d id base)) (grant : LocalGrants p (MessageDecrypt.RISCV64.callerAddress linked) l initial) :
    d.destination = .message ∧
    ∃ es v, DatagramCall c (messageInput i d id base) es v ∧
      v.regs.get? .PC = some (OnDatagram.RISCV64.resume ip .message) ∧ v.regs.get? .x2 = some sp := by
  have dest : d.destination = .message := by rw [OnDatagram.Delivery.destination,loan.msg]; rfl
  have entry := datagram_entry c a.data loan arch off host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

theorem serve_datagram {base : OnHandshake.Input} {sig key record : ByteArray}
    (c : Driver p linked l code out dir initial)
    (a : OnDatagram.RISCV64.Entered addr ip sp b i d p initial)
    (loan : HandshakeLoan b i d (PacketEncode.RISCV64.ramView p initial) l out id sig key record base)
    (arch : l.isa = .riscv64) (off : c.offset = 24)
    (table : ∀ s q, AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s →
      q.work = l.scratch.base → SameBytes (PacketEncode.RISCV64.ramView p initial) (PacketEncode.RISCV64.ramView p s) (routingInput l) →
      SameBytes (PacketEncode.RISCV64.ramView p initial) (PacketEncode.RISCV64.ramView p s) (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.RISCV64.tableView p s) base.table)
    (directory : let h := receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed p linked l h j src k initial s → DirectoryAt l out h k (PacketEncode.RISCV64.ramView p s) dir)
    (host : Host c (receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base))
    (grant : LocalGrants p (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) :
    d.destination = .handshake ∧
    ∃ es v, DatagramCall c (receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base) es v ∧
      v.regs.get? .PC = some (OnDatagram.RISCV64.resume ip .handshake) ∧ v.regs.get? .x2 = some sp := by
  have dest : d.destination = .handshake := by rw [OnDatagram.Delivery.destination,loan.tag]; rfl
  have entry := datagram_entry c a.data loan arch off table directory host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnHandshake.RISCV64

end Discv5
