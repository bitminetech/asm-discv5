import ImportedProofs.Secp256k1Sign.DatagramArrivalARM64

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
  {initial : Arm64.State}

variable {addr : OnDatagram.ARM64.LinkLayout} {ip sp : Word}

namespace OnMessagePacket.ARM64

theorem serve_datagram {base : OnMessagePacket.Input}
    (c : Driver l code out dir initial)
    (a : OnDatagram.ARM64.Entered addr ip sp b i d initial)
    (loan : MessageLoan b i d initial.mem l out dir id base)
    (arch : l.isa = .arm64) (off : c.offset = 24)
    (host : Host c (messageInput i d id base)) (grant : LocalGrants l initial) :
    d.destination = .message ∧
    ∃ es v, DatagramCall c (messageInput i d id base) es v ∧
      v.pc = OnDatagram.ARM64.resume ip .message ∧ v.sp = sp ∧
      OnDatagram.ARM64.rejoin addr .message v = {v with pc := ip+216} := by
  have dest : d.destination = .message := by rw [OnDatagram.Delivery.destination,loan.msg]; rfl
  have entry := datagram_entry c a.data loan arch off host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnMessagePacket.ARM64

namespace OnHandshake.ARM64

theorem serve_datagram {base : OnHandshake.Input} {sig key record : ByteArray}
    (c : Driver l code out dir initial)
    (a : OnDatagram.ARM64.Entered addr ip sp b i d initial)
    (loan : HandshakeLoan b i d initial.mem l out id sig key record base)
    (arch : l.isa = .arm64) (off : c.offset = 24)
    (table : ∀ s q, AtChild initial.pc l q .add s →
      q.work = l.scratch.base → SameBytes initial.mem s.mem (routingInput l) →
      SameBytes initial.mem s.mem (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.ARM64.view s) base.table)
    (directory : let h := receivedHandshake b i d id record initial.mem base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed l h j src k initial s → DirectoryAt l out h k s.mem dir)
    (host : Host c (receivedHandshake b i d id record initial.mem base))
    (grant : LocalGrants l initial) :
    d.destination = .handshake ∧
    ∃ es v, DatagramCall c (receivedHandshake b i d id record initial.mem base) es v ∧
      v.pc = OnDatagram.ARM64.resume ip .handshake ∧ v.sp = sp ∧
      OnDatagram.ARM64.rejoin addr .handshake v = {v with pc := ip+216} := by
  have dest : d.destination = .handshake := by rw [OnDatagram.Delivery.destination,loan.tag]; rfl
  have entry := datagram_entry c a.data loan arch off table directory host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnHandshake.ARM64

end Discv5
