import ImportedProofs.Secp256k1Sign.DatagramArrivalX86_64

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
  {auth : MsgFinish.X86_64.Authority} {initial : X86.Cpu}

variable {addr : OnDatagram.X86_64.LinkLayout} {ip sp : Word}

namespace OnMessagePacket.X86_64

theorem serve_datagram {base : OnMessagePacket.Input}
    (c : Driver auth l code out dir initial)
    (a : OnDatagram.X86_64.Entered addr ip sp b i d initial)
    (loan : MessageLoan b i d (Crypto.X86_64.byteView initial.mem) l out dir id base)
    (arch : l.isa = .x86_64) (off : c.offset = 24)
    (host : Host c (messageInput i d id base)) (grant : LocalGrants auth l initial)
    (exit : X86.canonical (ip+208) = true) :
    d.destination = .message ∧
    ∃ es v, DatagramCall c (messageInput i d id base) es v ∧
      v.rip = OnDatagram.X86_64.resume ip .message ∧ v.regs.rsp = sp ∧
      OnDatagram.X86_64.rejoin addr .message v = {v with rip := ip+208} := by
  have dest : d.destination = .message := by rw [OnDatagram.Delivery.destination,loan.msg]; rfl
  have entry := datagram_entry c a.data loan arch off host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned exit
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

theorem serve_datagram {base : OnHandshake.Input} {sig key record : ByteArray}
    (c : Driver auth l code out dir initial)
    (a : OnDatagram.X86_64.Entered addr ip sp b i d initial)
    (loan : HandshakeLoan b i d (Crypto.X86_64.byteView initial.mem) l out id sig key record base)
    (arch : l.isa = .x86_64) (off : c.offset = 24)
    (table : ∀ s q, AtChild initial.rip l q .add s →
      q.work = l.scratch.base → SameBytes (Crypto.X86_64.byteView initial.mem) (Crypto.X86_64.byteView s.mem) (routingInput l) →
      SameBytes (Crypto.X86_64.byteView initial.mem) (Crypto.X86_64.byteView s.mem) (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.X86_64.view s) base.table)
    (directory : let h := receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed l h j src k initial s → DirectoryAt l out h k (Crypto.X86_64.byteView s.mem) dir)
    (host : Host c (receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base))
    (grant : LocalGrants auth l initial)
    (exit : X86.canonical (ip+208) = true) :
    d.destination = .handshake ∧
    ∃ es v, DatagramCall c (receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base) es v ∧
      v.rip = OnDatagram.X86_64.resume ip .handshake ∧ v.regs.rsp = sp ∧
      OnDatagram.X86_64.rejoin addr .handshake v = {v with rip := ip+208} := by
  have dest : d.destination = .handshake := by rw [OnDatagram.Delivery.destination,loan.tag]; rfl
  have entry := datagram_entry c a.data loan arch off table directory host grant
  obtain ⟨es,v,h⟩ := entry.datagram
  have post := a.returned h.returned exit
  rw [dest] at post
  exact ⟨dest,es,v,h,post⟩

end OnHandshake.X86_64

end Discv5
