import ImportedProofs.Secp256k1Sign.DatagramHandlerTailRISCV64
import ImportedProofs.Secp256k1Sign.DatagramWhoFrameRISCV64

namespace Discv5

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout Word)
open OnDatagram (Buffers Delivered MessageLoan HandshakeLoan messageInput
  messageDecoded message_sender receivedHandshake)
open PacketEncode (SameBytes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {b : Buffers} {i : OnDatagram.Input} {d : OnDatagram.Delivery} {p : Bucket.RISCV64.Placement} {initial : LogDistance.RISCV64.Machine}

namespace OnMessagePacket.RISCV64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (p : Bucket.RISCV64.Placement) (initial : LogDistance.RISCV64.Machine) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  base : OnMessagePacket.Input
  linked : Hash.RISCV64.LinkedImage
  c : Driver p linked l code out dir initial
  loan : MessageLoan b i d (PacketEncode.RISCV64.ramView p initial) l out dir id base
  arch : l.isa = .riscv64
  off : c.offset = 24
  host : Host c (messageInput i d id base)
  grant : LocalGrants p (MessageDecrypt.RISCV64.callerAddress linked) l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d p initial) : OnMessagePacket.Input :=
  (messageInput i d g.id g.base)

theorem DatagramHost.entry (g : DatagramHost b i d p initial)
    (data : OnDatagram.Delivered b i d (PacketEncode.RISCV64.ramView p initial)) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d p initial) : d.destination = .message := by
  rw [OnDatagram.Delivery.destination,g.loan.msg]
  rfl

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (p : Bucket.RISCV64.Placement) (initial : LogDistance.RISCV64.Machine) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  sig : ByteArray
  key : ByteArray
  record : ByteArray
  base : OnHandshake.Input
  linked : Hash.RISCV64.LinkedImage
  c : Driver p linked l code out dir initial
  loan : HandshakeLoan b i d (PacketEncode.RISCV64.ramView p initial) l out id sig key record base
  arch : l.isa = .riscv64
  off : c.offset = 24
  table : ∀ s q, AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s →
      q.work = l.scratch.base → SameBytes (PacketEncode.RISCV64.ramView p initial) (PacketEncode.RISCV64.ramView p s) (routingInput l) →
      SameBytes (PacketEncode.RISCV64.ramView p initial) (PacketEncode.RISCV64.ramView p s) (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.RISCV64.tableView p s) base.table
  directory : let h := receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed p linked l h j src k initial s → DirectoryAt l out h k (PacketEncode.RISCV64.ramView p s) dir
  host : Host c (receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base)
  grant : LocalGrants p (MessageDecrypt.RISCV64.handshakeAddress linked) l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d p initial) : OnHandshake.Input :=
  (receivedHandshake b i d g.id g.record (PacketEncode.RISCV64.ramView p initial) g.base)

theorem DatagramHost.entry (g : DatagramHost b i d p initial)
    (data : OnDatagram.Delivered b i d (PacketEncode.RISCV64.ramView p initial)) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.table g.directory g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d p initial) : d.destination = .handshake := by
  rw [OnDatagram.Delivery.destination,g.loan.tag]
  rfl

end OnHandshake.RISCV64

namespace OnWhoareyou.RISCV64

structure DatagramHost (b : Buffers) (d : OnDatagram.Delivery) (p : Bucket.RISCV64.Placement) (initial : LogDistance.RISCV64.Machine) where
  params : Parameters
  a : Invocation params
  start : a.runtime.entered = initial
  tag : ∃ nonce seq, d.header.authdata = .whoareyou nonce seq
  work : a.input.layout.scratch.base = b.scratch
  mem : a.input.mem = (PacketEncode.RISCV64.ramView p initial)

theorem DatagramHost.input (g : DatagramHost b d p initial)
    (data : OnDatagram.Delivered b i d (PacketEncode.RISCV64.ramView p initial)) : OnDatagram.ChallengeInput d g.a.input := by
  obtain ⟨_,_,tag⟩ := g.tag
  exact (show OnDatagram.Delivered b i d g.a.input.mem by rw [g.mem]; exact data).challenge_input g.work tag

theorem DatagramHost.destination (g : DatagramHost b d p initial) : d.destination = .whoareyou := by
  obtain ⟨_,_,tag⟩ := g.tag
  rw [OnDatagram.Delivery.destination,tag]
  rfl

end OnWhoareyou.RISCV64

end Discv5
