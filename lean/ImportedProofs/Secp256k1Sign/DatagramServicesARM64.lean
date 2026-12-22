import ImportedProofs.Secp256k1Sign.DatagramHandlerTailARM64
import ImportedProofs.Secp256k1Sign.DatagramWhoFrameARM64

namespace Discv5

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout Word)
open OnDatagram (Buffers Delivered MessageLoan HandshakeLoan messageInput
  messageDecoded message_sender receivedHandshake)
open PacketEncode (SameBytes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {b : Buffers} {i : OnDatagram.Input} {d : OnDatagram.Delivery} {initial : Arm64.State}

namespace OnMessagePacket.ARM64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (initial : Arm64.State) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  base : OnMessagePacket.Input
  c : Driver l code out dir initial
  loan : MessageLoan b i d initial.mem l out dir id base
  arch : l.isa = .arm64
  off : c.offset = 24
  host : Host c (messageInput i d id base)
  grant : LocalGrants l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d initial) : OnMessagePacket.Input :=
  (messageInput i d g.id g.base)

theorem DatagramHost.entry (g : DatagramHost b i d initial)
    (data : OnDatagram.Delivered b i d initial.mem) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d initial) : d.destination = .message := by
  rw [OnDatagram.Delivery.destination,g.loan.msg]
  rfl

end OnMessagePacket.ARM64

namespace OnHandshake.ARM64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (initial : Arm64.State) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  sig : ByteArray
  key : ByteArray
  record : ByteArray
  base : OnHandshake.Input
  c : Driver l code out dir initial
  loan : HandshakeLoan b i d initial.mem l out id sig key record base
  arch : l.isa = .arm64
  off : c.offset = 24
  table : ∀ s q, AtChild initial.pc l q .add s →
      q.work = l.scratch.base → SameBytes initial.mem s.mem (routingInput l) →
      SameBytes initial.mem s.mem (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.ARM64.view s) base.table
  directory : let h := receivedHandshake b i d id record initial.mem base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed l h j src k initial s → DirectoryAt l out h k s.mem dir
  host : Host c (receivedHandshake b i d id record initial.mem base)
  grant : LocalGrants l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d initial) : OnHandshake.Input :=
  (receivedHandshake b i d g.id g.record initial.mem g.base)

theorem DatagramHost.entry (g : DatagramHost b i d initial)
    (data : OnDatagram.Delivered b i d initial.mem) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.table g.directory g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d initial) : d.destination = .handshake := by
  rw [OnDatagram.Delivery.destination,g.loan.tag]
  rfl

end OnHandshake.ARM64

namespace OnWhoareyou.ARM64

structure DatagramHost (b : Buffers) (d : OnDatagram.Delivery) (initial : Arm64.State) where
  params : Parameters
  a : Invocation params
  start : a.cpu = initial
  tag : ∃ nonce seq, d.header.authdata = .whoareyou nonce seq
  work : a.input.layout.scratch.base = b.scratch
  mem : a.input.mem = initial.mem

theorem DatagramHost.input (g : DatagramHost b d initial)
    (data : OnDatagram.Delivered b i d initial.mem) : OnDatagram.ChallengeInput d g.a.input := by
  obtain ⟨_,_,tag⟩ := g.tag
  exact (show OnDatagram.Delivered b i d g.a.input.mem by rw [g.mem]; exact data).challenge_input g.work tag

theorem DatagramHost.destination (g : DatagramHost b d initial) : d.destination = .whoareyou := by
  obtain ⟨_,_,tag⟩ := g.tag
  rw [OnDatagram.Delivery.destination,tag]
  rfl

end OnWhoareyou.ARM64

end Discv5
