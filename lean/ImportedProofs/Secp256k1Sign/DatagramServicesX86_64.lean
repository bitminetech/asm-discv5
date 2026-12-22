import ImportedProofs.Secp256k1Sign.DatagramHandlerTailX86_64
import ImportedProofs.Secp256k1Sign.DatagramWhoFrameX86_64

namespace Discv5

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout Word)
open OnDatagram (Buffers Delivered MessageLoan HandshakeLoan messageInput
  messageDecoded message_sender receivedHandshake)
open PacketEncode (SameBytes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {b : Buffers} {i : OnDatagram.Input} {d : OnDatagram.Delivery} {initial : X86.Cpu}

namespace OnMessagePacket.X86_64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (initial : X86.Cpu) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  base : OnMessagePacket.Input
  auth : MsgFinish.X86_64.Authority
  c : Driver auth l code out dir initial
  loan : MessageLoan b i d (Crypto.X86_64.byteView initial.mem) l out dir id base
  arch : l.isa = .x86_64
  off : c.offset = 24
  host : Host c (messageInput i d id base)
  grant : LocalGrants auth l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d initial) : OnMessagePacket.Input :=
  (messageInput i d g.id g.base)

theorem DatagramHost.entry (g : DatagramHost b i d initial)
    (data : OnDatagram.Delivered b i d (Crypto.X86_64.byteView initial.mem)) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d initial) : d.destination = .message := by
  rw [OnDatagram.Delivery.destination,g.loan.msg]
  rfl

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

structure DatagramHost (b : Buffers) (i : OnDatagram.Input) (d : OnDatagram.Delivery) (initial : X86.Cpu) where
  l : Layout
  code : Word → Prop
  out : SendMessage.Input
  dir : HandleMessage.Directory
  id : NodeId
  sig : ByteArray
  key : ByteArray
  record : ByteArray
  base : OnHandshake.Input
  auth : MsgFinish.X86_64.Authority
  c : Driver auth l code out dir initial
  loan : HandshakeLoan b i d (Crypto.X86_64.byteView initial.mem) l out id sig key record base
  arch : l.isa = .x86_64
  off : c.offset = 24
  table : ∀ s q, AtChild initial.rip l q .add s →
      q.work = l.scratch.base → SameBytes (Crypto.X86_64.byteView initial.mem) (Crypto.X86_64.byteView s.mem) (routingInput l) →
      SameBytes (Crypto.X86_64.byteView initial.mem) (Crypto.X86_64.byteView s.mem) (packetPrefix l) →
      OnAddNode.TableSame (NodeAdd.X86_64.view s) base.table
  directory : let h := receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base
      ∀ j src k s, Accepted h j src k (plaintext h k) →
        Routed l h j src k initial s → DirectoryAt l out h k (Crypto.X86_64.byteView s.mem) dir
  host : Host c (receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base)
  grant : LocalGrants auth l initial

noncomputable def DatagramHost.input (g : DatagramHost b i d initial) : OnHandshake.Input :=
  (receivedHandshake b i d g.id g.record (Crypto.X86_64.byteView initial.mem) g.base)

theorem DatagramHost.entry (g : DatagramHost b i d initial)
    (data : OnDatagram.Delivered b i d (Crypto.X86_64.byteView initial.mem)) : Entry g.c g.input :=
  datagram_entry g.c data g.loan g.arch g.off g.table g.directory g.host g.grant

theorem DatagramHost.destination (g : DatagramHost b i d initial) : d.destination = .handshake := by
  rw [OnDatagram.Delivery.destination,g.loan.tag]
  rfl

end OnHandshake.X86_64

namespace OnWhoareyou.X86_64

structure DatagramHost (b : Buffers) (d : OnDatagram.Delivery) (initial : X86.Cpu) where
  params : Parameters
  a : Invocation params
  start : a.cpu = initial
  tag : ∃ nonce seq, d.header.authdata = .whoareyou nonce seq
  work : a.input.layout.scratch.base = b.scratch
  mem : a.input.mem = (Crypto.X86_64.byteView initial.mem)

theorem DatagramHost.input (g : DatagramHost b d initial)
    (data : OnDatagram.Delivered b i d (Crypto.X86_64.byteView initial.mem)) : OnDatagram.ChallengeInput d g.a.input := by
  obtain ⟨_,_,tag⟩ := g.tag
  exact (show OnDatagram.Delivered b i d g.a.input.mem by rw [g.mem]; exact data).challenge_input g.work tag

theorem DatagramHost.destination (g : DatagramHost b d initial) : d.destination = .whoareyou := by
  obtain ⟨_,_,tag⟩ := g.tag
  rw [OnDatagram.Delivery.destination,tag]
  rfl

end OnWhoareyou.X86_64

end Discv5
