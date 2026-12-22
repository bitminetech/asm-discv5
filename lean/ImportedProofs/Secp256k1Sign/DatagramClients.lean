import ImportedProofs.Secp256k1Sign.DatagramHandshakeData
import ImportedProofs.Discv5OnMessagePacket.Arrival

namespace Discv5.OnDatagram

open Arm64 (Memory)
open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout)
open OnMessagePacket (PeerTable Pending DirectoryAt keyArea)

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-- The caller supplies its node state and queue. The decoder supplies the
    packet, sender, sender address, header and empty plaintext descriptor. -/
structure MessageLoan (b : Buffers) (i : Input) (d : Delivery) (m : Memory) (l : Layout)
    (out : SendMessage.Input) (dir : HandleMessage.Directory) (id : NodeId)
    (base : OnMessagePacket.Input) : Prop where
  valid : i.Valid
  msg : d.header.authdata = .message id
  work : l.scratch.base = b.scratch
  state : l.state = b.state
  layout : l.Valid out
  origin : l.origin = .reply
  peer : PeerTable (messageInput i d id base) out
  reply : ReplyState l out m
  clock : out.now = base.now
  capacity : out.capacity = base.capacity
  used : out.used = base.used
  storage : MessageState l base m
  pending : Pending l (messageInput i d id base) m
  keys : ∀ k < 256, ∀ j : Fin 16, m.read8 ((keyArea l k).base + BitVec.ofNat 64 j.val) =
    (base.readKey k)[j].toBitVec
  directory : DirectoryAt l out dir m (messageInput i d id base)

structure HandshakeLoan (b : Buffers) (i : Input) (d : Delivery) (m : Memory) (l : Layout)
    (out : SendMessage.Input) (id : NodeId) (sig key record : ByteArray)
    (base : OnHandshake.Input) : Prop where
  valid : i.Valid
  tag : d.header.authdata = .handshake id sig key record
  work : l.scratch.base = b.scratch
  state : l.state = b.state
  layout : l.Valid out
  origin : l.origin = .reply
  peer : out.peer = id
  dest : out.destination = i.sender.destination
  pad : out.padding = fun _ => 0
  localId : out.localId = i.node
  reply : ReplyState l out m
  clock : out.now = base.now
  storage : HandshakeState l base m
  ipv4 : base.table.policy.ipv4Prefix.toNat ≤ 32
  ipv6 : base.table.policy.ipv6Prefix.toNat ≤ 128

end Discv5.OnDatagram
