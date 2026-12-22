import ImportedProofs.Secp256k1Sign.DatagramClients
import ImportedProofs.Discv5OnMessagePacket.X86_64LocalSafety
import ImportedProofs.Discv5OnHandshake.X86_64LocalSafety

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

namespace OnMessagePacket.X86_64

theorem datagram_entry {base : OnMessagePacket.Input}
    (c : Driver auth l code out dir initial)
    (data : Delivered b i d (Crypto.X86_64.byteView initial.mem))
    (loan : MessageLoan b i d (Crypto.X86_64.byteView initial.mem) l out dir id base)
    (arch : l.isa = .x86_64) (off : c.offset = 24)
    (host : Host c (messageInput i d id base)) (grant : LocalGrants auth l initial) :
    Entry c (messageInput i d id base) := by
  refine ⟨⟨loan.layout,arch,loan.origin,loan.peer,
    (message_sender data.selected loan.valid id base).1,loan.clock,loan.capacity,loan.used,
    ⟨messageDecoded data.selected loan.msg base⟩,?_,
    data.ingress loan.valid loan.msg loan.work loan.origin loan.peer loan.reply loan.clock loan.storage
      loan.pending,loan.directory,host⟩,grant⟩
  rw [off]
  exact data.encrypted loan.valid loan.work id loan.keys

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

theorem datagram_entry {base : OnHandshake.Input} {sig key record : ByteArray}
    (c : Driver auth l code out dir initial)
    (data : Delivered b i d (Crypto.X86_64.byteView initial.mem))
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
    (grant : LocalGrants auth l initial) :
    Entry c (receivedHandshake b i d id record (Crypto.X86_64.byteView initial.mem) base) := by
  refine ⟨⟨loan.layout,arch,loan.origin,⟨data.header.handshake data.selected loan.tag base⟩,
    ?_,loan.ipv4,loan.ipv6,table,directory,host⟩,grant⟩
  rw [off]
  exact data.handshakeIngress loan.valid loan.tag loan.work loan.origin loan.peer loan.dest
    loan.pad loan.localId loan.reply loan.clock loan.storage

end OnHandshake.X86_64

end Discv5
