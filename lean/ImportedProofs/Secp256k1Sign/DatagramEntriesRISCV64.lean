import ImportedProofs.Secp256k1Sign.DatagramClients
import ImportedProofs.Discv5OnMessagePacket.RISCV64LocalSafety
import ImportedProofs.Discv5OnHandshake.RISCV64LocalSafety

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

namespace OnMessagePacket.RISCV64

theorem datagram_entry {base : OnMessagePacket.Input}
    (c : Driver p linked l code out dir initial)
    (data : Delivered b i d (PacketEncode.RISCV64.ramView p initial))
    (loan : MessageLoan b i d (PacketEncode.RISCV64.ramView p initial) l out dir id base)
    (arch : l.isa = .riscv64) (off : c.offset = 24)
    (host : Host c (messageInput i d id base)) (grant : LocalGrants p (MessageDecrypt.RISCV64.callerAddress linked) l initial) :
    Entry c (messageInput i d id base) := by
  refine ⟨⟨loan.layout,arch,loan.origin,loan.peer,
    (message_sender data.selected loan.valid id base).1,loan.clock,loan.capacity,loan.used,
    ⟨messageDecoded data.selected loan.msg base⟩,?_,
    data.ingress loan.valid loan.msg loan.work loan.origin loan.peer loan.reply loan.clock loan.storage
      loan.pending,loan.directory,host⟩,grant⟩
  rw [off]
  exact data.encrypted loan.valid loan.work id loan.keys

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

theorem datagram_entry {base : OnHandshake.Input} {sig key record : ByteArray}
    (c : Driver p linked l code out dir initial)
    (data : Delivered b i d (PacketEncode.RISCV64.ramView p initial))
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
    Entry c (receivedHandshake b i d id record (PacketEncode.RISCV64.ramView p initial) base) := by
  refine ⟨⟨loan.layout,arch,loan.origin,⟨data.header.handshake data.selected loan.tag base⟩,
    ?_,loan.ipv4,loan.ipv6,table,directory,host⟩,grant⟩
  rw [off]
  exact data.handshakeIngress loan.valid loan.tag loan.work loan.origin loan.peer loan.dest
    loan.pad loan.localId loan.reply loan.clock loan.storage

end OnHandshake.RISCV64

end Discv5
