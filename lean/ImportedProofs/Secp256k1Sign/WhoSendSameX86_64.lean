import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoSentX86_64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairX86_64
import ImportedProofs.Secp256k1Sign.WhoSealedX86_64
import ImportedProofs.Secp256k1Sign.WhoPublishX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}

theorem SendCall.same (x : SendCall l s i idx.val u) (y : SendCall l t k idx.val v)
    (a : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire)
    (b : QueueArgs v (RequestDispatch.selectSlot k.layout idx) k.send other.wire)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some idx.val) (wk : waiting k = some idx.val)
    (left : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out)
    (right : PacketEncode.reference (packet k idx.val qt keys' sig') = .ok other)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SendPublic i k idx.val)
    :
    SendPacket.X86_64.SamePublic u v := by
  have work := x.ctx.trans (pub.message.search.context.trans y.ctx.symm)
  have addr := x.addr.trans ((congrArg (· + 72) pub.message.address).trans y.addr.symm)
  have size := a.packet.trans ((pub.wire_size vi vk wi wk left right).trans b.packet.symm)
  have buffer := a.buffer.trans ((congrArg (fun l => (RequestDispatch.selectSlot l idx).actions.base)
    pub.layout).trans b.buffer.symm)
  have capacity := a.capacity.trans (pub.capacity.trans b.capacity.symm)
  have used := a.used.trans (pub.used.trans b.used.symm)
  refine ⟨by rw [x.pc,y.pc,pc],by rw [x.stack,y.stack,sp],?_,addr,size,?_,
    ?_,buffer,capacity,used⟩
  · rw [SendPacket.X86_64.continuation,SendPacket.X86_64.continuation,x.back,y.back,pc]
  · rw [SendPacket.X86_64.packetBase,SendPacket.X86_64.packetBase,work]
  · rw [Action.X86_64.scratchField,Action.X86_64.scratchField,work]

end Discv5.OnWhoareyou.X86_64
