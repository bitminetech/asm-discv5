import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoSentARM64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairARM64
import ImportedProofs.Secp256k1Sign.WhoSealedARM64
import ImportedProofs.Secp256k1Sign.WhoPublishARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}

theorem SendCall.same (x : SendCall l s i idx.val u) (y : SendCall l t k idx.val v)
    (a : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire)
    (b : QueueArgs v (RequestDispatch.selectSlot k.layout idx) k.send other.wire)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some idx.val) (wk : waiting k = some idx.val)
    (left : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out)
    (right : PacketEncode.reference (packet k idx.val qt keys' sig') = .ok other)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SendPublic i k idx.val)
    :
    SendPacket.ARM64.SamePublic u v := by
  have work := x.ctx.trans (pub.message.search.context.trans y.ctx.symm)
  have addr := x.addr.trans ((congrArg (· + 72) pub.message.address).trans y.addr.symm)
  have size := a.packet.trans ((pub.wire_size vi vk wi wk left right).trans b.packet.symm)
  have buffer := a.buffer.trans ((congrArg (fun l => (RequestDispatch.selectSlot l idx).actions.base)
    pub.layout).trans b.buffer.symm)
  have capacity := a.capacity.trans (pub.capacity.trans b.capacity.symm)
  have used := a.used.trans (pub.used.trans b.used.symm)
  refine ⟨by rw [x.pc,y.pc,pc],by rw [x.stack,y.stack,sp],?_,work,size,addr,
    ?_,buffer,capacity,used⟩
  · rw [SendPacket.ARM64.continuation,SendPacket.ARM64.continuation,x.back,y.back,pc]
  · rw [Action.ARM64.scratchField,Action.ARM64.scratchField,work]

end Discv5.OnWhoareyou.ARM64
