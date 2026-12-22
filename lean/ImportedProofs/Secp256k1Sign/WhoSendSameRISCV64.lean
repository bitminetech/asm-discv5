import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoSentRISCV64
import ImportedProofs.Secp256k1Sign.WhoSealedRISCV64
import ImportedProofs.Secp256k1Sign.WhoPublishRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}

theorem SendCall.same (x : SendCall l s i idx.val u) (y : SendCall l t k idx.val v)
    (a : QueueArgs m p (RequestDispatch.selectSlot i.layout idx) i.send out.wire)
    (b : QueueArgs n p (RequestDispatch.selectSlot k.layout idx) k.send other.wire)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some idx.val) (wk : waiting k = some idx.val)
    (left : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out)
    (right : PacketEncode.reference (packet k idx.val qt keys' sig') = .ok other)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SendPublic i k idx.val)
    (one : RegistersAgree m u) (two : RegistersAgree n v) :
    SendPacket.RISCV64.SamePublic p p m n := by
  have work := x.ctx.trans (pub.message.search.context.trans y.ctx.symm)
  have addr := x.addr.trans ((congrArg (· + 72) pub.message.address).trans y.addr.symm)
  have size := a.packet.trans ((pub.wire_size vi vk wi wk left right).trans b.packet.symm)
  have buffer := a.buffer.trans ((congrArg (fun l => (RequestDispatch.selectSlot l idx).actions.base)
    pub.layout).trans b.buffer.symm)
  have capacity := a.capacity.trans (pub.capacity.trans b.capacity.symm)
  have used := a.used.trans (pub.used.trans b.used.symm)
  have sx : m.regs.get? .x2 = some (u.reg 2) := reg_eq (one.gprs 2)
  have sy : n.regs.get? .x2 = some (v.reg 2) := reg_eq (two.gprs 2)
  have rx : m.regs.get? .x1 = some (u.reg 1) := reg_eq (one.gprs 1)
  have ry : n.regs.get? .x1 = some (v.reg 1) := reg_eq (two.gprs 1)
  have ax : m.regs.get? .x10 = some (u.reg 10) := reg_eq (one.gprs 10)
  have ay : n.regs.get? .x10 = some (v.reg 10) := reg_eq (two.gprs 10)
  have bx : m.regs.get? .x11 = some (u.reg 11) := reg_eq (one.gprs 11)
  have by' : n.regs.get? .x11 = some (v.reg 11) := reg_eq (two.gprs 11)
  refine ⟨?_,?_,?_,?_,size,buffer,capacity,used⟩
  · simp only [Bucket.RISCV64.stackPointer,sx,sy,Option.getD_some,x.stack,y.stack,sp]
  · simp only [LogDistance.RISCV64.link,rx,ry,Option.getD_some,x.back,y.back,pc]
  · simp only [Action.RISCV64.argScratch,ax,ay,Option.getD_some,work]
  · simp only [SendPacket.RISCV64.targetPointer,bx,by',Option.getD_some,addr]

end Discv5.OnWhoareyou.RISCV64
