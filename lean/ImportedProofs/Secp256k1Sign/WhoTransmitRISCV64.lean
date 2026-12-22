import ImportedProofs.Secp256k1Sign.WhoTransmit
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

structure SendCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .send
  back : u.reg 1 = s.pc + 470
  ctx : u.reg 10 = i.layout.scratch.base
  addr : u.reg 11 = request i j + 72

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.send (h : Sending s i j v) (ip : v.pc = s.pc + 460) (l : LinkLayout) :
    let z := sendArgs.foldl (fun q op => op.step q) v
    let u := entryState l .send s.pc z
    z.pc = s.pc + 466 ∧ SendCall l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_send v
  dsimp only
  generalize sendArgs.foldl (fun q op => op.step q) v = z at *
  rw [h.slot] at b
  have pos : z.pc = s.pc + 466 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,_,_,_,p6⟩ := sender_regs l .send s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans (a.trans h.work),p2.trans (b)⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem SendCall.arguments {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {idx : Fin 32} (h : SendCall l s i idx.val u)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some idx.val)
    (actions : PacketEncode.SameBytes i.mem (ramView p m) i.layout.actions)
    (regs : RegistersAgree m u)
    (built : Sealed i keys out (ramView p m)) :
    QueueArgs m p (RequestDispatch.selectSlot i.layout idx) i.send out.wire := by
  have dst : request i idx.val + 72 = (RequestDispatch.selectSlot i.layout idx).endpoint.base :=
    (RequestDispatch.record_endpoint (l := RequestDispatch.selectSlot i.layout idx) (j := idx) rfl).symm
  have q := built.queue valid input w actions
  have payload : Outbound (ramView p m) (RequestDispatch.selectSlot i.layout idx) out.wire :=
    ⟨built.packet.limit,built.packet.output⟩
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (regs.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (regs.gprs 11)
  refine queue_args (RequestDispatch.selected_valid valid idx) input.core.udp q payload ?_ ?_
  · simp only [Action.RISCV64.argScratch,a,Option.getD_some]; exact h.ctx
  · simp only [SendPacket.RISCV64.targetPointer,b,Option.getD_some]; exact h.addr.trans dst

end Discv5.OnWhoareyou.RISCV64
