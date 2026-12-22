import ImportedProofs.Secp256k1Sign.WhoPayload
import ImportedProofs.Secp256k1Sign.WhoBodyRISCV64
import ImportedProofs.Secp256k1Sign.WhoEncodeRISCV64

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

structure EncodeCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .encode
  back : u.reg 1 = s.pc + 458
  head : u.reg 10 = (encoder i j).head
  dest : u.reg 11 = (encoder i j).dest
  key : u.reg 12 = (encoder i j).key
  msg : u.reg 13 = (encoder i j).message.base
  packet : u.reg 14 = (encoder i j).packet.base

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.encode (h : Sending s i j v) (ip : v.pc = s.pc + 398) (l : LinkLayout) :
    let z := encodeArgs.foldl (fun q op => op.step q) v
    let u := entryState l .encode s.pc z
    z.pc = s.pc + 454 ∧ EncodeCall l s i j u ∧ u.mem = initialise v.mem i.layout.output.base 1304 := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b,c,d,e⟩ := prepare_encode v
  rw [h.chosen,selected_key i j] at c
  rw [h.work] at mem d e
  rw [output_stores i] at mem
  dsimp only
  generalize encodeArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 454 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,p4,p5,p6⟩ := sender_regs l .encode s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans (a.trans h.header),p2.trans (b.trans h.slot),
    p3.trans c,p4.trans d,p5.trans e⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

end Discv5.OnWhoareyou.RISCV64
