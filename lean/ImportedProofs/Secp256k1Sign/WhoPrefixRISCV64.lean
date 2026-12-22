import ImportedProofs.Secp256k1Sign.WhoSenderRISCV64
import ImportedProofs.Secp256k1Sign.WhoLateRISCV64
import ImportedProofs.Secp256k1Sign.WhoIV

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

structure CounterCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .storeCounter
  back : u.reg 1 = s.pc + 324
  dst : u.reg 10 = i.layout.nonce.base
  value : u.reg 11 = 1
  len : u.reg 12 = 4

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.store_counter (h : Sending s i j v) (ip : v.pc = s.pc + 312) (l : LinkLayout) :
    let z := storeCounterArgs.foldl (fun q op => op.step q) v
    let u := entryState l .storeCounter s.pc z
    z.pc = s.pc + 320 ∧ CounterCall l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_store_counter v
  rw [h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at a
  dsimp only
  generalize storeCounterArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 320 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,_,_,p6⟩ := sender_regs l .storeCounter s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans a,p2.trans b,p3.trans c⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

end Discv5.OnWhoareyou.RISCV64
