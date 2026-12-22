import ImportedProofs.Secp256k1Sign.WhoMark
import ImportedProofs.Secp256k1Sign.WhoSentRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (sourcePointer link count SamePublic)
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

structure NonceCopy (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .copyNonce
  back : u.reg 1 = s.pc + 484
  dst : u.reg 10 = (request i j + 112)
  src : u.reg 11 = i.layout.nonce.base
  len : u.reg 12 = 12

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.copy_nonce (h : Sending s i j v) (ip : v.pc = s.pc + 470) (l : LinkLayout) :
    let z := copyNonceArgs.foldl (fun q op => op.step q) v
    let u := entryState l .copyNonce s.pc z
    z.pc = s.pc + 480 ∧ NonceCopy l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_nonce v
  rw [h.slot] at a
  rw [h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at b
  dsimp only
  generalize copyNonceArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 480 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,_,_,p6⟩ := sender_regs l .copyNonce s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans a,p2.trans b,p3.trans c⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem NonceCopy.args (h : NonceCopy l s i j u) (view : RegistersAgree m u) :
    Copy.RISCV64.pointer m = (request i j + 112) ∧ sourcePointer m = i.layout.nonce.base ∧ count m = 12 ∧
    m.regs.get? .x2 = some (frameSP s) ∧ link m = s.pc + 484 := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have c : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have sp : m.regs.get? .x2 = some (u.reg 2) := reg_eq (view.gprs 2)
  have ret : m.regs.get? .x1 = some (u.reg 1) := reg_eq (view.gprs 1)
  simp only [Copy.RISCV64.pointer,sourcePointer,count,link,a,b,c,sp,ret,
    Option.getD_some,h.dst,h.src,h.len,h.stack,h.back,and_self]

theorem NonceCopy.same (a : NonceCopy l s i j u) (b : NonceCopy l t k j v)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SearchPublic i k)
    (one : RegistersAgree m u) (two : RegistersAgree n v) : SamePublic m n := by
  have dst : request i j = request k j := by
    unfold request RequestDispatch.record SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  have src : i.layout.nonce = k.layout.nonce := by
    unfold SendMessage.Layout.nonce SendMessage.Layout.atOffset
    rw [pub.context]
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.args one
  obtain ⟨b1,b2,b3,b4,b5⟩ := b.args two
  exact ⟨by rw [a1,b1,dst],by rw [a2,b2,src],by rw [a3,b3],by rw [a4,b4,sp],by rw [a5,b5,pc]⟩

theorem NonceCopy.leave {tr} (h : NonceCopy l s i j u)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyNonce) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyNonce) m n tr)
    : Sending s i j v ∧ v.pc = s.pc + 484 ∧
    Copied p.physical (ramView p m).read8 (ramView p n).read8
      (request i j + 112) i.layout.nonce.base 12 := by
  have abi := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry run
  have reg := abi.1.protectedRegisters
  obtain ⟨dst,src,len,stack,back⟩ := h.args start
  have moved := copy_effect entry run (n := 12) (by rw [len]; rfl)
  rw [dst,src] at moved
  have sp : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have s19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have t19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have s9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have t9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have s18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have t18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have s20 : m.regs.get? .x20 = some (u.reg 20) := reg_eq (start.gprs 20)
  have t20 : n.regs.get? .x20 = some (v.reg 20) := reg_eq (stop.gprs 20)
  have s26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have t26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  exact ⟨⟨Option.some.inj (sp.symm.trans (abi.2.1.trans stack)),
    (Option.some.inj (t9.symm.trans ((reg .x9 (by decide)).trans s9))).trans h.slot,
    (Option.some.inj (t18.symm.trans ((reg .x18 (by decide)).trans s18))).trans h.state,
    (Option.some.inj (t26.symm.trans ((reg .x26 (by decide)).trans s26))).trans h.work,
    (Option.some.inj (t19.symm.trans ((reg .x19 (by decide)).trans s19))).trans h.header,
    (Option.some.inj (t20.symm.trans ((reg .x20 (by decide)).trans s20))).trans h.chosen⟩,
    Option.some.inj (stop.pc.symm.trans (abi.2.2.trans (congrArg some back))),
    moved⟩

end Discv5.OnWhoareyou.RISCV64
