import ImportedProofs.Secp256k1Sign.WhoInclude
import ImportedProofs.Secp256k1Sign.WhoCompareRISCV64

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

structure RecordCopy (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .copyRecord
  back : u.reg 1 = s.pc + 390
  dst : u.reg 10 = (recordTarget i).base
  src : u.reg 11 = (i.layout.state + 192)
  len : u.reg 12 = recordLength i

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.copy_record {pt keys sig} (h : Sending s i j v)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (data : Comparing i pt keys sig v.mem)
    (ip : v.pc = s.pc + 370) (l : LinkLayout) :
    let z := copyRecordArgs.foldl (fun q op => op.step q) v
    let u := entryState l .copyRecord s.pc z
    z.pc = s.pc + 386 ∧ RecordCopy l s i j u ∧ u.mem = markedRecord i v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_record v
  have len := (data.state.record_data valid input).1
  rw [h.header] at a mem
  rw [h.state] at b c mem
  rw [len] at c
  dsimp only
  generalize copyRecordArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 386 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,_,_,p6⟩ := sender_regs l .copyRecord s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans a,p2.trans b,p3.trans c⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem RecordCopy.args (h : RecordCopy l s i j u) (view : RegistersAgree m u) :
    Copy.RISCV64.pointer m = (recordTarget i).base ∧ sourcePointer m = (i.layout.state + 192) ∧ count m = recordLength i ∧
    m.regs.get? .x2 = some (frameSP s) ∧ link m = s.pc + 390 := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have c : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have sp : m.regs.get? .x2 = some (u.reg 2) := reg_eq (view.gprs 2)
  have ret : m.regs.get? .x1 = some (u.reg 1) := reg_eq (view.gprs 1)
  simp only [Copy.RISCV64.pointer,sourcePointer,count,link,a,b,c,sp,ret,
    Option.getD_some,h.dst,h.src,h.len,h.stack,h.back,and_self]

theorem RecordCopy.same (a : RecordCopy l s i j u) (b : RecordCopy l t k j v)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SearchPublic i k)
    (length : recordSize i = recordSize k)
    (one : RegistersAgree m u) (two : RegistersAgree n v) : SamePublic m n := by
  obtain ⟨dst,len⟩ := pub.record length
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.args one
  obtain ⟨b1,b2,b3,b4,b5⟩ := b.args two
  exact ⟨by rw [a1,b1,dst],by rw [a2,b2,pub.state],by rw [a3,b3,len],by rw [a4,b4,sp],by rw [a5,b5,pc]⟩

theorem RecordCopy.leave {tr} (h : RecordCopy l s i j u)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyRecord) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyRecord) m n tr)
    : Sending s i j v ∧ v.pc = s.pc + 390 ∧
    Copied p.physical (ramView p m).read8 (ramView p n).read8
      (recordTarget i).base (i.layout.state + 192) (recordSize i) := by
  have abi := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry run
  have reg := abi.1.protectedRegisters
  obtain ⟨dst,src,len,stack,back⟩ := h.args start
  have moved := copy_effect entry run (n := recordSize i) (by rw [len]; rfl)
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
