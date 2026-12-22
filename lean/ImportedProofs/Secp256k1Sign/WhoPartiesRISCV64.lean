import ImportedProofs.Secp256k1Sign.WhoParties
import ImportedProofs.Secp256k1Sign.WhoDrewRISCV64
import ImportedProofs.Secp256k1Sign.WhoCopyRISCV64
import ImportedProofs.Secp256k1Sign.WhoPrepareRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (sourcePointer link count SamePublic)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private enter_regs from ImportedProofs.Secp256k1Sign.WhoScalarRISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2300000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}
  {m n : RegisterMachine} {p : Placement}

structure PartyCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (d : Party) (u : CPU) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc d.edge
  back : u.reg 1 = s.pc + BitVec.ofNat 64 (callOffset d.edge + 4)
  dst : u.reg 10 = (d.dst i).base
  src : u.reg 11 = d.src i j
  len : u.reg 12 = 32

theorem Active.enter_party (h : Active s i j u)
    (pos : u.pc = s.pc + BitVec.ofNat 64 (callOffset d.edge))
    (dst : u.reg 10 = (d.dst i).base) (src : u.reg 11 = d.src i j) (len : u.reg 12 = 32) :
    let v := entryState l d.edge s.pc u
    PartyCall l s i j d v ∧ v.mem = u.mem := by
  obtain ⟨back,mem,sp,x,y,z,w,a,b,c⟩ := enter_regs l s.pc d.edge u
  refine ⟨⟨⟨sp.trans h.stack,x.trans h.slot,y.trans h.state,z.trans h.challenge,
    w.trans h.work⟩,rfl,?_,a.trans dst,b.trans src,c.trans len⟩,mem⟩
  rw [back,pos,BitVec.add_assoc,BitVec.ofNat_add]
  rfl

theorem Active.local_id (h : Active s i j v) (pc : v.pc = s.pc + 110)
    (l : LinkLayout) :
    let z := copyLocalArgs.foldl (fun q op => op.step q) v
    let r := entryState l .copyLocal s.pc z
    z.pc = s.pc + 128 ∧ PartyCall l s i j .initiator r ∧ r.mem = v.mem := by
  obtain ⟨ip,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_local v
  dsimp only
  generalize copyLocalArgs.foldl (fun q op => op.step q) v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,work.trans h.work⟩
  rw [h.work] at a
  rw [h.state] at b
  have pos : z.pc = s.pc + 128 := by rw [ip,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .initiator) pos a b c
  exact ⟨pos,e.1,e.2.trans mem⟩

theorem Active.remote_id (h : Active s i j v) (pc : v.pc = s.pc + 132)
    (cursor : v.reg 10 = (localArea i).base + 32) (l : LinkLayout) :
    let z := copyRemoteArgs.foldl (fun q op => op.step q) v
    let r := entryState l .copyRemote s.pc z
    z.pc = s.pc + 138 ∧ PartyCall l s i j .recipient r ∧ r.mem = v.mem := by
  obtain ⟨ip,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_remote v
  dsimp only
  generalize copyRemoteArgs.foldl (fun q op => op.step q) v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,work.trans h.work⟩
  have dst : z.reg 10 = (remoteArea i).base := by
    rw [a,remote_offset i j]
    exact cursor
  have pos : z.pc = s.pc + 138 := by rw [ip,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .recipient) pos dst (b.trans h.slot) c
  exact ⟨pos,e.1,e.2.trans mem⟩

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem PartyCall.args (h : PartyCall l s i j d u) (view : RegistersAgree m u) :
    Copy.RISCV64.pointer m = (d.dst i).base ∧ sourcePointer m = d.src i j ∧ count m = 32 ∧
    m.regs.get? .x2 = some (frameSP s) ∧ link m = s.pc + BitVec.ofNat 64 (callOffset d.edge + 4) := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have c : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have sp : m.regs.get? .x2 = some (u.reg 2) := reg_eq (view.gprs 2)
  have ret : m.regs.get? .x1 = some (u.reg 1) := reg_eq (view.gprs 1)
  simp only [Copy.RISCV64.pointer,sourcePointer,count,link,a,b,c,sp,ret,
    Option.getD_some,h.dst,h.src,h.len,h.stack,h.back,and_self]

theorem PartyCall.same (a : PartyCall l s i j d u) (b : PartyCall l t k j d v)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SearchPublic i k)
    (one : RegistersAgree m u) (two : RegistersAgree n v) : SamePublic m n := by
  obtain ⟨dst,src⟩ := d.same pub j
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.args one
  obtain ⟨b1,b2,b3,b4,b5⟩ := b.args two
  exact ⟨by rw [a1,b1,dst],by rw [a2,b2,src],by rw [a3,b3],by rw [a4,b4,sp],by rw [a5,b5,pc]⟩

theorem PartyCall.leave {tr} (h : PartyCall l s i j d u) (a : Loan i j)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc d.edge) m)
    (run : Copy.RISCV64.Call (target l s.pc d.edge) m n tr)
    (unique : ∀ x, held i x → ∀ y, (d.dst i).Contains y → p.physical x = p.physical y → x = y) :
    Active s i j v ∧ v.pc = s.pc + BitVec.ofNat 64 (callOffset d.edge + 4) ∧
    v.reg 10 = (d.dst i).base + 32 ∧
    Move i (ramView p m) (ramView p n) (d.dst i) (d.src i j) := by
  have abi := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry run
  have reg := abi.1.protectedRegisters
  obtain ⟨dst,src,len,stack,back⟩ := h.args start
  have cursor := (_root_.RISCV64.discv5_copy.equal.reference _ _ _ _ _ entry run).2
  rw [dst,len] at cursor
  have moved := copy_effect entry run (n := 32) (by rw [len]; rfl)
  rw [dst,src,← Party.width i d] at moved
  have sp : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have next : n.regs.get? .x10 = some (v.reg 10) := reg_eq (stop.gprs 10)
  have s9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have t9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have s18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have t18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have s21 : m.regs.get? .x21 = some (u.reg 21) := reg_eq (start.gprs 21)
  have t21 : n.regs.get? .x21 = some (v.reg 21) := reg_eq (stop.gprs 21)
  have s26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have t26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  refine ⟨⟨Option.some.inj (sp.symm.trans (abi.2.1.trans stack)),
    (Option.some.inj (t9.symm.trans ((reg .x9 (by decide)).trans s9))).trans h.slot,
    (Option.some.inj (t18.symm.trans ((reg .x18 (by decide)).trans s18))).trans h.state,
    (Option.some.inj (t21.symm.trans ((reg .x21 (by decide)).trans s21))).trans h.challenge,
    (Option.some.inj (t26.symm.trans ((reg .x26 (by decide)).trans s26))).trans h.work⟩,
    Option.some.inj (stop.pc.symm.trans (abi.2.2.trans (congrArg some back))),
    Option.some.inj (next.symm.trans cursor),?_⟩
  exact Copied.move (physical := p.physical) moved (d.room a).1.1 unique

end Discv5.OnWhoareyou.RISCV64
