import ImportedProofs.Secp256k1Sign.WhoOffer
import ImportedProofs.Secp256k1Sign.WhoAuthenticateRISCV64
import ImportedProofs.Secp256k1Sign.WhoIdentityRISCV64
import ImportedProofs.Secp256k1Sign.WhoInstallRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (sourcePointer link count SamePublic)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)
open private sign_registers from ImportedProofs.Secp256k1Sign.WhoAuthenticateRISCV64
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

structure HeaderActive (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop extends Active s i j u where
  header : u.reg 19 = i.layout.header.base

structure PointCopy (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends HeaderActive s i j u where
  pc : u.pc = target l s.pc .copyPoint
  back : u.reg 1 = s.pc + 240
  dst : u.reg 10 = (outgoingPoint i).base
  src : u.reg 11 = (pointArea i).base
  len : u.reg 12 = 33

structure InstallEntry (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends HeaderActive s i j u where
  pc : u.pc = target l s.pc .install
  back : u.reg 1 = s.pc + 272
  ctx : u.reg 10 = i.layout.scratch.base
  id : u.reg 11 = request i j
  endpoint : u.reg 12 = request i j + 72
  write : u.reg 13 = i.layout.scratch.base + 13064
  read : u.reg 14 = i.layout.scratch.base + 13080

private theorem header_regs (l : LinkLayout) (e : Edge) (base : Addr) (z : CPU) :
    let u := entryState l e base z
    u.reg 1 = z.pc + 4 ∧ u.mem = z.mem ∧ u.reg 2 = z.reg 2 ∧ u.reg 9 = z.reg 9 ∧
    u.reg 18 = z.reg 18 ∧ u.reg 21 = z.reg 21 ∧ u.reg 26 = z.reg 26 ∧
    u.reg 10 = z.reg 10 ∧ u.reg 11 = z.reg 11 ∧ u.reg 12 = z.reg 12 ∧
    u.reg 13 = z.reg 13 ∧ u.reg 14 = z.reg 14 ∧ u.reg 19 = z.reg 19 := by
  simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]

theorem HeaderActive.copy_point (h : HeaderActive s i j v) (ip : v.pc = s.pc + 218) (l : LinkLayout) :
    let z := copyPointArgs.foldl (fun q op => op.step q) v
    let u := entryState l .copyPoint s.pc z
    z.pc = s.pc + 236 ∧ PointCopy l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,ch,header,a,b,c⟩ := prepare_copy_point v
  rw [h.header,outgoing_base] at a
  rw [h.work] at b
  dsimp only
  generalize copyPointArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 236 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,_,_,p6⟩ := header_regs l .copyPoint s.pc z
  refine ⟨pos,⟨⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    r.trans (ch.trans h.challenge),q.trans (work.trans h.work)⟩,p6.trans (header.trans h.header)⟩,
    rfl,?_,p1.trans a,p2.trans b,p3.trans c⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem HeaderActive.install (h : HeaderActive s i j v) (ip : v.pc = s.pc + 240) (l : LinkLayout) :
    let z := installArgs.foldl (fun q op => op.step q) v
    let u := entryState l .install s.pc z
    z.pc = s.pc + 268 ∧ InstallEntry l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,ch,header,a,b,c,d,e⟩ := prepare_install v
  rw [h.work] at a d e
  rw [h.slot] at b c
  dsimp only
  generalize installArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 268 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,p4,p5,p6⟩ := header_regs l .install s.pc z
  refine ⟨pos,⟨⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    r.trans (ch.trans h.challenge),q.trans (work.trans h.work)⟩,p6.trans (header.trans h.header)⟩,
    rfl,?_,p1.trans a,p2.trans b,p3.trans c,p4.trans d,p5.trans e⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem InstallEntry.args (h : InstallEntry l s i j u) (view : RegistersAgree m u) :
    PutArgs i j m := by
  have r10 : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have r11 : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have r12 : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have r13 : m.regs.get? .x13 = some (u.reg 13) := reg_eq (view.gprs 13)
  have r14 : m.regs.get? .x14 = some (u.reg 14) := reg_eq (view.gprs 14)
  exact ⟨r10.trans (congrArg some h.ctx),r11.trans (congrArg some h.id),
    r12.trans (congrArg some h.endpoint),r13.trans (congrArg some h.write),
    r14.trans (congrArg some h.read)⟩
theorem PointCopy.args (h : PointCopy l s i j u) (view : RegistersAgree m u) :
    Copy.RISCV64.pointer m = (outgoingPoint i).base ∧ sourcePointer m = (pointArea i).base ∧ count m = 33 ∧
    m.regs.get? .x2 = some (frameSP s) ∧ link m = s.pc + 240 := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have c : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have sp : m.regs.get? .x2 = some (u.reg 2) := reg_eq (view.gprs 2)
  have ret : m.regs.get? .x1 = some (u.reg 1) := reg_eq (view.gprs 1)
  simp only [Copy.RISCV64.pointer,sourcePointer,count,link,a,b,c,sp,ret,
    Option.getD_some,h.dst,h.src,h.len,h.stack,h.back,and_self]

theorem PointCopy.same (a : PointCopy l s i j u) (b : PointCopy l t k j v)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SearchPublic i k)
    (one : RegistersAgree m u) (two : RegistersAgree n v) : SamePublic m n := by
  have dst : outgoingPoint i = outgoingPoint k := by
    unfold outgoingPoint SendMessage.Layout.atOffset
    rw [pub.context]
  have src : pointArea i = pointArea k := by
    unfold pointArea SendMessage.Layout.atOffset
    rw [pub.context]
  obtain ⟨a1,a2,a3,a4,a5⟩ := a.args one
  obtain ⟨b1,b2,b3,b4,b5⟩ := b.args two
  exact ⟨by rw [a1,b1,dst],by rw [a2,b2,src],by rw [a3,b3],by rw [a4,b4,sp],by rw [a5,b5,pc]⟩

theorem PointCopy.leave {tr} (h : PointCopy l s i j u)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyPoint) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyPoint) m n tr)
    : HeaderActive s i j v ∧ v.pc = s.pc + 240 ∧
    Copied p.physical (ramView p m).read8 (ramView p n).read8
      (outgoingPoint i).base (pointArea i).base 33 := by
  have abi := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry run
  have reg := abi.1.protectedRegisters
  obtain ⟨dst,src,len,stack,back⟩ := h.args start
  have moved := copy_effect entry run (n := 33) (by rw [len]; rfl)
  rw [dst,src] at moved
  have sp : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have s19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have t19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have s9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have t9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have s18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have t18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have s21 : m.regs.get? .x21 = some (u.reg 21) := reg_eq (start.gprs 21)
  have t21 : n.regs.get? .x21 = some (v.reg 21) := reg_eq (stop.gprs 21)
  have s26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have t26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  exact ⟨⟨⟨Option.some.inj (sp.symm.trans (abi.2.1.trans stack)),
    (Option.some.inj (t9.symm.trans ((reg .x9 (by decide)).trans s9))).trans h.slot,
    (Option.some.inj (t18.symm.trans ((reg .x18 (by decide)).trans s18))).trans h.state,
    (Option.some.inj (t21.symm.trans ((reg .x21 (by decide)).trans s21))).trans h.challenge,
    (Option.some.inj (t26.symm.trans ((reg .x26 (by decide)).trans s26))).trans h.work⟩,
    (Option.some.inj (t19.symm.trans ((reg .x19 (by decide)).trans s19))).trans h.header⟩,
    Option.some.inj (stop.pc.symm.trans (abi.2.2.trans (congrArg some back))),
    moved⟩

def putEntry (l : LinkLayout) (s v : CPU) :=
  entryState l .install s.pc (installArgs.foldl (fun q op => op.step q) v)

theorem PointCopy.offer {pt k sig tr} {a : PartySpace} (valid : i.layout.Valid i.send) (input : i.Valid)
    (w : waiting i = some j) (h : PointCopy l s i j u)
    (cert : Certified i pt k sig u.mem)
    (view : VirtualState (translation p a.seen a.owned) m u)
    (visible : ∀ q, held i q → a.seen q)
    (unique : ∀ x, held i x → ∀ y, (outgoingPoint i).Contains y → p.physical x = p.physical y → x = y)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyPoint) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyPoint) m n tr) :
    let v := afterID p a u n
    Projected (translation p a.seen a.owned) p.ordinary m n u ∧
    InstallEntry l s i j (putEntry l s v) ∧ Offer i j pt k sig (putEntry l s v).mem := by
  have frame := copy_projection entry run view
  obtain ⟨active,pc,moved⟩ := h.leave view.regs frame.mapped.regs entry run
  obtain ⟨_,call,mem⟩ := active.install pc l
  refine ⟨frame,call,cert.offer valid input w (point_move valid moved unique
    (fun q hit => view.ram q (visible q hit)) ?_)⟩
  intro q hit
  exact (congrArg (fun t : Memory => t.read8 q) mem).trans (frame.mapped.ram q (visible q hit)).symm

end Discv5.OnWhoareyou.RISCV64
