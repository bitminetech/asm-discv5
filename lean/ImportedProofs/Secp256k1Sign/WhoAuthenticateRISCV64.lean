import ImportedProofs.Secp256k1Sign.WhoPreserve
import ImportedProofs.Secp256k1Sign.WhoContextRISCV64
import ImportedProofs.Secp256k1Sign.WhoSignRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.SendMessage (Within Changes)
open Discv5.IDSign.RISCV64 (Invocation)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s u v : CPU} {i : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure SigningCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (u : CPU) : Prop extends Active s i j u where
  pc : u.pc = target l s.pc .sign
  back : u.reg 1 = s.pc + 214
  header : u.reg 19 = i.layout.scratch.base + 1200
  args : Sign.Args i j pt u

private theorem sign_registers (l : LinkLayout) (base : Addr) (z : CPU) :
    let u := entryState l .sign base z
    u.reg 1 = z.pc + 4 ∧ u.mem = z.mem ∧ u.reg 2 = z.reg 2 ∧ u.reg 9 = z.reg 9 ∧
    u.reg 18 = z.reg 18 ∧ u.reg 21 = z.reg 21 ∧ u.reg 26 = z.reg 26 ∧
    u.reg 10 = z.reg 10 ∧ u.reg 11 = z.reg 11 ∧ u.reg 12 = z.reg 12 ∧
    u.reg 13 = z.reg 13 ∧ u.reg 14 = z.reg 14 ∧ u.reg 19 = z.reg 19 := by
  simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]

theorem Active.sign (h : Active s i j v) (ip : v.pc = s.pc + 186)
    (data : SignData i j pt v.mem) (l : LinkLayout) :
    let z := signArgs.foldl (fun q op => op.step q) v
    let u := entryState l .sign s.pc z
    z.pc = s.pc + 210 ∧ SigningCall l s i j pt u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,ch,a,b,c,d,e,f⟩ := prepare_sign v
  rw [h.work] at c e f
  dsimp only
  generalize signArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 210 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,p3,p4,p5,p6⟩ := sign_registers l s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    r.trans (ch.trans h.challenge),q.trans (work.trans h.work)⟩,rfl,?_,p6.trans f,
    ⟨p1.trans (a.trans h.state),p2.trans (b.trans h.challenge),p3.trans c,p4.trans (d.trans h.slot),
      p5.trans e,?_⟩⟩,keep.trans mem⟩
  · rw [back,pos,BitVec.add_assoc]; rfl
  · rw [keep,mem]; exact data

theorem SigningCall.leave {layout} {c : Invocation layout} {env x trace steps out}
    (h : SigningCall l s i j pt c.cpu) (run : c.Scheduled env x trace steps out v)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.RISCV64.stack c.cpu) i.layout.stack)
    (seen : ∀ q, held i q → c.layout.observed q) :
    Active s i j v ∧ v.reg 19 = i.layout.scratch.base + 1200 ∧
    Signed i pt c.cpu.mem v.mem (v.reg 10) ∧ Changes (held i) c.cpu.mem v.mem (signatureArea i).Contains ∧
    signedTest.step v = {v with pc := s.pc + if (IDSign.reference (signing i pt)).isOk then 218 else 510} := by
  have r := run.1.post.2.2.2
  have called := Sign.branch h.args run s.pc h.back
  have output : IDSign.RISCV64.output c.cpu = signatureArea i := by
    rw [IDSign.RISCV64.output,h.args.output]
    rfl
  refine ⟨⟨r.abi.stack.trans h.stack,(r.abi.saves (9,16) (by decide)).trans h.slot,
    (r.abi.saves (18,24) (by decide)).trans h.state,(r.abi.saves (21,48) (by decide)).trans h.challenge,
    (r.abi.saves (26,88) (by decide)).trans h.work⟩,(r.abi.saves (19,32) (by decide)).trans h.header,
    called.1,sign_frame valid sub ?_,called.2⟩
  intro p hp away off
  exact r.frame p (seen p hp) away (fun x => off (output ▸ x))

end Discv5.OnWhoareyou.RISCV64
