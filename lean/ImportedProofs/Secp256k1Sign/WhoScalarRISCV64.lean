import ImportedProofs.Secp256k1Sign.WhoKeyRISCV64
import ImportedProofs.Secp256k1Sign.WhoKeyBytes
import ImportedProofs.Secp256k1Sign.WhoGateRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (PublicEntry CallIn)

set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}

structure Active (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop where
  stack : u.reg 2 = frameSP s
  slot : u.reg 9 = request i j
  state : u.reg 18 = i.layout.state
  challenge : u.reg 21 = i.layout.scratch.base + 688
  work : u.reg 26 = i.layout.scratch.base

structure DrawKey (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc .drawKey
  back : u.reg 1 = s.pc + 82
  source : u.reg 10 = i.layout.state
  dest : u.reg 11 = (Sample.key.region i).base
  len : (u.reg 12).toNat = Sample.key.size

private theorem enter_regs (l : LinkLayout) (base : Addr) (e : Edge) (u : CPU) :
    let t := entryState l e base u
    t.reg 1 = u.pc + 4 ∧ t.mem = u.mem ∧
    t.reg 2 = u.reg 2 ∧ t.reg 9 = u.reg 9 ∧ t.reg 18 = u.reg 18 ∧ t.reg 21 = u.reg 21 ∧
    t.reg 26 = u.reg 26 ∧ t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 ∧ t.reg 12 = u.reg 12 := by
  simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]

theorem Gate.draw (h : Gate s i v) (w : waiting i = some j) (l : LinkLayout) :
    let z := prepareDraw v .key
    let u := entryState l .drawKey s.pc z
    z.pc = s.pc + 78 ∧ DrawKey l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,ch,a,b,c⟩ := draw_key v
  obtain ⟨link,keep,r,x,y,d,q,src,dst,len⟩ := enter_regs l s.pc .drawKey (prepareDraw v .key)
  have pos : (prepareDraw v .key).pc = s.pc + 78 := by
    rw [pc,h.pc,w,BitVec.add_assoc]
    rfl
  rw [h.work,h.pointer] at state
  rw [h.work] at ch work b
  refine ⟨pos,⟨⟨r.trans (sp.trans h.sp),x.trans (slot.trans (h.slot j w)),y.trans state,
    d.trans ch,q.trans work⟩,rfl,?_,src.trans (a.trans state),dst.trans b,?_⟩,keep.trans mem⟩
  · rw [link,pos,BitVec.add_assoc]
    rfl
  · rw [len,c]
    rfl

structure PointCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc .publicKey
  back : u.reg 1 = s.pc + 106
  secret : u.reg 10 = i.layout.scratch.base + 13096
  output : u.reg 11 = i.layout.scratch.base + 13128

theorem Active.point (h : Active s i j v) (link : v.pc = s.pc + 82) (l : LinkLayout) :
    let z := publicArgs.foldl (fun q op => op.step q) v
    let u := entryState l .publicKey s.pc z
    z.pc = s.pc + 102 ∧ PointCall l s i j u ∧ u.mem = v.mem := by
  let z := publicArgs.foldl (fun q op => op.step q) v
  obtain ⟨pc,mem,sp,work,slot,state,ch,a,b⟩ := public_key v
  obtain ⟨back,keep,r,x,y,d,q,src,dst,_⟩ := enter_regs l s.pc .publicKey z
  have pos : z.pc = s.pc + 102 := by
    dsimp only [z]
    rw [pc,link,BitVec.add_assoc]
    rfl
  rw [h.work] at a b
  refine ⟨pos,⟨⟨r.trans (sp.trans h.stack),x.trans (slot.trans h.slot),y.trans (state.trans h.state),
    d.trans (ch.trans h.challenge),q.trans (work.trans h.work)⟩,rfl,?_,src.trans a,dst.trans b⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

theorem PointCall.together (a : PointCall l s i j u) (b : PointCall l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) : PublicEntry u v :=
  ⟨by rw [a.stack,b.stack,sp],by rw [a.secret,b.secret,pub.context],
    by rw [a.output,b.output,pub.context],by rw [a.back,b.back,pc]⟩

theorem PointCall.input {base policy held stack m} {c : CallIn base policy}
    (h : PointCall l s i j c.cpu) (eff : Sample.key.Effect i held stack m c.cpu.mem) :
    Init.RISCV64.KeyCall.Input c (keyContext i) := by
  apply eff.to_key
  intro n _
  rw [h.secret]

end Discv5.OnWhoareyou.RISCV64
