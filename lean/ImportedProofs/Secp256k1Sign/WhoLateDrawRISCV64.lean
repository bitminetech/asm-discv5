import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64
import ImportedProofs.Secp256k1Sign.WhoFlagged

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}

structure Sending (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop where
  stack : u.reg 2 = frameSP s
  slot : u.reg 9 = request i j
  state : u.reg 18 = i.layout.state
  work : u.reg 26 = i.layout.scratch.base
  header : u.reg 19 = i.layout.header.base
  chosen : u.reg 20 = (chosenSlot i).base

structure SampleCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (d : Sample)
    (backPC : BitVec 64) (u : CPU) : Prop extends Sending s i j u where
  pc : u.pc = target l s.pc d.edge
  back : u.reg 1 = s.pc + backPC
  source : u.reg 10 = i.layout.state
  dest : u.reg 11 = (d.region i).base
  len : (u.reg 12).toNat = d.size

private theorem enter_late (l : LinkLayout) (base : Addr) (e : Edge) (u : CPU) :
    let t := entryState l e base u
    t.reg 1 = u.pc + 4 ∧ t.mem = u.mem ∧
    t.reg 2 = u.reg 2 ∧ t.reg 9 = u.reg 9 ∧ t.reg 18 = u.reg 18 ∧ t.reg 19 = u.reg 19 ∧
    t.reg 20 = u.reg 20 ∧ t.reg 26 = u.reg 26 ∧ t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 ∧ t.reg 12 = u.reg 12 := by
  simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]theorem HeaderActive.iv (h : HeaderActive s i j v) (ip : v.pc = s.pc + 272)
    (selected : v.reg 10 = (chosenSlot i).base)
    (l : LinkLayout) :
    let z := prepareDraw v .iv
    let u := entryState l .drawIV s.pc z
    z.pc = s.pc + 292 ∧ SampleCall l s i j .iv 296 u ∧ u.mem = flagged i v.mem := by
  obtain ⟨pc,sp,work,slot,state,header,chosen,mem,a,b,c⟩ := draw_iv v
  have pos : (prepareDraw v .iv).pc = s.pc + 292 := by rw [pc,ip,BitVec.add_assoc]; rfl
  rw [h.header] at b mem
  rw [selected] at mem
  obtain ⟨link,keep,r,x,y,d,e,q,src,dst,len⟩ := enter_late l s.pc .drawIV (prepareDraw v .iv)
  refine ⟨pos,⟨⟨r.trans (sp.trans h.stack),x.trans (slot.trans h.slot),y.trans (state.trans h.state),
    q.trans (work.trans h.work),d.trans (header.trans h.header),e.trans (chosen.trans selected)⟩,
    rfl,?_,src.trans (a.trans h.state),?_,?_⟩,keep.trans mem⟩
  · rw [link,pos,BitVec.add_assoc]; rfl
  · rw [dst,b]; rfl
  · rw [len,c]; rfl

theorem Sending.suffix (h : Sending s i j v) (ip : v.pc = s.pc + 324)
    (l : LinkLayout) :
    let z := prepareDraw v .suffix
    let u := entryState l .drawTail s.pc z
    z.pc = s.pc + 332 ∧ SampleCall l s i j .suffix 336 u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,header,chosen,a,b,c⟩ := draw_suffix v
  have pos : (prepareDraw v .suffix).pc = s.pc + 332 := by rw [pc,ip,BitVec.add_assoc]; rfl
  rw [h.header] at b
  obtain ⟨link,keep,r,x,y,d,e,q,src,dst,len⟩ := enter_late l s.pc .drawTail (prepareDraw v .suffix)
  refine ⟨pos,⟨⟨r.trans (sp.trans h.stack),x.trans (slot.trans h.slot),y.trans (state.trans h.state),
    q.trans (work.trans h.work),d.trans (header.trans h.header),e.trans (chosen.trans h.chosen)⟩,
    rfl,?_,src.trans (a.trans h.state),?_,?_⟩,keep.trans mem⟩
  · rw [link,pos,BitVec.add_assoc]; rfl
  · rw [dst,b,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc]; rfl
  · rw [len,c]; rfl

end Discv5.OnWhoareyou.RISCV64
