import ImportedProofs.Secp256k1Sign.WhoContext
import ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
import ImportedProofs.Secp256k1Sign.WhoDeriveRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.DeriveKeys.RISCV64 (buffers stack Completed)
open Discv5.SendMessage (Within)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure DeriveCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc .derive
  back : u.reg 1 = s.pc + 182
  ptr : buffers u = keyBuffers i j

private theorem registers (l : LinkLayout) (base : Addr) (z : CPU) :
    let u := entryState l .derive base z
    u.reg 1 = z.pc + 4 ∧ u.mem = z.mem ∧ u.reg 2 = z.reg 2 ∧ u.reg 9 = z.reg 9 ∧
    u.reg 18 = z.reg 18 ∧ u.reg 21 = z.reg 21 ∧ u.reg 26 = z.reg 26 ∧ buffers u = buffers z := by
  simp (config := {decide := true}) [entryState,buffers,CPU.put,CPU.reg,CPU.advance]

theorem Active.derive (h : Active s i j v) (ip : v.pc = s.pc + 142) (l : LinkLayout) :
    let z := deriveArgs.foldl (fun q op => op.step q) v
    let u := entryState l .derive s.pc z
    z.pc = s.pc + 178 ∧ DeriveCall l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,ch,a,b,c,d,e⟩ := prepare_derive v
  rw [h.work] at a d e
  rw [h.slot] at b
  rw [h.challenge] at c
  dsimp only
  generalize deriveArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 178 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,fields⟩ := registers l s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    r.trans (ch.trans h.challenge),q.trans (work.trans h.work)⟩,rfl,?_,?_⟩,keep.trans mem⟩
  · rw [back,pos,BitVec.add_assoc]; rfl
  · rw [fields,buffers,a,b,c,d,e]; rfl

theorem DeriveCall.args (h : DeriveCall l s i j u) (data : Prepared i j pt u.mem) :
    Derive.Args i j u := ⟨h.ptr,data.inputs⟩

theorem DeriveCall.together (a : DeriveCall l s i j u) (b : DeriveCall l t k j v)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) : Derive.Together u v :=
  ⟨by rw [a.pc,b.pc,pc],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem DeriveCall.leave (h : DeriveCall l s i j u) (data : Prepared i j pt u.mem)
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.RISCV64.stack u) i.layout.stack) :
    Active s i j v ∧ v.pc = s.pc + 182 ∧ Consumed i v.mem ∧
    Derived i j v.mem (v.reg 10) ∧ SignData i j pt v.mem := by
  have out := r.outcome
  rw [h.ptr] at out
  exact ⟨⟨r.stack.trans h.stack,(r.registers 9 (by decide)).trans h.slot,(r.registers 18 (by decide)).trans h.state,
    (r.registers 21 (by decide)).trans h.challenge,(r.registers 26 (by decide)).trans h.work⟩,r.pc.trans h.back,
    data.result valid sub out⟩

end Discv5.OnWhoareyou.RISCV64
