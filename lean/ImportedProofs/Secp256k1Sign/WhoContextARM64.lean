import ImportedProofs.Secp256k1Sign.WhoContext
import ImportedProofs.Secp256k1Sign.WhoPartiesARM64
import ImportedProofs.Secp256k1Sign.WhoDeriveARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.DeriveKeys.ARM64 (buffers stack Completed)
open Discv5.SendMessage (Within)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure DeriveCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc .derive
  back : u.readReg64 .lr = s.pc + 180
  ptr : buffers u = keyBuffers i j

theorem Active.derive (h : Active s i j v) (ip : v.pc = s.pc + 144) (l : LinkLayout) :
    DeriveCall l s i j (invokeSite l .derive v) ∧ (invokeSite l .derive v).mem = v.mem := by
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,a,b,c,d,e⟩ := prepare_derive v
  rw [h.work] at a d e
  rw [h.slot] at b
  rw [h.challenge] at c
  have pos : (runDecoded deriveArgs v).pc = s.pc + 176 := by
    rw [pc,ip,BitVec.add_assoc]
    rfl
  have call : runDecoded (block l (.call .derive)) (runDecoded deriveArgs v) =
      ((runDecoded deriveArgs v).writeReg64 .lr
        ((runDecoded deriveArgs v).pc + 4)).setPC (target l s.pc .derive) :=
    call_effect l .derive s.pc _ pos
  rw [invokeSite,derive_decoded,call]
  generalize runDecoded deriveArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    ch.trans h.challenge,work.trans h.work⟩,rfl,?_,?_⟩,mem⟩
  · change z.pc + 4 = s.pc + 180
    rw [pos,BitVec.add_assoc]
    rfl
  · change buffers z = _
    rw [buffers,a,b,c,d,e]
    rfl

theorem DeriveCall.args (h : DeriveCall l s i j u) (data : Prepared i j pt u.mem) :
    Derive.Args i j u := ⟨h.ptr,data.inputs⟩

theorem DeriveCall.together (a : DeriveCall l s i j u) (b : DeriveCall l t k j v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : Derive.Together u v :=
  ⟨by rw [a.pc,b.pc,pc],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem DeriveCall.leave (h : DeriveCall l s i j u) (data : Prepared i j pt u.mem)
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.ARM64.stack u) i.layout.stack) :
    Active s i j v ∧ v.pc = s.pc + 180 ∧ Consumed i v.mem ∧
    Derived i j v.mem (v.readReg64 .x0) ∧ SignData i j pt v.mem := by
  have out := r.outcome
  rw [h.ptr] at out
  exact ⟨⟨r.stack.trans h.stack,r.live,(r.registers 2).trans h.slot,(r.registers 3).trans h.state,
    (r.registers 6).trans h.challenge,(r.registers 11).trans h.work⟩,r.pc.trans h.back,
    data.result valid sub out⟩

end Discv5.OnWhoareyou.ARM64
