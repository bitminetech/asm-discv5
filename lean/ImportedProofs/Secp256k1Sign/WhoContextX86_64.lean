import ImportedProofs.Secp256k1Sign.WhoContext
import ImportedProofs.Secp256k1Sign.WhoPartiesX86_64
import ImportedProofs.Secp256k1Sign.WhoDeriveX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.DeriveKeys.X86_64 (buffers stack Completed)
open Discv5.SendMessage (Within)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure DeriveCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  pc : u.rip = target l s.rip .derive
  back : DeriveKeys.X86_64.returnPC u = s.rip + 180
  ptr : buffers u = keyBuffers i j

theorem Active.derive (h : Active s i j v) (ip : v.rip = s.rip + 147)
    (valid : canonical (target l s.rip .derive) = true) (apart : PushClear s i) :
    DeriveCall l s i j (invokeSite l .derive v) ∧
    ∀ p, held i p → (byteView (invokeSite l .derive v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,a,b,c,d,e⟩ := prepare_derive v h.live
  rw [show v.regs.get .r15 = _ from h.work] at a d e
  rw [show v.regs.get .rbx = _ from h.slot] at b
  rw [show v.regs.get .r14 = _ from h.challenge] at c
  have pos : (execute deriveArgs v).rip = s.rip + 175 := by
    rw [pc,ip,BitVec.add_assoc]
    rfl
  have call : execute (block l (.call .derive)) (execute deriveArgs v) = enter l .derive s.rip (execute deriveArgs v) :=
    call_effect l .derive s.rip _ live pos valid
  rw [invokeSite,derive_decoded,call]
  generalize execute deriveArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]
    rfl
  refine ⟨⟨st,live,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,
    work.trans h.work,rfl,Crypto.X86_64.read64_write64 _ _ _,?_⟩,?_⟩
  · change buffers z = _
    rw [buffers,a,b,c,d,e]
    rfl
  · intro p hit
    rw [byteView_read,byteView_read]
    change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
    rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact apart p hit

theorem DeriveCall.args (h : DeriveCall l s i j u) (data : Prepared i j pt (byteView u.mem)) :
    Derive.Args i j u := ⟨h.ptr,data.inputs⟩

theorem DeriveCall.together (a : DeriveCall l s i j u) (b : DeriveCall l t k j v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) : Derive.Together u v :=
  ⟨by rw [a.pc,b.pc,pc],a.stack.trans (by rw [sp]; exact b.stack.symm),by rw [a.back,b.back,pc]⟩

theorem DeriveCall.leave (h : DeriveCall l s i j u) (data : Prepared i j pt (byteView u.mem))
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.X86_64.stack u) i.layout.stack) :
    Active s i j v ∧ v.rip = s.rip + 180 ∧ Consumed i (byteView v.mem) ∧
    Derived i j (byteView v.mem) (v.regs.get .rax) ∧ SignData i j pt (byteView v.mem) := by
  have st : v.regs.rsp = s.regs.rsp - 56 := by
    apply r.stack.trans
    rw [show u.regs.get .rsp = _ from h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have out := r.outcome
  rw [h.ptr] at out
  exact ⟨⟨st,r.live,(r.registers 0).trans h.slot,(r.registers 1).trans h.state,
    (r.registers 4).trans h.challenge,(r.registers 5).trans h.work⟩,r.pc.trans h.back,
    data.result valid sub out⟩

end Discv5.OnWhoareyou.X86_64
