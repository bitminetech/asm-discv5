import ImportedProofs.Secp256k1Sign.WhoPreserve
import ImportedProofs.Secp256k1Sign.WhoContextX86_64
import ImportedProofs.Secp256k1Sign.WhoSignX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.SendMessage (Within Changes)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure SigningCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  pc : u.rip = target l s.rip .sign
  back : returnPC u = s.rip + 222
  header : u.regs.r12 = i.layout.scratch.base + 1200
  args : Sign.Args i j pt u

theorem Active.sign (h : Active s i j v) (ip : v.rip = s.rip + 189)
    (data : SignData i j pt (byteView v.mem)) (valid : i.layout.Valid i.send)
    (w : waiting i = some j) (ok : canonical (target l s.rip .sign) = true) (apart : PushClear s i) :
    SigningCall l s i j pt (invokeSite l .sign v) ∧
    ∀ p, held i p → (byteView (invokeSite l .sign v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,a,b,c,d,e,f⟩ := prepare_sign v h.live
  rw [show v.regs.get .r15 = _ from h.work] at c e f
  have pos : (execute signArgs v).rip = s.rip + 217 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .sign)) (execute signArgs v) = enter l .sign s.rip (execute signArgs v) :=
    call_effect l .sign s.rip _ live pos ok
  rw [invokeSite,sign_decoded,call]
  generalize execute signArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]
    rfl
  have keep : ∀ p, held i p → (byteView (enter l .sign s.rip z).mem).read8 p = (byteView v.mem).read8 p := by
    intro p hit
    rw [byteView_read,byteView_read]
    change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
    rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact apart p hit
  exact ⟨⟨st,live,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,
    work.trans h.work,rfl,Crypto.X86_64.read64_write64 _ _ _,f,
    ⟨a.trans h.state,b.trans h.challenge,c,d.trans h.slot,e,data.keep valid w keep⟩⟩,keep⟩

theorem SigningCall.leave {scope} (h : SigningCall l s i j pt u)
    (r : IDSign.X86_64.Post scope u v)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.X86_64.stack u) i.layout.stack)
    (seen : ∀ q, held i q → scope.protected q) (ok : canonical (s.rip + 593) = true) :
    Active s i j v ∧ v.regs.r12 = i.layout.scratch.base + 1200 ∧
    Signed i pt (byteView u.mem) (byteView v.mem) v.regs.rax ∧
    Changes (held i) (byteView u.mem) (byteView v.mem) (signatureArea i).Contains ∧
    let next := execute (block l (.test .signed)) v
    next.rip = s.rip + (if (IDSign.reference (signing i pt)).isOk then 231 else 593) ∧
      next.ms = none ∧ next.regs = v.regs ∧ next.mem = v.mem ∧ next.flags.df = v.flags.df := by
  have called := Sign.branch h.args r l s.rip h.back ok
  have output : IDSign.X86_64.output u = signatureArea i := by
    rw [IDSign.X86_64.output,h.args.output]
    rfl
  refine ⟨⟨?_,r.live,(r.registers 0).trans h.slot,(r.registers 1).trans h.state,
    (r.registers 4).trans h.challenge,(r.registers 5).trans h.work⟩,(r.registers 2).trans h.header,
    called.1,sign_frame valid sub ?_,called.2⟩
  · apply r.stackPointer.trans
    rw [show u.regs.get .rsp = _ from h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · intro p hp away off
    rw [byteView_read,byteView_read]
    exact r.frame p (seen p hp) away (fun x => off (output ▸ x))

end Discv5.OnWhoareyou.X86_64
