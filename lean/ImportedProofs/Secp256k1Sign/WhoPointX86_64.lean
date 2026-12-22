import ImportedProofs.Secp256k1Sign.WhoScalarX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Init.X86_64.KeyCall
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 42000
set_option maxHeartbeats 2300000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

structure PointCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  pc : u.rip = target l s.rip .publicKey
  back : u.mem.readSize .q u.regs.rsp = s.rip + 101
  secret : u.regs.rdi = i.layout.scratch.base + 13096
  output : u.regs.rsi = i.layout.scratch.base + 13128
  bytes : octets (byteView u.mem) u.regs.rdi 32 = (keyContext i).key.toList

theorem Active.point {held stack m} (h : Active s i j v) (link : v.rip = s.rip + 82)
    (eff : Sample.key.Effect i held stack m (byteView v.mem))
    (off : ∀ n < 32, ∀ z < 8,
      i.layout.scratch.base + 13096 + BitVec.ofNat 64 n ≠ s.regs.rsp - 64 + BitVec.ofNat 64 z)
    (entry : canonical (target l s.rip .publicKey) = true) :
    PointCall l s i j (invokeSite l .publicKey v) ∧
    (invokeSite l .publicKey v).mem = v.mem.writeSize .q (s.regs.rsp - 64) (s.rip + 101) := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,a,b⟩ := public_key v h.live
  have pos : (execute publicArgs v).rip = s.rip + 96 := by
    rw [pc,link,BitVec.add_assoc]
    rfl
  have ctx : v.regs.get .r15 = i.layout.scratch.base := h.work
  rw [ctx] at a b
  have call : execute (block l (.call .publicKey)) (execute publicArgs v) =
      enter l .publicKey s.rip (execute publicArgs v) :=
    call_effect l .publicKey s.rip _ live pos entry
  rw [invokeSite,public_decoded,call]
  generalize execute publicArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]
    rfl
  have pushed : (enter l .publicKey s.rip z).mem = v.mem.writeSize .q (s.regs.rsp - 64) (s.rip + 101) := by
    change z.mem.writeSize .q (z.regs.get .rsp - 8#64) (s.rip + 101) = _
    rw [st,mem]
  refine ⟨⟨st,live,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,work.trans h.work,
    rfl,?_,a,b,?_⟩,pushed⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · rw [pushed]
    apply eff.to_key
    intro n hn
    rw [show (enter l .publicKey s.rip z).regs.rdi = _ from a,byteView_read,byteView_read,
      Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact off n hn

theorem PointCall.together (a : PointCall l s i j u) (b : PointCall l t k j v)
    (pub : SearchPublic i k) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) : PublicEntry u v := by
  refine ⟨by rw [a.pc,b.pc,pc],?_,?_,?_,?_⟩
  · exact a.stack.trans (by rw [sp]; exact b.stack.symm)
  · exact a.secret.trans (by rw [pub.context]; exact b.secret.symm)
  · exact a.output.trans (by rw [pub.context]; exact b.output.symm)
  · exact a.back.trans (by rw [pc]; exact b.back.symm)

end Discv5.OnWhoareyou.X86_64
