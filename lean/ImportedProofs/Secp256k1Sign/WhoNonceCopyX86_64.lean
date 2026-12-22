import ImportedProofs.Secp256k1Sign.WhoMark
import ImportedProofs.Secp256k1Sign.WhoSentX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure NonceCopy (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .copyNonce
  back : continuation u = s.rip + 561
  dst : u.regs.rdi = (request i j + 112)
  src : u.regs.rsi = i.layout.nonce.base
  len : u.regs.rdx = 12

theorem Sending.copy_nonce (h : Sending s i j v) (ip : v.rip = s.rip + 542)
    (ok : canonical (target l s.rip .copyNonce) = true) (apart : PushClear s i) :
    NonceCopy l s i j (invokeSite l .copyNonce v) ∧
    ∀ p, held i p → (byteView (invokeSite l .copyNonce v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_nonce v h.live
  rw [show v.regs.get .rbx = _ from h.slot] at a
  rw [show v.regs.get .r12 = _ from h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at b
  have pos : (execute copyNonceArgs v).rip = s.rip + 556 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .copyNonce)) (execute copyNonceArgs v) =
      enter l .copyNonce s.rip (execute copyNonceArgs v) :=
    call_effect l .copyNonce s.rip _ live pos ok
  rw [invokeSite,copy_nonce_decoded,call]
  generalize execute copyNonceArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a,b,c⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem NonceCopy.same (a : NonceCopy l s i j u) (b : NonceCopy l t k j v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) : PublicEq u v := by
  have dst : request i j = request k j := by
    unfold request RequestDispatch.record SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  have src : i.layout.nonce = k.layout.nonce := by
    unfold SendMessage.Layout.nonce SendMessage.Layout.atOffset
    rw [pub.context]
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩theorem NonceCopy.leave {g tr} (h : NonceCopy l s i j u)
    (entry : Entry g u) (run : Completed u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 561 ∧
    Copied id (byteView u.mem).read8 (byteView v.mem).read8
      (request i j + 112) i.layout.nonce.base 12 := by
  have abi := _root_.X86_64.discv5_copy.equal.abi g u v tr entry run
  have copied := copy_effect entry run (n := 12) (by rw [h.len]; rfl)
  rw [h.dst,h.src] at copied
  refine ⟨⟨?_,(congrArg Cpu.ms abi.1).trans entry.live,
    (congrArg (fun t : Cpu => t.regs.rbx) abi.1).trans h.slot,
    (congrArg (fun t : Cpu => t.regs.rbp) abi.1).trans h.state,
    (congrArg (fun t : Cpu => t.regs.r15) abi.1).trans h.work,
    (congrArg (fun t : Cpu => t.regs.r12) abi.1).trans h.header,
    (congrArg (fun t : Cpu => t.regs.r13) abi.1).trans h.chosen⟩,run.2.trans h.back,copied⟩
  · apply abi.2.1.trans
    rw [h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

end Discv5.OnWhoareyou.X86_64
