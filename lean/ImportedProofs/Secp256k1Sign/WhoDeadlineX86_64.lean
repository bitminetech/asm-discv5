import ImportedProofs.Secp256k1Sign.WhoDeadline
import ImportedProofs.Secp256k1Sign.WhoNonceCopyX86_64
import ImportedProofs.Secp256k1Sign.WhoResendX86_64
import ImportedProofs.Discv5RequestDispatch.X86_64Store

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


def PushSafe (s : Cpu) (i : Input) :=
  ∀ p, held i p ∨ i.layout.actions.Contains p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b

def markBytes (i : Input) (j : Nat) (v : Mem) :=
  v.writeSize .b (request i j + 124) 2

def stampBytes (i : Input) (j : Nat) (v : Mem) :=
  (markBytes i j v).writeSize .q (request i j + 128)
    ((markBytes i j v).readSize .q (i.layout.scratch.base + 24) + 1000)

structure ResendCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .resend
  back : u.mem.readSize .q u.regs.rsp = s.rip + 593
  ctx : u.regs.rdi = i.layout.scratch.base
  addr : u.regs.rsi = request i j

theorem Sending.resend (h : Sending s i j v) (ip : v.rip = s.rip + 561)
    (ok : canonical (target l s.rip .resend) = true) (apart : PushSafe s i) :
    ResendCall l s i j (invokeSite l .resend v) ∧
    ∀ p, held i p ∨ i.layout.actions.Contains p → (byteView (invokeSite l .resend v).mem).read8 p = (byteView (stampBytes i j v.mem)).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_resend v h.live
  rw [show v.regs.get .rbx = _ from h.slot,show v.regs.get .r15 = _ from h.work] at mem
  have pos : (execute resendArgs v).rip = s.rip + 588 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .resend)) (execute resendArgs v) =
      enter l .resend s.rip (execute resendArgs v) :=
    call_effect l .resend s.rip _ live pos ok
  rw [invokeSite,resend_decoded,call]
  generalize execute resendArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a.trans h.work,b.trans h.slot⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  change z.mem = stampBytes i j v.mem at mem
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

variable {idx : Fin 32} {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop}

theorem post_bytes (g : RequestDispatch.Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (data : Sealed i keys out (byteView u.mem))
    (queue : QueueResult i.mem (byteView u.mem) i.layout i.send out.wire)
    (copy : RequestDispatch.Copied i.layout code (request i idx.val + 112) i.layout.nonce.base 12
      (byteView u.mem) (byteView v.mem)) :
    Posted i idx keys out (byteView u.mem) (byteView (stampBytes i idx.val v.mem)) := by
  have mark : RequestDispatch.Patch i.layout code (byteView v.mem) (byteView (markBytes i idx.val v.mem))
      idx 124 1 2 := RequestDispatch.X86_64.store1 v.mem (request i idx.val + 124) 2
  apply data.post g input w counts queue copy mark
  unfold stampBytes
  rw [byteView_read64]
  exact RequestDispatch.X86_64.store8 _ _ _

theorem NonceCopy.post {tr auth} (h : NonceCopy l s i idx.val u)
    (g : RequestDispatch.Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (data : Sealed i keys out (byteView u.mem))
    (queue : QueueResult i.mem (byteView u.mem) i.layout i.send out.wire)
    (entry : Copy.X86_64.Entry auth u) (run : Copy.X86_64.Completed u v tr)
    (ok : canonical (target l s.rip .resend) = true) (apart : PushSafe s i) :
    let t := invokeSite l .resend v
    ResendCall l s i idx.val t ∧ Posted i idx keys out (byteView u.mem) (byteView t.mem) := by
  obtain ⟨active,ip,moved⟩ := h.leave entry run
  obtain ⟨call,keep⟩ := active.resend ip ok apart
  have copy := moved.nonce (i := i) (j := idx) (m := byteView u.mem) (n := byteView v.mem) g
    (fun _ _ _ _ eq => eq)
  have posted := post_bytes g input w counts data queue copy
  exact ⟨call,posted.keep g.valid input w counts keep⟩

end Discv5.OnWhoareyou.X86_64
