import ImportedProofs.Secp256k1Sign.WhoFinalX86_64
import ImportedProofs.Secp256k1Sign.WhoRebase

namespace Discv5.OnWhoareyou.X86_64

set_option maxRecDepth 48000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

variable {s t u v : Cpu}

open Crypto.X86_64 (byteView)

variable {i : Input} {j : Fin 32} {out : PacketEncode.Output} {l : LinkLayout}
    {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

open Discv5.RequestsResend.X86_64

theorem ResendCall.rebase (h : ResendCall l s i j.val u) :
    ResendCall l s (forResend i) j.val u :=
  ⟨⟨h.stack,h.live,h.slot,h.state,h.work,h.header,h.chosen⟩,h.pc,h.back,h.ctx,h.addr⟩

theorem ResendCall.begin_resend (h : ResendCall l s i j.val u)
    (arch : i.layout.isa = .x86_64)
    (top : i.layout.childSP = s.regs.rsp - 64)
    (g : RequestDispatch.Space (forResend i).layout i.send code)
    (data : Posted i j keys out buf (byteView u.mem))
    (entry : SaveEntry u)
    (image : ∀ q, (callerCode u).Contains q → code q)
    (direction : u.flags.df = false)
    (child : ∀ k, canonical (childPC u.rip k) = true)
    (valid : ∀ j : Site, canonical (sitePC u.rip j) = true)
    (back : canonical (s.rip + 593) = true) :
    Start (forResend i).layout (forwarded i keys out) j code u := by
  have d := data.rebase g.valid
  refine ⟨entry,arch,?_,h.ctx,h.addr,image,d.space g,d.core,d.node,d.counts,direction,child,valid,?_⟩
  · change u.regs.rsp - 56#64 - 8#64 = resendSP i.layout
    rw [resendSP,arch,top,h.stack,BitVec.sub_sub]
    rfl
  · change canonical (u.mem.readSize .q u.regs.rsp) = true
    rw [h.back]
    exact back

end Discv5.OnWhoareyou.X86_64
