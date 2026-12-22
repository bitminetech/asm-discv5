import ImportedProofs.Secp256k1Sign.WhoFinalARM64
import ImportedProofs.Secp256k1Sign.WhoRebase

namespace Discv5.OnWhoareyou.ARM64

set_option maxRecDepth 48000

open Arm64 Crypto.ARM64.Imported

variable {s t u v : State}


variable {i : Input} {j : Fin 32} {out : PacketEncode.Output} {l : LinkLayout}
    {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

open Discv5.RequestsResend.ARM64

theorem ResendCall.rebase (h : ResendCall l s i j.val u) :
    ResendCall l s (forResend i) j.val u :=
  ⟨⟨h.stack,h.live,h.slot,h.state,h.work,h.header,h.chosen⟩,h.pc,h.back,h.ctx,h.addr⟩

theorem ResendCall.begin_resend (h : ResendCall l s i j.val u)
    (arch : i.layout.isa = .arm64)
    (top : i.layout.childSP = s.sp - 96)
    (g : RequestDispatch.Space (forResend i).layout i.send code)
    (data : Posted i j keys out buf u.mem)
    (entry : SaveEntry u)
    (image : ∀ q, (callerCode u).Contains q → code q)
    (read : (first u).mem.canRead (i.layout.scratch.base+8#64) 8 = true) :
    Start (forResend i).layout (forwarded i keys out) j code u := by
  have d := data.rebase g.valid
  refine ⟨entry,arch,?_,h.ctx,h.addr,image,d.space g,d.core,d.node,d.counts,read⟩
  change u.sp - 96#64 = resendSP i.layout
  rw [resendSP,arch,top,h.stack]


end Discv5.OnWhoareyou.ARM64
