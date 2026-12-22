import ImportedProofs.Secp256k1Sign.WhoFinalRISCV64
import ImportedProofs.Secp256k1Sign.WhoRebase

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
open PacketEncode.RISCV64 (translation)
open Reseed.RISCV64 (VirtualState)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Fin 32} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

variable {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

variable {code seen owned : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

open Discv5.RequestsResend.RISCV64

theorem ResendCall.rebase (h : ResendCall l s i j.val u) :
    ResendCall l s (forResend i) j.val u :=
  ⟨⟨h.stack,h.slot,h.state,h.work,h.header,h.chosen⟩,h.pc,h.back,h.ctx,h.addr⟩

theorem ResendCall.begin_resend (h : ResendCall l s i j.val u)
    (arch : i.layout.isa = .riscv64)
    (top : i.layout.childSP = frameSP s)
    (g : RequestDispatch.Space (forResend i).layout i.send code)
    (data : Posted i j keys out buf (ramView p m))
    (start : RegistersAgree m u)
    (entry : SaveEntry p m u.pc)
    (image : ∀ q, (callerCode u.pc).Contains q → code q)
    (linear : RequestDispatch.RISCV64.Linear p (forResend i).layout code)
    (scratch : i.layout.scratch.base.toNat % 8 = 0)
    (aligned : ∀ k, Sail.BitVec.access (childPC u.pc k) 0 = 0#1)
    (region : ∀ t, NodeAdd.RISCV64.Kept (Bucket.RISCV64.pushState p m u.pc 13) t →
      t.mem = (Bucket.RISCV64.pushState p m u.pc 13).mem →
      RequestsResend.RISCV64.Ready p t u.pc (LogDistance.RISCV64.link m))
    (read : WordRead p (Discv5.RISCV64.LinuxRAM.put
      (first p u.pc m (forResend i).layout j) .nextPC (fallPC u.pc 16)) (i.layout.scratch.base+8#64)) :
    Start p u.pc (forResend i).layout (forwarded i keys out) j code m := by
  have d := data.rebase g.valid
  refine ⟨entry,arch,?_,?_,?_,image,d.space g,d.core,d.node,d.counts,linear,scratch,aligned,region,read⟩
  · have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.gprs 2)
    change (m.regs.get? .x2).getD 0 - 112#64 = resendSP i.layout
    rw [resendSP,arch,top,a2,Option.getD_some,h.stack]

  · have a10 : m.regs.get? .x10 = some (u.reg 10) := reg_eq (start.gprs 10)
    exact a10.trans (congrArg some h.ctx)
  · have a11 : m.regs.get? .x11 = some (u.reg 11) := reg_eq (start.gprs 11)
    exact a11.trans (congrArg some h.addr)

end Discv5.OnWhoareyou.RISCV64
