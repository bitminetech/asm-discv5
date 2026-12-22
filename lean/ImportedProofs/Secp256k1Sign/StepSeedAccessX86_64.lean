import ImportedProofs.Secp256k1Sign.StepSeedRunX86_64
import ImportedProofs.Secp256k1Sign.InitSeedEntryX86_64

namespace Discv5.Step.X86_64

open X86
open Discv5.Reseed.X86_64

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}


theorem BeforeReseed.loan {sha word auth} (h : BeforeReseed base s t (now s))
    (aligned : (s.regs.rsp-8#64).toNat % 16 = 8) (low : 672 ≤ s.regs.rsp.toNat)
    (a : InitEntry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) auth) :
    Entry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) auth := by
  have stack : (seedEntry l base t).regs.get .rsp = s.regs.rsp-8#64 := congrArg (· - 8#64) h.stack
  refine {a with
    pc := rfl
    live := h.live
    stackAligned := by rw [stack];exact aligned
    stackBelow := ?_}
  rw [stack,BitVec.toNat_sub_of_le]
  · change 664 ≤ s.regs.rsp.toNat - 8
    omega
  · rw [BitVec.le_def]
    exact Nat.le_trans (by decide : (8#64).toNat ≤ 672) low

end Discv5.Step.X86_64
