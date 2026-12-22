import ImportedProofs.Secp256k1Sign.StepSeedRunARM64
import ImportedProofs.Secp256k1Sign.InitSeedEntryARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}


theorem BeforeReseed.loan {sha word} (h : BeforeReseed base s t (now s))
    (ok : s.status = .Running) (aligned : s.sp.toNat % 16 = 0) (low : 608 ≤ s.sp.toNat)
    (state : (s.readReg64 .x19).toNat % 8 = 0)
    (a : InitEntry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t)) :
    Entry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) := by
  refine {a with
    pc := rfl
    running := h.live.trans ok
    spAligned := by change t.sp.toNat % 16 = 0;rw [h.stack];exact aligned
    stackReserve := by change 608 ≤ t.sp.toNat;rw [h.stack];exact low
    stateAligned := by change (t.readReg64 .x0).toNat % 8 = 0;rw [h.state];exact state}

end Discv5.Step.ARM64
