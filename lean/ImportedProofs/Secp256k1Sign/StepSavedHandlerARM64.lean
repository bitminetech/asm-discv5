import ImportedProofs.Secp256k1Sign.StepPacketResumeARM64
import Equal.Discv5OnAddNodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


open Discv5.Bucket.ARM64 (continuation)

variable {buf : OnDatagram.Buffers} {size n : Nat} {c : Command}

theorem saved_handler
    (entered : Entered l base buf c size (invoke l base c s))
    (pc : t.pc = continuation (invoke l base c s)) (sp : t.sp = (invoke l base c s).sp)
    (live : t.status = .Running)
    (regs : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 →
      t.readReg64 (.gpr k) = (invoke l base c s).readReg64 (.gpr k))
    (keep : ∀ q, unread P s n q → t.mem.read8 q = (invoke l base c s).mem.read8 q) :
    HandlerFrame P base c s t n := by
  refine ⟨pc.trans entered.link,regs 24 (by decide) (by decide),
    regs 25 (by decide) (by decide),regs 22 (by decide) (by decide),sp,live,?_,fun q hq => keep _ (.inl hq)⟩
  intro j hj
  exact keep _ (.inr ⟨j,hj,rfl⟩)

end Discv5.Step.ARM64
