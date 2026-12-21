import ImportedProofs.Secp256k1Sign.InitReturnX86_64
import ImportedProofs.Secp256k1Sign.InitForkX86_64
import ImportedProofs.Secp256k1Sign.RecordRestoreX86_64

namespace Discv5.Init.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 4500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.X86_64 (Saved)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

theorem finish_frame {s v : Cpu} {rc : BitVec 64} (h : Saved s v) (live : s.ms = none)
    (closing : Closing (frame s) v rc) (target : canonical (returnPC s) = true) :
    Returned s v (execute leave v) ∧ (execute leave v).mem = v.mem ∧
      (execute leave v).regs.rax = rc := by
  obtain ⟨link,slots⟩ := h.slots live
  have abi := leave_effect s v closing.live target closing.stack link slots
  exact ⟨abi,abi.memory,abi.status.trans closing.status⟩

end Discv5.Init.X86_64
