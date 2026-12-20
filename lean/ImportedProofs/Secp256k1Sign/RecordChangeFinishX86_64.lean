import ImportedProofs.Secp256k1Sign.RecordChangeReturnX86_64
import ImportedProofs.Secp256k1Sign.RecordRestoreX86_64

namespace Discv5.RecordChange.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 4500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.X86_64 (Saved)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

theorem finish_frame {s v : Cpu} (h : Saved s v) (live : s.ms = none)
    (active : v.ms = none) (target : canonical (returnPC s) = true)
    (top : v.regs.rsp = s.regs.rsp - 56) :
    Returned s v (execute leave v) ∧ (execute leave v).mem = v.mem := by
  obtain ⟨link,slots⟩ := h.slots live
  have abi := leave_effect s v active target top link slots
  exact ⟨abi,abi.memory⟩

end Discv5.RecordChange.X86_64
