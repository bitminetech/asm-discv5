import ImportedProofs.Secp256k1Sign.RecordChangeFinishARM64
import ImportedProofs.Secp256k1Sign.InitReturnARM64
import ImportedProofs.Secp256k1Sign.InitForkARM64
import ImportedProofs.Secp256k1Sign.RecordRestoreARM64

namespace Discv5.Init.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 4500000

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells frameMem writeWords_word)
variable {s v : State}

open Discv5.RecordBuild.ARM64 (Returned)
open Discv5.RecordBuild.Change

open Discv5.RecordChange.ARM64 (StackSaved frame_slots)

theorem finish_frame {rc : BitVec 64} (h : StackSaved s v)
    (closing : Closing (frame s) v rc) (access : ExitAccess v) :
    Returned s (runDecoded leave v) ∧ (runDecoded leave v).mem = v.mem ∧
      (runDecoded leave v).readReg64 .x0 = rc := by
  have ex := exit_effect v access
  have top : v.sp + 2160 = s.sp - 96 := by
    rw [closing.stack,frame]
    dsimp
    bv_omega
  have slots := frame_slots (v := popped v) (s := s) h top
  refine ⟨⟨?_,?_,ex.live.trans closing.live,fun i => (ex.saved i).trans (slots i)⟩,
    ex.memory,ex.status.trans closing.status⟩
  · rw [ex.stack,closing.stack]
    exact BitVec.sub_add_cancel _ _
  · rw [ex.pc,show v.sp + 2168 = v.sp + 2160 + 8 by bv_omega]
    exact slots 1

end Discv5.Init.ARM64
