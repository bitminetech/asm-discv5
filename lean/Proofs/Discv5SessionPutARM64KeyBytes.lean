import Proofs.Discv5SessionPutARM64WordBytes
import Proofs.Discv5SessionPutARM64OriginalReadback
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem key_bytes_readback (s : State)
    (keyApart : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k))
    (clockApart : ∀ k < 8, ∀ off ∈ [72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) :
    Discv5.Copy.ARM64.readBytes (finalWriteMem s) (s.readReg64 (.gpr 23)+72#64) 16 =
      Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 21)) 16 ∧
    Discv5.Copy.ARM64.readBytes (finalWriteMem s) (s.readReg64 (.gpr 23)+88#64) 16 =
      Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 22)) 16 := by
  obtain ⟨k0,k1,k2,k3,_,_⟩ := original_readback s keyApart clockApart
  have e80 : s.readReg64 (.gpr 23)+72#64+8#64 = s.readReg64 (.gpr 23)+80#64 := by bv_omega
  have e96 : s.readReg64 (.gpr 23)+88#64+8#64 = s.readReg64 (.gpr 23)+96#64 := by bv_omega
  constructor <;> rw [show 16 = 8+8 by decide, Discv5.Copy.ARM64.readBytes_append, Discv5.Copy.ARM64.readBytes_append]
  · rw [e80, equal_word_bytes k0, equal_word_bytes k1]
  · rw [e96, equal_word_bytes k2, equal_word_bytes k3]
end Discv5.SessionPut.ARM64
