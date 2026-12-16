import ImportedProofs.Discv5PacketEncode.Areas
import Proofs.AES128CTR.RISCV64WrapperBaseline
import Proofs.AES128GCMAE.RISCVEqual

namespace Discv5.PacketEncode.RISCV64
open Crypto.RISCV64
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Exact regions from the pinned native AES wrappers at their call-entry SP. -/
theorem crypto_stack {f : Frame} (v : f.Valid) (arch : f.isa = .riscv64)
    (s : CPU) (sp : (s.reg 2#5) = f.childSP) :
    Crypto.AES128GCMAE.RISCV64.callStack s = f.gcm ∧
    Crypto.AES128CTR.RISCV64.wrapperAllocation s = f.ctr ∧
    1600 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat % 16 = 0 := by
  obtain ⟨gcm,ctr,slot⟩ := v.callee_slots
  obtain ⟨_,_,_,aligned,available⟩ := v.call_alignment
  have g : f.gcmSize = 1600 := by simp [Frame.gcmSize,arch]
  have c : f.ctrDepth = 1488 := by simp [Frame.ctrDepth,arch]
  have l : f.linkSize = 0 := by simp [Frame.linkSize,arch]
  rw [g] at gcm available
  rw [c,l] at ctr
  rw [l] at aligned
  refine ⟨?_,?_,sp.symm ▸ available,sp.symm ▸ aligned⟩
  · unfold Crypto.AES128GCMAE.RISCV64.callStack
    rw [sp,gcm]
    rfl
  · unfold Crypto.AES128CTR.RISCV64.wrapperAllocation
    rw [sp,ctr]
    rfl

end Discv5.PacketEncode.RISCV64
