import ImportedProofs.Discv5PacketEncode.Areas
import Proofs.AES128CTR.ARM64WrapperBaseline
import Proofs.AES128GCMAE.ARMEqual

namespace Discv5.PacketEncode.ARM64
open Arm64
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Exact regions from the pinned native AES wrappers at their call-entry SP. -/
theorem crypto_stack {f : Frame} (v : f.Valid) (arch : f.isa = .arm64)
    (s : State) (sp : s.sp = f.childSP) :
    Crypto.AES128GCMAE.ARM64.callStack s = f.gcm ∧
    Crypto.AES128CTR.ARM64.wrapperStackRegion s = f.ctr ∧
    1536 ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 := by
  obtain ⟨gcm,ctr,slot⟩ := v.callee_slots
  obtain ⟨_,_,_,aligned,available⟩ := v.call_alignment
  have g : f.gcmSize = 1536 := by simp [Frame.gcmSize,arch]
  have c : f.ctrDepth = 1424 := by simp [Frame.ctrDepth,arch]
  have l : f.linkSize = 0 := by simp [Frame.linkSize,arch]
  rw [g] at gcm available
  rw [c,l] at ctr
  rw [l] at aligned
  refine ⟨?_,?_,sp.symm ▸ available,sp.symm ▸ aligned⟩
  · unfold Crypto.AES128GCMAE.ARM64.callStack
    rw [sp,gcm]
    rfl
  · unfold Crypto.AES128CTR.ARM64.wrapperStackRegion
    rw [sp,ctr]
    rfl

end Discv5.PacketEncode.ARM64
