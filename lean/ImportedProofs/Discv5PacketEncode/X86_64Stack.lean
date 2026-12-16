import ImportedProofs.Discv5PacketEncode.Areas
import Proofs.AES128CTR.X86WrapperBaseline
import Proofs.AES128GCMAE.X86Equal

namespace Discv5.PacketEncode.X86_64
open X86
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Exact regions from the pinned native AES wrappers at their call-entry SP. -/
theorem crypto_stack {f : Frame} (v : f.Valid) (arch : f.isa = .x86_64)
    (s : Cpu) (sp : (s.regs.get .rsp) = f.childSP) :
    Crypto.AES128GCMAE.X86_64.callStack s = f.gcm ∧
    Crypto.AES128CTR.X86_64.wrapperAllocation s = f.ctr ∧
    1536 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat % 16 = 8 ∧
    Crypto.AES128GCMAE.X86_64.returnSlot s = f.childLink := by
  obtain ⟨gcm,ctr,slot⟩ := v.callee_slots
  obtain ⟨_,_,_,aligned,available⟩ := v.call_alignment
  have g : f.gcmSize = 1536 := by simp [Frame.gcmSize,arch]
  have c : f.ctrDepth = 1424 := by simp [Frame.ctrDepth,arch]
  have l : f.linkSize = 8 := by simp [Frame.linkSize,arch]
  rw [g] at gcm available
  rw [c,l] at ctr
  rw [l] at aligned
  refine ⟨?_,?_,sp.symm ▸ available,sp.symm ▸ aligned,?_⟩
  · unfold Crypto.AES128GCMAE.X86_64.callStack
    rw [sp,gcm]
    rfl
  · change (⟨s.regs.get .rsp - 48#64 - 712#64 - 664#64,1432⟩ : Region) = _
    rw [sp,ctr, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · unfold Crypto.AES128GCMAE.X86_64.returnSlot
    rw [sp,← slot]
    have same : f.childLink.bytes = 8 := l
    exact congrArg (fun n => (⟨f.childLink.base,n⟩ : Region)) same.symm

end Discv5.PacketEncode.X86_64
