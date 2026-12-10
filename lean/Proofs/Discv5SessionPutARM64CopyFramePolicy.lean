import Proofs.Discv5SessionPutARM64CopyView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Code and byte spans that must survive earlier checked calls before a
32-byte copy is entered. -/
structure CopyFramePolicy (pc ret dst src : Address) (untouched : Address → Prop) : Prop where
  source : ∀ i < 32, untouched (src+BitVec.ofNat 64 i)
  destination : ∀ i < 32, untouched (dst+BitVec.ofNat 64 i)
  returnCode : ∀ i < 4, untouched (ret+BitVec.ofNat 64 i)
  code : ∀ (i : Fin 12) j, j < 4 → untouched (pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)

theorem copy_frame_of_policy (s : State) (pc ret dst src : Address) (untouched : Address → Prop)
    (h : CopyFramePolicy pc ret dst src untouched)
    (hpc : s.pc = pc) (hret : Discv5.Copy.ARM64.continuation s = ret)
    (hdst : s.readReg64 .x0 = dst) (hsrc : s.readReg64 .x1 = src)
    (hsize : Discv5.Copy.ARM64.size s = 32) :
    (∀ i < Discv5.Copy.ARM64.size s, untouched (s.readReg64 .x1+BitVec.ofNat 64 i)) ∧
    (∀ i < Discv5.Copy.ARM64.size s, untouched (s.readReg64 .x0+BitVec.ofNat 64 i)) ∧
    (∀ i < 4, untouched (Discv5.Copy.ARM64.continuation s+BitVec.ofNat 64 i)) ∧
    (∀ (i : Fin 12) j, j < 4 → untouched (s.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) := by
  simpa only [hpc,hret,hdst,hsrc,hsize] using ⟨h.source,h.destination,h.returnCode,h.code⟩
end Discv5.SessionPut.ARM64
