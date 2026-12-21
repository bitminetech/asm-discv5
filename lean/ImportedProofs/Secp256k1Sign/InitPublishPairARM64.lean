import ImportedProofs.Secp256k1Sign.InitCommittedARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 35000
set_option maxHeartbeats 2100000

variable {s t : State} {f : Frame} {e : Edge} {l : LinkLayout} {a b : Config}

theorem At.public_copy (h : At f s (site e)) (k : At f t (site e))
    (dst : s.readReg64 .x0 = t.readReg64 .x0) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (len : s.readReg64 .x2 = t.readReg64 .x2) :
    Copy.ARM64.PublicEq (invoke l f e s) (invoke l f e t) := by
  exact ⟨rfl,dst,src,congrArg BitVec.toNat len,h.stack.trans k.stack.symm,
    (h.link (l := l)).trans (k.link (l := l)).symm⟩

theorem Committing.pair (h : Committing f s a) (k : Committing f t b)
    (left : Copy.ARM64.Entry (invoke l f .publish s))
    (right : Copy.ARM64.Entry (invoke l f .publish t)) :
    ∃ u v tr, Copied 2096 (invoke l f .publish s) u tr ∧
      Copied 2096 (invoke l f .publish t) v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

theorem At.public_zero (h : At f s (site e)) (k : At f t (site e))
    (dst : s.readReg64 .x0 = t.readReg64 .x0)
    (len : s.readReg64 .x1 = t.readReg64 .x1) :
    Zero.ARM64.PublicEq (invoke l f e s) (invoke l f e t) := by
  exact ⟨rfl,dst,congrArg BitVec.toNat len,h.stack.trans k.stack.symm,
    (h.link (l := l)).trans (k.link (l := l)).symm⟩

theorem Clearing.pair (h : Clearing f s a) (k : Clearing f t b)
    (left : Zero.ARM64.Entry (invoke l f .clear s))
    (right : Zero.ARM64.Entry (invoke l f .clear t)) :
    ∃ u v tr, Zeroed 243296 (invoke l f .clear s) u tr ∧
      Zeroed 243296 (invoke l f .clear t) v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

end Discv5.Init.ARM64
