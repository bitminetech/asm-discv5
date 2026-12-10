import Proofs.Discv5SessionPutARM64WriteFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem distinct_words (slot : Address) (i j : Nat) (ifit : i+8 ≤ 112) (jfit : j+8 ≤ 112)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) : ∀ k < 8,
      ¬Discv5.Zero.ARM64.Within (slot+BitVec.ofNat 64 j) 8 ((slot+BitVec.ofNat 64 i)+BitVec.ofNat 64 k) := by
  intro k hk ⟨l,hl,eq⟩
  have ii : (BitVec.ofNat 64 i).toNat = i := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have jj : (BitVec.ofNat 64 j).toNat = j := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  have kk : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)]
  have ll : (BitVec.ofNat 64 l).toNat = l := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l < 2^64)]
  bv_omega

theorem scalar_readback (s : State) :
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+64#64) =
      saturatedMarker ((counterMem s).read64 (s.readReg64 (.gpr 28)+24#64)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+104#64) = 0#64 := by
  constructor
  · exact Discv5.Bucket.ARM64.read64_write64 _ _ _
  · unfold finalWriteMem counterMem
    rw [Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _
      (distinct_words _ 104 64 (by decide) (by decide) (by decide)),
      Discv5.Bucket.ARM64.read64_write64]
end Discv5.SessionPut.ARM64
