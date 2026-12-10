import Proofs.Discv5SessionPutARM64KeyReadback
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem second_key_source_stable (s : State)
    (apart : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) :
    ∀ j < 2, (firstKeyMem s).read64 (s.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)) =
      s.mem.read64 (s.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)) := by
  intro j hj
  unfold firstKeyMem
  have a72 := fun k hk => apart j hj k hk 72 (by simp)
  have a80 := fun k hk => apart j hj k hk 80 (by simp)
  have e : s.readReg64 (.gpr 23)+72#64+8#64 = s.readReg64 (.gpr 23)+80#64 := by bv_omega
  rw [e, Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a80,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a72]

theorem clock_source_stable (s : State)
    (apart : ∀ k < 8, ∀ off ∈ [72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) :
    (counterMem s).read64 (s.readReg64 (.gpr 28)+24#64) = s.mem.read64 (s.readReg64 (.gpr 28)+24#64) := by
  have a72 := fun k hk => apart k hk 72 (by simp)
  have a80 := fun k hk => apart k hk 80 (by simp)
  have a88 := fun k hk => apart k hk 88 (by simp)
  have a96 := fun k hk => apart k hk 96 (by simp)
  have a104 := fun k hk => apart k hk 104 (by simp)
  have e80 : s.readReg64 (.gpr 23)+72#64+8#64 = s.readReg64 (.gpr 23)+80#64 := by bv_omega
  have e96 : s.readReg64 (.gpr 23)+88#64+8#64 = s.readReg64 (.gpr 23)+96#64 := by bv_omega
  unfold counterMem secondKeyMem firstKeyMem
  rw [e96, e80, Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a104,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a96,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a88,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a80,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a72]
end Discv5.SessionPut.ARM64
