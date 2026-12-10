import Proofs.Discv5SessionPutARM64WriteLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem final_write_outside (s : State) (p : Address)
    (apart : ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 p) :
    (finalWriteMem s).cells p = s.mem.cells p := by
  have a64 := apart 64 (by simp)
  have a72 := apart 72 (by simp)
  have a80 := apart 80 (by simp)
  have a88 := apart 88 (by simp)
  have a96 := apart 96 (by simp)
  have a104 := apart 104 (by simp)
  have eq80 : s.readReg64 (.gpr 23)+72#64+8#64 = s.readReg64 (.gpr 23)+80#64 := by bv_omega
  have eq96 : s.readReg64 (.gpr 23)+88#64+8#64 = s.readReg64 (.gpr 23)+96#64 := by bv_omega
  unfold finalWriteMem counterMem secondKeyMem firstKeyMem
  rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ a64,
    Discv5.Bucket.ARM64.write64_outside _ _ _ _ a104,
    Discv5.Bucket.ARM64.write64_outside _ _ _ _ (eq96 ▸ a96),
    Discv5.Bucket.ARM64.write64_outside _ _ _ _ a88,
    Discv5.Bucket.ARM64.write64_outside _ _ _ _ (eq80 ▸ a80),
    Discv5.Bucket.ARM64.write64_outside _ _ _ _ a72]

theorem final_write_saved_words (s : State)
    (apart : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)) :
    ∀ j < 12, (finalWriteMem s).read64 (s.sp + BitVec.ofNat 64 (8*j)) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j)) := by
  intro j hj
  have same : ∀ k < 8, (finalWriteMem s).cells (s.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) = s.mem.cells (s.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) := by
    intro k hk
    exact final_write_outside s _ (apart j hj k hk)
  simp only [Memory.read64, Memory.read8]
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]
end Discv5.SessionPut.ARM64
