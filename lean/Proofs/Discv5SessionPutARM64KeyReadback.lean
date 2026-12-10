import Proofs.Discv5SessionPutARM64ScalarReadback
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem read_other (m : Memory) (slot v : Address) (i j : Nat) (ifit : i+8 ≤ 112) (jfit : j+8 ≤ 112)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.write64 (slot+BitVec.ofNat 64 j) v).read64 (slot+BitVec.ofNat 64 i) = m.read64 (slot+BitVec.ofNat 64 i) :=
  Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ (distinct_words slot i j ifit jfit apart)

theorem key_readback (s : State) :
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+72#64) = s.mem.read64 (s.readReg64 (.gpr 21)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+80#64) = s.mem.read64 (s.readReg64 (.gpr 21)+8#64) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+88#64) = (firstKeyMem s).read64 (s.readReg64 (.gpr 22)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+96#64) = (firstKeyMem s).read64 (s.readReg64 (.gpr 22)+8#64) := by
  simp only [finalWriteMem,counterMem,secondKeyMem,firstKeyMem,BitVec.add_assoc,
    show 72#64+8#64 = 80#64 by decide, show 88#64+8#64 = 96#64 by decide]
  repeat constructor <;>
    repeat first
      | rw [read_other _ _ _ 72 64 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 72 104 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 72 96 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 72 88 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 72 80 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 80 64 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 80 104 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 80 96 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 80 88 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 88 64 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 88 104 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 88 96 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 96 64 (by decide) (by decide) (by decide)]
      | rw [read_other _ _ _ 96 104 (by decide) (by decide) (by decide)]
      | rw [Discv5.Bucket.ARM64.read64_write64]
end Discv5.SessionPut.ARM64
