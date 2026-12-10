import Proofs.Discv5SessionPutARM64WriteReturn
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem write64_read_loan (m : Memory) (a v p : Address) (n : Nat)
    (h : m.canRead p n = true) : (m.write64 a v).canRead p n = true := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  exact Discv5.Bucket.ARM64.write_bytes_preserves_read m a p _ n h

theorem write64_write_loan (m : Memory) (a v p : Address) (n : Nat)
    (h : m.canWrite p n = true) : (m.write64 a v).canWrite p n = true := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  unfold Memory.canWrite at *
  rw [Discv5.Copy.ARM64.writeBytes_allPerm]
  exact h

theorem write_stage_loans (s : State)
    (secondRead0 : s.mem.canRead (s.readReg64 (.gpr 22)) 8 = true)
    (secondRead1 : s.mem.canRead (s.readReg64 (.gpr 22)+8#64) 8 = true)
    (write88 : s.mem.canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true)
    (write96 : s.mem.canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true)
    (write104 : s.mem.canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true)
    (clockRead : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (write64 : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true)
    (savedRead : ∀ j < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) :
    ((firstKeyMem s).canRead (s.readReg64 (.gpr 22)) 8 = true ∧
      (firstKeyMem s).canRead (s.readReg64 (.gpr 22)+8#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true) ∧
    (secondKeyMem s).canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true ∧
    (counterMem s).canRead (s.readReg64 (.gpr 28)+24#64) 8 = true ∧
    (counterMem s).canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true ∧
    (∀ j < 12, (finalWriteMem s).canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) := by
  simp only [firstKeyMem, secondKeyMem, counterMem, finalWriteMem]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try (intro j hj)
  all_goals repeat first | apply write64_read_loan | apply write64_write_loan
  all_goals first | assumption | exact savedRead j hj
end Discv5.SessionPut.ARM64
