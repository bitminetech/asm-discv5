import Proofs.Discv5ShellClockARM64WindowsProgress
import Proofs.Discv5ShellClockARM64WindowsRandomBytes

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem time_entropy_disjoint (base : Address) (j : Nat) (hj : j < 8) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (base + 8#64) 32 (base + BitVec.ofNat 64 j) := by
  rintro ⟨i, hi, eq⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show 8 + i < 2^64 by omega)] at values
  omega

theorem random_output {s child : State} (rngAPI : Address) (random : RandomCompletion)
    (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    (afterRandom s child rngAPI random).mem.read64 (destination s) = child.readReg64 .x0 ∧
    ∀ i < random.bytes.length,
      (afterRandom s child rngAPI random).mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  have pointer := ready_pointer (s := s) abi
  have store : (storedTime s child).mem.read64 (destination s) = child.readReg64 .x0 := by
    change ((positiveBranch s child).mem.write64 ((positiveBranch s child).readReg64 (.gpr 19))
      ((positiveBranch s child).readReg64 .x0)).read64 (destination s) = _
    change (child.mem.write64 (child.readReg64 (.gpr 19)) (child.readReg64 .x0)).read64 (destination s) = _
    rw [(child_saved_registers abi).2.1]
    exact Discv5.Bucket.ARM64.read64_write64 _ _ _
  constructor
  · change (randomMemory random (storedTime s child).mem ((callRandom s child).readReg64 .x1)).read64 _ = _
    have same : (randomMemory random (storedTime s child).mem ((callRandom s child).readReg64 .x1)).read64 (destination s) =
        (storedTime s child).mem.read64 (destination s) := by
      apply Discv5.ENREndpoint.ARM64.read64_same
      intro j hj
      apply (random_memory_frame random _ _).1
      rw [pointer]
      exact time_entropy_disjoint (destination s) j hj
    exact same.trans store
  · intro i inside
    change (randomMemory random (storedTime s child).mem ((callRandom s child).readReg64 .x1)).read8 _ = _
    rw [pointer]
    exact random_memory_byte random _ _ i inside

theorem final_random_output {s child : State} (rngAPI : Address) (random : RandomCompletion)
    (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    (returnState (exitStart s child rngAPI random)).mem.read64 (destination s) = child.readReg64 .x0 ∧
    ∀ i < random.bytes.length,
      (returnState (exitStart s child rngAPI random)).mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  have memory : (returnState (exitStart s child rngAPI random)).mem = (afterRandom s child rngAPI random).mem := exit_memory s child rngAPI random
  rw [memory]
  exact random_output rngAPI random abi


theorem reference_all (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace) :
    t.readReg64 .x0 = (if random.status = 0#32 then 0#64 else 8#64) ∧
    (random.status = 0#32 → t.mem.read64 (destination s) = Discv5.ShellNow.ARM64.System.result .windows clock.value ∧
      ∀ i < random.bytes.length, t.mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec) ∧
    t.pc = continuation s ∧ t.sp = s.sp := by
  obtain ⟨child, events, actual, done, abi, result, canonical, status, pc, sp, _restored, _, _, _, _, _⟩ := complete_run callee entry clock random
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  refine ⟨status, ?_, pc, sp⟩
  intro _
  have output := final_random_output rngAPI random abi
  exact ⟨output.1.trans result, output.2⟩
end Discv5.ShellClock.ARM64.Windows
