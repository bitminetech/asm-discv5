import Proofs.Discv5ShellClockARM64LinuxPositive
import Proofs.Discv5ShellClockARM64LinuxRandomBytes

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem ready_pointer {s child : State} (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    (readyRandom s child).readReg64 .x0 = destination s + 8#64 := by
  change (randomReady (storedTime s child)).readReg64 .x0 = _
  rw [(random_arguments (storedTime s child)).2.1]
  change child.readReg64 (.gpr 19) + 8#64 = _
  rw [(child_saved_registers abi).2.1]

theorem time_entropy_disjoint (base : Address) (j : Nat) (hj : j < 8) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (base + 8#64) 32 (base + BitVec.ofNat 64 j) := by
  rintro ⟨i, hi, eq⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show 8 + i < 2^64 by omega)] at values
  omega

theorem random_output {s child : State} (random : RandomReply)
    (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    (afterRandom s child random).mem.read64 (destination s) = child.readReg64 .x0 ∧
    ∀ i < random.bytes.length,
      (afterRandom s child random).mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  have pointer := ready_pointer abi
  have store : (storedTime s child).mem.read64 (destination s) = child.readReg64 .x0 := by
    change ((positiveBranch s child).mem.write64 ((positiveBranch s child).readReg64 (.gpr 19))
      ((positiveBranch s child).readReg64 .x0)).read64 (destination s) = _
    change (child.mem.write64 (child.readReg64 (.gpr 19)) (child.readReg64 .x0)).read64 (destination s) = _
    rw [(child_saved_registers abi).2.1]
    exact Discv5.Bucket.ARM64.read64_write64 _ _ _
  constructor
  · change (randomMemory random (readyRandom s child).mem ((readyRandom s child).readReg64 .x0)).read64 _ = _
    have same : (randomMemory random (readyRandom s child).mem ((readyRandom s child).readReg64 .x0)).read64 (destination s) =
        (readyRandom s child).mem.read64 (destination s) := by
      apply Discv5.ENREndpoint.ARM64.read64_same
      intro j hj
      apply (random_memory_frame random _ _).1
      rw [pointer]
      exact time_entropy_disjoint (destination s) j hj
    exact same.trans store
  · intro i inside
    change (randomMemory random (readyRandom s child).mem ((readyRandom s child).readReg64 .x0)).read8 _ = _
    rw [pointer]
    exact random_memory_byte random _ _ i inside

theorem final_random_output {s child : State} (random : RandomReply)
    (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    (returnState (exitStart s child random)).mem.read64 (destination s) = child.readReg64 .x0 ∧
    ∀ i < random.bytes.length,
      (returnState (exitStart s child random)).mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  have memory : (returnState (exitStart s child random)).mem = (afterRandom s child random).mem := exit_memory s child random
  rw [memory]
  exact random_output random abi

theorem positive_reference_run (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) (nonzero : Discv5.ShellNow.reference clock.reply ≠ 0#64) :
    ∃ t trace, Completed s clock random t trace ∧
      t.readReg64 .x0 = (if random.full then 0#64 else 8#64) ∧
      (random.full → t.mem.read64 (destination s) = Discv5.ShellNow.reference clock.reply ∧
        ∀ i < random.bytes.length, t.mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec) ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ trace.length ≤ 41 := by
  obtain ⟨child, events, trace, done, abi, result, run, status, pc, sp, _, bound, _, _, _⟩ := positive_run callee entry clock random nonzero
  refine ⟨returnState (exitStart s child random), trace, run, status, ?_, pc, sp, bound⟩
  intro _
  have output := final_random_output random abi
  exact ⟨output.1.trans result, output.2⟩

theorem reference_exists (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion) (random : RandomReply) :
    ∃ t trace, Completed s clock random t trace ∧ Result s t clock.reply random ∧ t.pc = continuation s ∧ t.sp = s.sp ∧ trace.length ≤ 41 := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, trace, done, abi, result, run, status, pc, sp, _, _, _, bound⟩ := clock_zero_run callee entry clock random zero
    refine ⟨returnState (child.setPC (sitePC s.pc 18)), trace, run, ?_, pc, sp, bound⟩
    simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero] using status
  · obtain ⟨t, trace, run, status, output, pc, sp, bound⟩ := positive_reference_run callee entry clock random zero
    refine ⟨t, trace, run, ?_, pc, sp, bound⟩
    by_cases full : random.full
    · have result := output full
      simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] using And.intro (by simpa [full] using status) result
    · simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] using status

end Discv5.ShellClock.ARM64.Linux
