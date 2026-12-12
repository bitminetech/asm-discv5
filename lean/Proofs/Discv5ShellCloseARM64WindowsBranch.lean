import Models.Discv5ShellCloseARM64Windows

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Completion Lifecycle)

set_option maxHeartbeats 1000000

theorem status_branch_instruction :
    instructions[13]! = .cbz .W32 true .x0 36 ∧
    instructions[19]! = .cbz .W32 true .x0 24 := by decide +kernel

theorem statusBranch (base : Address) (s : State) (delta : Address) (result : BitVec 32)
    (value : (s.readReg64 .x0).truncate 32 = result) :
    (program base).evalInst (.cbz .W32 true .x0 delta) s =
      if result = 0 then s.advancePC else s.setPC (s.pc + delta) := by
  change (if (s.readReg .W32 .x0 == 0#64) != true then s.setPC (s.pc + delta)
    else s.advancePC) = _
  change (if ((((s.readReg64 .x0).truncate 32).zeroExtend 64) == 0#64) != true
    then s.setPC (s.pc + delta) else s.advancePC) = _
  rw [value]
  by_cases zero : result = 0#32
  · simp [zero]
  · have wide : result.zeroExtend 64 ≠ 0#64 := by
      intro h
      apply zero
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
        congrArg BitVec.toNat h
    rw [beq_eq_false_iff_ne.mpr wide]
    exact (if_neg (show ¬ result = (0 : BitVec 32) from zero)).symm

theorem closeCompletionBranch (base : Address) (s : State) (reply : ReturnState) :
    (program base).evalInst instructions[13]! (reply.finish s) =
      if reply.completion.result = 0 then (reply.finish s).advancePC
      else (reply.finish s).setPC ((reply.finish s).pc + 36) := by
  rw [status_branch_instruction.1]
  exact statusBranch base _ 36 _ (native_result reply s)

theorem cleanupCompletionBranch (base : Address) (s : State) (reply : ReturnState) :
    (program base).evalInst instructions[19]! (reply.finish s) =
      if reply.completion.result = 0 then (reply.finish s).advancePC
      else (reply.finish s).setPC ((reply.finish s).pc + 24) := by
  rw [status_branch_instruction.2]
  exact statusBranch base _ 24 _ (native_result reply s)

theorem lifecycleComparison (life : Lifecycle) :
    ConditionHolds .HI (AddWithCarry64 life.encoding (~~~1#64) true).2 =
      (life == .socketUnknown || life == .startupUnknown) := by
  cases life <;> decide +kernel

theorem socketSentinelCompare (handle : Address) :
    (AddWithCarry64 handle 1 false).2.z = (handle == -1#64) := by
  change (((0#65 + (1#65 + handle.zeroExtend 65)).truncate 64) == 0#64) = (handle == -1#64)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.setWidth_add]
  bv_omega

end Discv5.ShellClose.ARM64.Windows
