import Models.Discv5ShellCloseX86_64Windows
import X86.Theorems

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Completion Lifecycle)

def testResult : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩

theorem closeResultBytes :
    decode chunks[14]! = some testResult ∧ decode chunks[15]! = some ⟨.jcc .ne 33, 2⟩ :=
  by decide +kernel

theorem cleanupResultBytes :
    decode chunks[20]! = some testResult ∧ decode chunks[21]! = some ⟨.jcc .ne 20, 2⟩ :=
  by decide +kernel

def tested (s : Cpu) : Cpu :=
  let value := s.getReg .d .rax
  {s with
    flags := Flags.logic .d (Value.trunc .d (value &&& value)) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := s.rip + 2}

theorem test_retirement (s : Cpu) (running : s.ms = none) :
    step testResult s = tested s := by
  unfold testResult
  rw [step_test_reg_reg .d .rax .rax running]
  rfl

private theorem testLowBits (rax : Val) :
    (Value.trunc .d (Value.trunc .d rax &&& Value.trunc .d rax) &&& Size.mask .d == 0#64) =
      (rax.truncate 32 == 0#32) := by
  change ((rax &&& 4294967295#64) &&& (rax &&& 4294967295#64) &&& 4294967295#64 &&&
    4294967295#64 == 0#64) = (rax.truncate 32 == 0#32)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have mask : rax &&& 4294967295#64 = (rax.truncate 32).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    exact Nat.and_two_pow_sub_one_eq_mod rax.toNat 32
  rw [BitVec.and_self, BitVec.and_assoc, BitVec.and_self,
    BitVec.and_assoc, BitVec.and_self, mask]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
      congrArg BitVec.toNat h
  · intro h
    rw [h]
    rfl

theorem tested_zf (s : Cpu) :
    (tested s).flags.zf = (s.regs.rax.truncate 32 == 0#32) := by
  simpa only [tested, Cpu.getReg, Regs.get, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc] using
    (testLowBits s.regs.rax)

theorem statusBranch (s : Cpu) (reply : ReturnState) (delta : Val)
    (live : s.ms = none) (target : canonical ((tested (reply.finish s)).rip + 2 + delta) = true) :
    step ⟨.jcc .ne delta, 2⟩ (step testResult (reply.finish s)) =
      (tested (reply.finish s)).setRip
        (if reply.completion.result = 0 then (tested (reply.finish s)).rip + 2
        else (tested (reply.finish s)).rip + 2 + delta) := by
  have alive : (reply.finish s).ms = none := live
  rw [test_retirement _ alive]
  have testedAlive : (tested (reply.finish s)).ms = none := live
  rw [step_jcc .ne delta testedAlive (fun _ => target)]
  simp only [Cc.eval, tested_zf, native_result]
  by_cases ok : reply.completion.result = 0#32
  · simp [ok, Cpu.setRip]
  · have fail := beq_eq_false_iff_ne.mpr ok
    simp only [fail, Bool.not_false, if_true]
    rw [if_neg (show ¬ reply.completion.result = (0 : BitVec 32) from ok)]
    rfl

theorem lifecycleComparison (life : Lifecycle) (flags : Flags) :
    Cc.a.eval (Flags.sub .q life.encoding 1 flags) =
      (life == .socketUnknown || life == .startupUnknown) := by
  cases life <;> rfl

end Discv5.ShellClose.X86_64.Windows
