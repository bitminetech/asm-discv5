import Models.Discv5ShellReceiveX86_64WindowsReplay
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.WindowsWait (nonnegativeDelta pollIntervalWord)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def subtract : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
private def skipClear : Instr := ⟨.jcc .ae 3, 2⟩
private def clear : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def loadCap : Instr := ⟨.mov .d (.reg .rax) (.imm 0x7fffffff), 5⟩
private def compareCap : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩
private def selectCap : Instr := ⟨.cmov .a .q .r8 (.reg .rax), 4⟩
private def saveCap : Instr := ⟨.mov .d (.reg .r14) (.reg .r8), 3⟩

theorem intervalDecode :
    ((chunks.drop 13).take 7).map decode =
      [subtract, skipClear, clear, loadCap, compareCap, selectCap, saveCap].map some := by
  decide +kernel

private theorem full_mask (x : Val) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

theorem interval_subtract (s : Cpu) (live : s.ms = none) :
    let u := step subtract s
    u.regs.r8 = s.regs.r8 - s.regs.rcx ∧
    u.flags.cf = decide (s.regs.r8.toNat < s.regs.rcx.toNat) ∧
    u.rip = s.rip + 3 ∧ u.ms = none := by
  simp [subtract, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Flags.subResult, Flags.sub, Flags.subCF,
    Value.trunc, Value.uval, Size.mask, full_mask]

theorem interval_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2 + 3) = true) :
    step skipClear s =
      { s with rip := if s.flags.cf then s.rip + 2 else s.rip + 2 + 3 } := by
  rw [skipClear, step_jcc .ae 3 live (fun _ => target)]
  cases h : s.flags.cf <;> simp [Cc.eval, h]

theorem interval_clear (s : Cpu) (live : s.ms = none) :
    (step clear s).regs.r8 = 0 ∧ (step clear s).ms = none := by
  simp [clear, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

private theorem cap_condition (x : Val) :
    Cc.a.eval (Flags.sub .q x 2147483647#64 f) = decide (2147483647 < x.toNat) := by
  have full : Size.q.mask = BitVec.allOnes 64 := rfl
  have zero : Value.isZero .q (x - 2147483647#64) = (x == 2147483647#64) := by
    have hm (a : Val) : a &&& Size.q.mask = a := by
      rw [full, BitVec.and_allOnes]
    apply Bool.eq_iff_iff.mpr
    simp only [Value.isZero, Value.trunc, hm, beq_iff_eq, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add]
    bv_decide
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.uval, Value.trunc, full, BitVec.and_allOnes, zero]
  rcases Nat.lt_trichotomy x.toNat 2147483647 with h | h | h
  · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
  · have same : x = 2147483647#64 := BitVec.eq_of_toNat_eq h
    subst x
    decide
  · have diff : x ≠ 2147483647#64 := by
      intro same
      subst x
      exact (by decide : ¬ 2147483647 < (2147483647#64).toNat) h
    simp [h, Nat.not_lt.mpr (Nat.le_of_lt h), diff]

private theorem cap_mask (x : Val) :
    x &&& 4294967295#64 &&& 4294967295#64 =
      (x.truncate 32).zeroExtend 64 := by
  bv_decide

private theorem cap_load (s : Cpu) (live : s.ms = none) :
    step loadCap s = { s with regs := { s.regs with rax := 0x7fffffff }, rip := s.rip + 5 } := by
  rw [loadCap, step_mov_reg_imm .d .rax 0x7fffffff live]
  rfl

private theorem cap_compare (s : Cpu) (live : s.ms = none) :
    step compareCap s = { s with
      flags := Flags.sub .q s.regs.r8 s.regs.rax s.flags
      rip := s.rip + 3 } := by
  simp [compareCap, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get]

private theorem cap_select (s : Cpu) (live : s.ms = none) :
    step selectCap s = { s with regs := { s.regs with
      r8 := if Cc.a.eval s.flags then s.regs.rax else s.regs.r8 }, rip := s.rip + 4 } := by
  simp [selectCap, step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readOperand, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full_mask]

private theorem cap_save (s : Cpu) (live : s.ms = none) :
    step saveCap s = { s with regs := { s.regs with
      r14 := (s.regs.r8.truncate 32).zeroExtend 64 }, rip := s.rip + 3 } := by
  simp [saveCap, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, cap_mask]

def calculateCap (s : Cpu) : Cpu :=
  step saveCap (step selectCap (step compareCap (step loadCap s)))

theorem interval_cap (s : Cpu) (live : s.ms = none) :
    let timeout := if maxPollInterval < s.regs.r8.toNat then 0x7fffffff else s.regs.r8
    (calculateCap s).regs.r8 = timeout ∧
      (calculateCap s).regs.r14 = (timeout.truncate 32).zeroExtend 64 := by
  simp [calculateCap, cap_load, cap_compare, cap_select, cap_save, live, cap_condition,
    maxPollInterval]

/-- The deadline and first clock sample are in R8 and RCX on entry to
this sequence. The only branch skips the clearing instruction when the
unsigned subtract does not borrow. -/
def calculateInterval (s : Cpu) : Cpu :=
  let subtracted := step subtract s
  let branched := step skipClear subtracted
  calculateCap (if subtracted.flags.cf then step clear branched else branched)

theorem interval_registers (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 3 + 2 + 3) = true) :
    let timeout := pollIntervalWord s.regs.r8 s.regs.rcx
    (calculateInterval s).regs.r8 = timeout ∧
      (calculateInterval s).regs.r14 = (timeout.truncate 32).zeroExtend 64 := by
  let u := step subtract s
  have h := interval_subtract s live
  change u.regs.r8 = _ ∧ u.flags.cf = _ ∧ u.rip = _ ∧ u.ms = none at h
  obtain ⟨difference, borrow, pc, liveU⟩ := h
  let v := step skipClear u
  have branch : v = { u with rip := if u.flags.cf then u.rip + 2 else u.rip + 2 + 3 } :=
    interval_branch u liveU (by rw [pc]; exact target)
  have ready : v.ms = none := by rw [branch]; exact liveU
  let delta := if u.flags.cf then step clear v else v
  change (calculateCap delta).regs.r8 = _ ∧ (calculateCap delta).regs.r14 = _
  have deltaLive : delta.ms = none := by
    unfold delta
    split
    · exact (interval_clear v ready).2
    · exact ready
  have deltaWord : delta.regs.r8 = nonnegativeDelta s.regs.r8 s.regs.rcx := by
    unfold delta nonnegativeDelta
    by_cases underflow : s.regs.r8.toNat < s.regs.rcx.toNat
    · simpa [borrow, underflow] using (interval_clear v ready).1
    · simpa [borrow, underflow, branch] using difference
  simpa [pollIntervalWord, maxPollInterval, deltaWord] using interval_cap delta deltaLive

private def compareSample : Instr :=
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp}), 4⟩
private def skipRetry : Instr := ⟨.jcc .ae 16, 2⟩
private def setRetry : Instr := ⟨.mov .d (.reg .r13) (.imm 1237), 6⟩
private def skipErrorCall : Instr := ⟨.jmp (.rel 8), 2⟩

theorem confirmDecode :
    ((chunks.drop 64).take 4).map decode =
      [compareSample, skipRetry, setRetry, skipErrorCall].map some := by
  decide +kernel

def confirmDeadline (s : Cpu) : Cpu :=
  let compared := step compareSample s
  let branched := step skipRetry compared
  if compared.flags.cf then step skipErrorCall (step setRetry branched) else branched

/-- The confirmation reads the stable deadline through RBP and compares
it with the second precise clock sample in RAX. R13 begins with zero. -/
theorem confirm_deadline (s : Cpu) (live : s.ms = none) (initial : s.regs.r13 = 0)
    (target : canonical (s.rip + 22) = true) :
    let result := confirmDeadline s
    result.regs.r13 =
      (if (s.mem.readSize .q s.regs.rbp).toNat ≤ s.regs.rax.toNat then 0 else 1237) ∧
    result.rip = s.rip + 22 := by
  let compared := step compareSample s
  have cmp : compared = {s with
      flags := Flags.sub .q s.regs.rax (s.mem.readSize .q s.regs.rbp) s.flags
      rip := s.rip + 4} := by
    simp [compared, compareSample, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]
  have carry : compared.flags.cf =
      decide (s.regs.rax.toNat < (s.mem.readSize .q s.regs.rbp).toNat) := by
    rw [cmp]
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, full_mask]
  have comparedLive : compared.ms = none := by rw [cmp]; exact live
  have branchTarget : canonical (compared.rip + 2 + 16) = true := by
    rw [cmp]
    simpa [BitVec.add_assoc] using target
  unfold confirmDeadline
  change (if compared.flags.cf then step skipErrorCall (step setRetry (step skipRetry compared))
          else step skipRetry compared).regs.r13 = _ ∧
    (if compared.flags.cf then step skipErrorCall (step setRetry (step skipRetry compared))
          else step skipRetry compared).rip = _
  rw [skipRetry, step_jcc .ae 16 comparedLive (fun _ => branchTarget)]
  by_cases due : (s.mem.readSize .q s.regs.rbp).toNat ≤ s.regs.rax.toNat
  · have noCarry : compared.flags.cf = false := by simp [carry, Nat.not_lt.mpr due]
    simp only [Cc.eval, noCarry, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    simp [cmp, due, initial, BitVec.add_assoc]
  · have early := Nat.lt_of_not_ge due
    have moved (t : Cpu) (liveT : t.ms = none) :
        step setRetry t = {t with regs := {t.regs with r13 := 1237}, rip := t.rip + 6} := by
      rw [setRetry, step_mov_reg_imm .d .r13 1237 liveT]
      rfl
    have earlyCarry : compared.flags.cf = true := by simp [carry, early]
    simp only [Cc.eval, earlyCarry, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [cmp]
    simp only [moved, live]
    have jump (t : Cpu) (liveT : t.ms = none)
        (canon : canonical (t.rip + 2 + 8) = true) :
        step skipErrorCall t = {t with rip := t.rip + 2 + 8} := by
      rw [skipErrorCall, step_jmp_rel 8 liveT canon]
      rfl
    rw [jump]
    · simp [due, BitVec.add_assoc]
    · rfl
    · simpa [BitVec.add_assoc] using target

end Discv5.ShellReceive.X86_64.Windows
