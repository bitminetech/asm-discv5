import ImportedProofs.Discv5MessageDecrypt.X86_64.Code
import X86.Theorems

namespace Discv5.MessageDecrypt.X86_64

open X86

def subtractCounts : Instr := ⟨.bin .sub .q (.reg .r15) (.reg .r14), 3⟩
def borrowBranch : Instr := ⟨.jcc .b 92, 2⟩
def compareMinimum : Instr := ⟨.bin .cmp .q (.reg .r15) (.imm 17), 4⟩
def shortBranch : Instr := ⟨.jcc .b 86, 2⟩
def compareMaximum : Instr := ⟨.bin .cmp .q (.reg .r15) (.imm 1304), 7⟩
def longBranch : Instr := ⟨.jcc .a 77, 2⟩

set_option cbv.warning false in
theorem decoded_guard :
    [41, 44, 46, 50, 52, 59].map (decode archive) =
      [subtractCounts, borrowBranch, compareMinimum, shortBranch, compareMaximum, longBranch].map some :=
  by cbv

def executeGuard (s : Cpu) : Cpu :=
  let subtract := step subtractCounts s
  let borrow := step borrowBranch subtract
  if Cc.b.eval subtract.flags then borrow else
    let lower := step compareMinimum borrow
    let short := step shortBranch lower
    if Cc.b.eval lower.flags then short else
      step longBranch (step compareMaximum short)

theorem borrow_flag (a b : Val) (flags : Flags) :
    Cc.b.eval (Flags.sub .q a b flags) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

private theorem above_flag (a b : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q a b flags) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult,
    Value.uval, Value.isZero, Value.trunc_q]
  by_cases same : a = b
  · subst b
    simp [BitVec.sub_self]
  · have ne : a - b ≠ 0#64 := by
      intro h
      apply same
      calc
        a = a - b + b := (BitVec.sub_add_cancel a b).symm
        _ = b := by rw [h, BitVec.zero_add]
    by_cases less : a.toNat < b.toNat
    · have notGreater : ¬b.toNat < a.toNat := Nat.not_lt_of_ge (Nat.le_of_lt less)
      simp [less, notGreater]
    · have different : a.toNat ≠ b.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
      have greater : b.toNat < a.toNat := by omega
      simp [less, greater, ne]

private theorem branch_state (s : Cpu) (condition : Cc) (delta : Val) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 2#64 + delta) = true) :
    step ⟨.jcc condition delta, 2⟩ s =
      {s with rip := if condition.eval s.flags then s.rip + 2#64 + delta else s.rip + 2#64} :=
  step_jcc (len := 2) condition delta live (fun _ => canonicalTarget)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem execute_guard_result (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 97#64) = true) :
    (executeGuard s).rip =
      if (s.regs.get .r15).toNat < (s.regs.get .r14).toNat ∨
        (s.regs.get .r15 - s.regs.get .r14).toNat < 17 ∨
        1304 < (s.regs.get .r15 - s.regs.get .r14).toNat
      then s.rip + 97#64 else s.rip + 20#64 := by
  have toNat_minimum : (17 : Val).toNat = 17 := rfl
  have toNat_maximum : (1304 : Val).toNat = 1304 := rfl
  unfold executeGuard
  rw [show step subtractCounts s =
      {s with
          regs := s.regs.set .r15 (s.regs.get .r15 - s.regs.get .r14)
          flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .r14) s.flags
          rip := s.rip + 3#64} by
    rw [subtractCounts, step_sub_reg_reg _ _ _ live]
    simp [Cpu.getReg, Flags.subResult, Value.trunc_q, Value.writeView]]
  simp only [borrow_flag]
  by_cases underflow : (s.regs.get .r15).toNat < (s.regs.get .r14).toNat
  · simp only [underflow, decide_true, if_true, true_or]
    rw [borrowBranch, branch_state]
    · simp only [borrow_flag, underflow, decide_true, if_true, BitVec.add_assoc]
      rfl
    · exact live
    · change canonical (s.rip + 3#64 + 2#64 + 92#64) = true
      simpa only [BitVec.add_assoc] using canonicalTarget
  · simp only [underflow, decide_false, Bool.false_eq_true, if_false, false_or]
    rw [borrowBranch, branch_state]
    · simp only [borrow_flag, underflow, decide_false, Bool.false_eq_true, if_false]
      rw [compareMinimum, step_cmp_reg_imm]
      · simp only [Cpu.getReg, Value.trunc_q, Regs.get_set_same, Bool.false_eq_true, if_false,
          borrow_flag, toNat_minimum, toNat_maximum]
        by_cases short : (s.regs.get .r15 - s.regs.get .r14).toNat < 17
        · simp only [short, decide_true, if_true, true_or]
          rw [shortBranch, branch_state]
          · simp only [borrow_flag, toNat_minimum, toNat_maximum, short,
              decide_true, if_true, BitVec.add_assoc]
            rfl
          · exact live
          · change canonical (s.rip + 3#64 + 2#64 + 4#64 + 2#64 + 86#64) = true
            simpa only [BitVec.add_assoc] using canonicalTarget
        · simp only [short, decide_false, Bool.false_eq_true, if_false, false_or]
          rw [shortBranch, branch_state]
          · simp only [borrow_flag, toNat_minimum, toNat_maximum, short,
              decide_false, Bool.false_eq_true, if_false]
            rw [compareMaximum, step_cmp_reg_imm]
            · rw [longBranch, branch_state]
              · simp only [Cpu.getReg, Value.trunc_q, Regs.get_set_same, Bool.false_eq_true, if_false,
                  above_flag, toNat_minimum, toNat_maximum, decide_eq_true_eq, BitVec.add_assoc]
                split <;> rfl
              · exact live
              · change canonical (s.rip + 3#64 + 2#64 + 4#64 + 2#64 + 7#64 + 2#64 + 77#64) = true
                simpa only [BitVec.add_assoc] using canonicalTarget
            · exact live
          · exact live
          · change canonical (s.rip + 3#64 + 2#64 + 4#64 + 2#64 + 86#64) = true
            simpa only [BitVec.add_assoc] using canonicalTarget
      · exact live
    · exact live
    · change canonical (s.rip + 3#64 + 2#64 + 92#64) = true
      simpa only [BitVec.add_assoc] using canonicalTarget

theorem execute_admissible_guard (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 97#64) = true)
    (countBounds : (s.regs.get .r14).toNat ≤ (s.regs.get .r15).toNat)
    (sealedBound : (s.regs.get .r15).toNat - (s.regs.get .r14).toNat ≤ 1217) :
    (executeGuard s).rip =
      if (s.regs.get .r15).toNat - (s.regs.get .r14).toNat < 17
      then s.rip + 97#64 else s.rip + 20#64 := by
  rw [execute_guard_result s live canonicalTarget, BitVec.toNat_sub_of_le countBounds]
  have noBorrow := Nat.not_lt_of_ge countBounds
  have notLong : ¬1304 < (s.regs.get .r15).toNat - (s.regs.get .r14).toNat := by omega
  simp [noBorrow, notLong]

end Discv5.MessageDecrypt.X86_64
