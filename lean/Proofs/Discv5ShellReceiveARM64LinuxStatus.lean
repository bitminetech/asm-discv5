import Proofs.Discv5ShellReceiveARM64LinuxFirstPoll

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def checkedErrno (t : State) : State :=
  (t.setPState (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2).advancePC

theorem errno_carry (raw : Address) :
    (AddWithCarry64 raw 4095#64 false).2.c = decide (2 ^ 64 ≤ raw.toNat + 4095) := by
  let sum : BitVec 65 := (4095#64).zeroExtend 65 + raw.zeroExtend 65
  have sumNat : sum.toNat = 4095 + raw.toNat := by
    have bound := raw.isLt
    simp only [sum, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (0#65 + sum).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide, sumNat, Nat.add_comm]

theorem errno_positive {n : Nat} (nonzero : 0 < n) (bound : n ≤ 4095) :
    (AddWithCarry64 (-BitVec.ofNat 64 n) 4095#64 false).2.c = true := by
  rw [errno_carry, decide_eq_true_eq, BitVec.toNat_neg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64)]
  omega

theorem errno_clear {n : Nat} (bound : n ≤ 1280) :
    (AddWithCarry64 (BitVec.ofNat 64 n) 4095#64 false).2.c = false := by
  rw [errno_carry, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  omega

theorem check_errno {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    {i : Slot} (pc : t.pc = pcAt s.pc i)
    (encoding : decoded i = some (.addSubImm .W64 .ADDS .xzr .x0 4095 false)) :
    ∃ trace, Replay s t trace [] (checkedErrno t) ∧ trace.length = 1 := by
  have step : (userProgram s.pc).evalInst (.addSubImm .W64 .ADDS .xzr .x0 4095 false) t =
      checkedErrno t := rfl
  exact ⟨_, retire e stable pc running encoding (by decide) step, rfl⟩

def conditionDest (t : State) (condition : CondCode) (offset : Address) : Address :=
  if ConditionHolds condition t.pstate then t.pc + offset else t.pc + 4

theorem conditional {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    {i : Slot} (pc : t.pc = pcAt s.pc i) (condition : CondCode) (offset : Address)
    (encoding : decoded i = some (.bCond condition offset)) {dest : Address}
    (target : conditionDest t condition offset = dest) :
    ∃ trace, Replay s t trace [] (t.setPC dest) ∧ trace.length = 1 := by
  have step : (userProgram s.pc).evalInst (.bCond condition offset) t = t.setPC dest := by
    rw [← target]
    unfold conditionDest
    change (if ConditionHolds condition t.pstate then t.setPC (t.pc + offset) else t.advancePC) = _
    split <;> rfl
  exact ⟨_, retire e stable pc running encoding (by intro impossible; cases impossible) step, rfl⟩

def cbDest (t : State) (nonzero : Bool) (reg : Reg) (offset : Address) : Address :=
  if (if nonzero then (t.readReg64 reg == 0#64) != true else t.readReg64 reg == 0#64) then t.pc + offset else t.pc + 4

theorem compare_branch {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    {i : Slot} (pc : t.pc = pcAt s.pc i) (nonzero : Bool) (reg : Reg) (offset : Address)
    (encoding : decoded i = some (.cbz .W64 nonzero reg offset)) {dest : Address}
    (target : cbDest t nonzero reg offset = dest) :
    ∃ trace, Replay s t trace [] (t.setPC dest) ∧ trace.length = 1 := by
  have step : (userProgram s.pc).evalInst (.cbz .W64 nonzero reg offset) t = t.setPC dest := by
    rw [← target]
    unfold cbDest
    change (if (if nonzero then (t.readReg64 reg == 0#64) != true else t.readReg64 reg == 0#64) then t.setPC (t.pc + offset) else t.advancePC) = _
    split <;> split <;> rfl
  exact ⟨_, retire e stable pc running encoding (by intro impossible; cases impossible) step, rfl⟩

end Discv5.ShellReceive.ARM64.Linux
