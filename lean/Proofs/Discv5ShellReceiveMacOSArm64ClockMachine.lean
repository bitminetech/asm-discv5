import Proofs.Discv5ShellReceiveMacOSArm64ABI
import Proofs.Discv5ShellReceiveMacOSArm64ClockPlan
import Proofs.Discv5IPLANARM64

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def horizonBlock : List Instr :=
  [.ldr .W32 .W32 false (.gpr 9) (.Offset .sp 220),
   .moveWide .W64 .MOVZ (.gpr 10) 0x4240 0,
   .moveWide .W64 .MOVK (.gpr 10) 15 16,
   .dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 10) .xzr,
   .moveWide .W64 .MOVN (.gpr 9) 0 0,
   .dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10)]

theorem horizon_bytes : ((Linked.words.drop (52 / 4)).take 6).map decode =
    horizonBlock.map some := by decide +kernel

theorem horizon_load (base : Address) (s : State) (params : ClockInputs)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + 220) 4 = true)
    (denominator : s.mem.read32 (s.sp + 220) = params.denominator) :
    (linkedProgram base).evalInst (.ldr .W32 .W32 false (.gpr 9) (.Offset .sp 220)) s =
      (s.writeReg32 (.gpr 9) params.denominator).advancePC := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead (s.sp + 220) 4) then _ else _) = _
    rw [readable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    have value : s.mem.read32 (s.readReg64 .sp + 220) = params.denominator := denominator
    rw [value]
    simp [State.writeReg, State.writeReg32, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

set_option maxHeartbeats 1200000 in
theorem horizon_output (base : Address) (s : State) (params : ClockInputs)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + 220) 4 = true)
    (denominator : s.mem.read32 (s.sp + 220) = params.denominator) :
    let t := horizonBlock.foldl (fun t i => (linkedProgram base).evalInst i t) s
    t.pc = s.pc + 24 ∧ t.status = s.status ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.readReg64 (.gpr 9) = params.high ∧ t.readReg64 (.gpr 10) = params.units ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have load := horizon_load base s params aligned readable denominator
  have positive : params.units ≠ 0 := by
    intro empty
    have zero := congrArg BitVec.toNat empty
    rw [units_exact] at zero
    have unitsPositive := Nat.mul_pos params.denominatorPositive (by decide : 0 < 1000000)
    exact Nat.ne_of_gt unitsPositive zero
  simp only [horizonBlock, List.foldl_cons, List.foldl_nil, load]
  simp [Program.evalInst, execInstWithSvc, execMoveWide,
    State.writeReg, State.writeReg32, State.writeReg64, State.readReg, State.readReg64,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.reduceAdd,
    ClockInputs.high]
  refine ⟨?_, rfl⟩
  exact if_neg positive

theorem subtraction_carry (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  let sum : BitVec 65 := 1 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)
  have total : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have fitsA := a.isLt
    have fitsB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_not]
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - 1 - b.toNat < 2^65),
      Nat.mod_eq_of_lt (by omega : a.toNat < 2^65)]
    change (1 + ((2^64 - 1 - b.toNat + a.toNat) % 2^65)) % 2^65 = _
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, total]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have fitsB := b.isLt
  omega

theorem compare_unsigned_hi (a b : Address) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  unfold ConditionHolds
  rw [subtraction_carry, Discv5.IPLAN.ARM64.cmp64_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  have same : a.toNat = b.toNat ↔ a = b := ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  constructor
  · rintro ⟨less, ne⟩
    have distinct : a.toNat ≠ b.toNat := fun h => ne (same.mp h)
    omega
  · intro less
    exact ⟨Nat.le_of_lt less, fun h => (Nat.ne_of_lt less) (same.mpr h).symm⟩

theorem compare_unsigned_ls (a b : Address) :
    ConditionHolds .LS (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat ≤ b.toNat) := by
  change (!ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2) = _
  rw [compare_unsigned_hi, ← decide_not]
  simp only [Nat.not_lt]

def clockCompare (lhs rhs : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr lhs) (.gpr rhs) .LSL 0

theorem horizon_guard_bytes : ((Linked.words.drop 19).take 4).map decode =
    [some (clockCompare 23 9), some (.bCond .HI 584),
      some (clockCompare 23 22), some (.bCond .LS 584)] := by decide +kernel

private theorem compare_instruction (base : Address) (s : State) (lhs rhs : BitVec 5) :
    (linkedProgram base).evalInst (clockCompare lhs rhs) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr lhs)) (~~~(s.readReg64 (.gpr rhs))) true).2).advancePC := by
  simp [clockCompare, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, shiftVal,
    shift64, State.writeReg, State.writeReg64, BitVec.shiftLeft_zero]

theorem branch_after_compare (base : Address) (s : State)
    (lhs rhs : BitVec 5) (cond : CondCode) (offset : Address) :
    let tested := (s.setPState (AddWithCarry64 (s.readReg64 (.gpr lhs))
      (~~~(s.readReg64 (.gpr rhs))) true).2).advancePC
    (linkedProgram base).evalInst (.bCond cond offset)
        ((linkedProgram base).evalInst (clockCompare lhs rhs) s) =
      tested.setPC (if ConditionHolds cond
        (AddWithCarry64 (s.readReg64 (.gpr lhs)) (~~~(s.readReg64 (.gpr rhs))) true).2
        then s.pc + (4 + offset) else s.pc + 8) := by
  rw [compare_instruction]
  dsimp only
  split <;> simp only [Program.evalInst, execInstWithSvc, State.advancePC, State.setPState, State.setPC,
    BitVec.add_assoc] <;> simp_all

theorem clock_guard_dispatch (base : Address) (s : State) :
    let p := linkedProgram base
    let beyond := p.evalInst (.bCond .HI 584) (p.evalInst (clockCompare 23 9) s)
    let out := if (s.readReg64 (.gpr 9)).toNat < (s.readReg64 (.gpr 23)).toNat then beyond
      else p.evalInst (.bCond .LS 584) (p.evalInst (clockCompare 23 22) beyond)
    out.pc = if (s.readReg64 (.gpr 9)).toNat < (s.readReg64 (.gpr 23)).toNat then s.pc + 588
      else if (s.readReg64 (.gpr 23)).toNat ≤ (s.readReg64 (.gpr 22)).toNat then s.pc + 596 else s.pc + 16 := by
  dsimp only
  rw [branch_after_compare, compare_unsigned_hi]
  by_cases beyond : (s.readReg64 (.gpr 9)).toNat < (s.readReg64 (.gpr 23)).toNat
  · simp only [beyond, decide_true, if_true]
    rfl
  · simp only [beyond, decide_false, Bool.false_eq_true, if_false]
    rw [branch_after_compare, compare_unsigned_ls]
    change (if decide ((s.readReg64 (.gpr 23)).toNat ≤ (s.readReg64 (.gpr 22)).toNat)
      then s.pc + 8 + (4 + 584) else s.pc + 8 + 8) = _
    simp only [decide_eq_true_eq, BitVec.add_assoc, BitVec.reduceAdd]
    rfl

def sampledRawBlock : List Instr :=
  [.ldp .W32 false (.gpr 9) (.gpr 10) (.Offset .sp 216),
   .moveWide .W64 .MOVZ (.gpr 11) 0x4240 0,
   .moveWide .W64 .MOVK (.gpr 11) 15 16,
   .dataProc3 .W64 .MADD (.gpr 10) (.gpr 10) (.gpr 11) .xzr,
   .dataProc3 .W64 .MADD (.gpr 11) .x0 (.gpr 9) .xzr,
   .dataProc2 .W64 .UDIV (.gpr 12) (.gpr 11) (.gpr 10)]

theorem sampled_raw_bytes : ((Linked.words.drop (96 / 4)).take 6).map decode =
    sampledRawBlock.map some := by decide +kernel

theorem sample_load (base : Address) (s : State) (params : ClockInputs)
    (aligned : s.spAligned = true)
    (numRead : s.mem.canRead (s.sp + 216) 4 = true)
    (denRead : s.mem.canRead (s.sp + 220) 4 = true)
    (numValue : s.mem.read32 (s.sp + 216) = params.numerator)
    (denValue : s.mem.read32 (s.sp + 220) = params.denominator) :
    (linkedProgram base).evalInst (.ldp .W32 false (.gpr 9) (.gpr 10) (.Offset .sp 216)) s =
      ((s.writeReg32 (.gpr 9) params.numerator).writeReg32 (.gpr 10) params.denominator).advancePC := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead (s.sp + 216) 4 && s.mem.canRead (s.sp + 216 + 4) 4)
      then _ else _) = _
    have denReadAdjusted : s.mem.canRead (s.sp + (216 + 4)) 4 = true := denRead
    rw [BitVec.add_assoc, numRead, denReadAdjusted]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    have n : s.mem.read32 (s.readReg64 .sp + 216) = params.numerator := numValue
    have d : s.mem.read32 (s.readReg64 .sp + 216 + 4#64) = params.denominator := by
      rw [BitVec.add_assoc]
      exact denValue
    rw [n, d]
    simp [State.writeReg, State.writeReg32, BitVec.truncate, BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le]

set_option maxHeartbeats 1600000 in
theorem sampled_raw_output (base : Address) (s : State) (params : ClockInputs)
    (aligned : s.spAligned = true)
    (numRead : s.mem.canRead (s.sp + 216) 4 = true)
    (denRead : s.mem.canRead (s.sp + 220) 4 = true)
    (numValue : s.mem.read32 (s.sp + 216) = params.numerator)
    (denValue : s.mem.read32 (s.sp + 220) = params.denominator) :
    let t := sampledRawBlock.foldl (fun t i => (linkedProgram base).evalInst i t) s
    t.pc = s.pc + 24 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
       t.readReg64 (.gpr 9) = params.numerator.zeroExtend 64 ∧
       t.readReg64 (.gpr 10) = params.units ∧
       t.readReg64 (.gpr 11) = params.raw (s.readReg64 .x0) ∧
       t.readReg64 (.gpr 12) = params.raw (s.readReg64 .x0) / params.units ∧
       t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
       t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have positive : params.units ≠ 0 := by
    intro empty
    have zero := congrArg BitVec.toNat empty
    rw [units_exact] at zero
    exact Nat.ne_of_gt (Nat.mul_pos params.denominatorPositive (by decide : 0 < 1000000)) zero
  have readPair := sample_load base s params aligned numRead denRead numValue denValue
  simp only [sampledRawBlock, List.foldl_cons, List.foldl_nil, readPair]
  simp [Program.evalInst, execInstWithSvc, execMoveWide,
    State.writeReg, State.writeReg32, State.writeReg64, State.readReg, State.readReg64,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.reduceAdd,
    ClockInputs.raw]
  change params.units = params.units ∧
    (if params.units = 0 then 0 else params.raw (s.readReg64 .x0) / params.units) =
      params.raw (s.readReg64 .x0) / params.units
  exact ⟨rfl, if_neg positive⟩

def futureCompare : Instr := clockCompare 12 22
def targetMultiply : Instr := .dataProc3 .W64 .MADD (.gpr 23) (.gpr 23) (.gpr 10) .xzr
def gapSubtract : Instr := .addSubShift .W64 .SUBS (.gpr 11) (.gpr 23) (.gpr 11) .LSL 0

theorem future_guard_bytes : ((Linked.words.drop (120 / 4)).take 5).map decode =
    [some futureCompare, some (.bCond .CC 548), some targetMultiply, some gapSubtract,
     some (.bCond .LS 536)] := by decide +kernel

theorem sample_wrap_dispatch (base : Address) (s : State) :
    let p := linkedProgram base
    let t := p.evalInst (.bCond .CC 548) (p.evalInst futureCompare s)
    t.pc = if (s.readReg64 (.gpr 12)).toNat < (s.readReg64 (.gpr 22)).toNat
      then s.pc + 552 else s.pc + 8 := by
  dsimp only [futureCompare]
  rw [branch_after_compare]
  change (if !((AddWithCarry64 (s.readReg64 (.gpr 12)) (~~~(s.readReg64 (.gpr 22))) true).2.c)
      then s.pc + (4 + 548) else s.pc + 8) = _
  simp only [subtraction_carry, ← decide_not, Nat.not_le, decide_eq_true_eq, BitVec.reduceAdd]
  rfl

set_option maxHeartbeats 2400000 in
theorem gap_dispatch (base : Address) (s : State) :
    let p := linkedProgram base
    let threshold := s.readReg64 (.gpr 23) * s.readReg64 (.gpr 10)
    let raw := s.readReg64 (.gpr 11)
    let t := p.evalInst (.bCond .LS 536) (p.evalInst gapSubtract (p.evalInst targetMultiply s))
    t.pc = (if threshold.toNat ≤ raw.toNat then s.pc + 544 else s.pc + 12) ∧
      t.readReg64 (.gpr 11) = threshold - raw ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  have expect (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
    have fitsA := a.isLt
    have fitsB := b.isLt
    omega
  simp [targetMultiply, gapSubtract, Program.evalInst, execInstWithSvc, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, State.setPC, RegFile.read, RegFile.write,
    BitVec.add_assoc, BitVec.reduceAdd, compare_unsigned_ls, expect]
  split <;> simp_all

end Discv5.ShellReceive.MacOS.ARM64
