import Models.Discv5ShellReceiveARM64WindowsReplay
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.WindowsWait (nonnegativeDelta pollIntervalWord)

private abbrev r : BitVec 5 → Reg := .gpr

private def intervalInstructions : List Instr :=
  [.addSubShift .W64 .SUBS .x2 (r 9) .x0 .LSL 0,
   .condSelect .W64 .CSEL .x2 .x2 .xzr .HI,
   .logicalImm .W64 .ORR (r 9) .xzr 0x7fffffff,
   .addSubShift .W64 .SUBS .xzr .x2 (r 9) .LSL 0,
   .condSelect .W64 .CSEL .x2 .x2 (r 9) .CC,
   .logicalShift .W32 .ORR (r 22) .xzr .x2 .LSL 0]

theorem intervalDecode :
    ((words.drop 11).take 6).map decode = intervalInstructions.map some := by
  decide +kernel

private theorem subtract_result (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  dsimp only [AddWithCarry64]
  bv_decide

private theorem subtract_high (a b : Address) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  change _ = decide (b < a)
  dsimp only [AddWithCarry64, ConditionHolds]
  bv_decide

private theorem subtract_low (a b : Address) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change _ = decide (a < b)
  dsimp only [AddWithCarry64, ConditionHolds]
  bv_decide

private theorem subtract_cap (a : Address) :
    ConditionHolds .CC (AddWithCarry64 a 18446744071562067968#64 true).2 =
      decide (a.toNat < 2147483647) := subtract_low a 0x7fffffff

private theorem highDelta (deadline now : Address) :
    (if now.toNat < deadline.toNat then deadline - now else 0) = nonnegativeDelta deadline now := by
  unfold nonnegativeDelta
  rcases Nat.lt_trichotomy now.toNat deadline.toNat with shorter | equal | longer
  · simp [shorter, Nat.not_lt.mpr (Nat.le_of_lt shorter)]
  · have same : now = deadline := BitVec.eq_of_toNat_eq equal
    rw [same]
    simp
  · simp [longer, Nat.not_lt.mpr (Nat.le_of_lt longer)]

private theorem lowCap (delta : Address) :
    (if delta.toNat < 2147483647 then delta else 0x7fffffff) =
      (if 2147483647 < delta.toNat then 0x7fffffff else delta) := by
  rcases Nat.lt_trichotomy delta.toNat 2147483647 with h | h | h
  · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
  · have same : delta = 0x7fffffff := BitVec.eq_of_toNat_eq h
    rw [same]
    simp
  · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- Evaluate the six decoded instructions between the deadline load and
the context load. X2 passes the capped Winsock timeout and W22 saves it
across WSAPoll. This lemma uses the actual A64 arithmetic semantics. -/
def calculateInterval (base : Address) (s : State) : State :=
  intervalInstructions.foldl (fun before instr => (program base).evalInst instr before) s

theorem interval_registers (base : Address) (s : State) :
    let result := calculateInterval base s
    let timeout := pollIntervalWord (s.readReg64 (r 9)) (s.readReg64 .x0)
    result.readReg64 .x2 = timeout ∧
    result.readReg64 (r 22) = (timeout.truncate 32).zeroExtend 64 := by
  simp [calculateInterval, intervalInstructions, Program.evalInst, execInstWithSvc,
    execAddSubShift, execCondSelect, execLogicalImm, execLogicalShift, evalAddSub,
    evalLogical, shiftVal, shift64, shift32, State.readReg, State.writeReg, State.readReg32, State.readReg64, State.writeReg64,
    State.setPState, State.advancePC, RegFile.read, RegFile.write, subtract_result,
    subtract_high, subtract_cap, pollIntervalWord, maxPollInterval]
  let deadline := s.regs.regs 9
  let now := s.regs.regs 0
  let raw := if now.toNat < deadline.toNat then deadline - now else 0#64
  let capped (d : Address) := if d.toNat < 2147483647 then d else 0x7fffffff
  let cap := nonnegativeDelta deadline now
  let expected := if 2147483647 < cap.toNat then 0x7fffffff else cap
  change capped raw = expected ∧
    BitVec.setWidth 64 (BitVec.setWidth 32 (capped raw)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 expected)
  have h : capped raw = expected := by
    have delta : raw = cap := highDelta deadline now
    rw [delta]
    exact lowCap cap
  exact ⟨h, congrArg (fun v => BitVec.setWidth 64 (BitVec.setWidth 32 v)) h⟩

private def compareSample : Instr := .addSubShift .W64 .SUBS .xzr .x0 (r 9) .LSL 0
private def skipRetry : Instr := .bCond .CS 20
private def setRetry : Instr := .moveWide .W32 .MOVZ (r 23) 1237 0
private def skipErrorCall : Instr := .b 12

theorem confirmDecode :
    ((words.drop 61).take 4).map decode =
      [compareSample, skipRetry, setRetry, skipErrorCall].map some := by
  decide +kernel

/-- The post-timeout confirmation uses the sampled clock word in X0 and
the original deadline in X9. X23 is the idle diagnostic, initially zero. -/
def confirmDeadline (base : Address) (s : State) : State :=
  let p := program base
  let compared := p.evalInst compareSample s
  let branched := p.evalInst skipRetry compared
  if ConditionHolds .CS compared.pstate then branched
  else p.evalInst skipErrorCall (p.evalInst setRetry branched)

set_option linter.unusedSimpArgs false in
theorem confirm_deadline (base : Address) (s : State) (initial : s.readReg64 (r 23) = 0) :
    let result := confirmDeadline base s
    result.readReg64 (r 23) =
      (if (s.readReg64 (r 9)).toNat ≤ (s.readReg64 .x0).toNat then 0 else 1237) ∧
    result.pc = s.pc + 24 := by
  have compare (a b : Address) :
      ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
    change _ = decide (b ≤ a)
    dsimp only [ConditionHolds, AddWithCarry64]
    bv_decide
  change s.regs.regs 23#5 = 0#64 at initial
  by_cases due : (s.regs.regs 9#5).toNat ≤ (s.regs.regs 0#5).toNat <;>
    simp [confirmDeadline, compareSample, skipRetry, setRetry, skipErrorCall, Program.evalInst,
      execInstWithSvc, execAddSubShift, execMoveWide, evalAddSub, shiftVal, shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
      RegFile.write, State.setPState, State.advancePC, State.setPC, compare, due, initial,
      BitVec.add_assoc]

end Discv5.ShellReceive.ARM64.Windows
