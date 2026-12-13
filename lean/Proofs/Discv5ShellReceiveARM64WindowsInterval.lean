import Proofs.Discv5ShellReceiveARM64WindowsPacket
import Proofs.Discv5ShellReceiveWindowsWords
import Proofs.Discv5CloserARM64

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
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
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem subtract_high (a b : Address) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  let flags := Discv5.Model.Closer.ARM64.compareFlags a b
  change (flags.c && !flags.z) = _
  have carry : flags.c = decide (b.toNat ≤ a.toNat) :=
    Discv5.Model.Closer.ARM64.compare_carry a b
  have zero : flags.z = decide (a = b) :=
    Discv5.Model.Closer.ARM64.compare_zero a b
  rw [carry, zero]
  by_cases same : a = b
  · subst b
    simp
  · have different : a.toNat ≠ b.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    simp only [same, decide_false, Bool.not_false, Bool.and_true]
    congr 1
    exact propext (by omega)

theorem subtract_carry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) :=
  Discv5.Model.Closer.ARM64.compare_carry a b

private theorem subtract_low (a b : Address) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2) = _
  rw [subtract_carry]
  by_cases earlier : a.toNat < b.toNat
  · simp [earlier, Nat.not_le.mpr earlier]
  · simp [earlier, Nat.le_of_not_gt earlier]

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

private def intervalState (base : Address) (s : State) : Nat → State
  | 0 => s
  | i + 1 => (program base).evalInst intervalInstructions[i]! (intervalState base s i)

private theorem interval_shape (base : Address) (s : State) (i : Nat) (fit : i ≤ 6) :
    let t := intervalState base s i
    t.pc = s.pc + BitVec.ofNat 64 (4 * i) ∧ t.status = s.status ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.readReg64 (r 19) = s.readReg64 (r 19) ∧
      t.readReg64 (r 20) = s.readReg64 (r 20) ∧ t.readReg64 (r 21) = s.readReg64 (r 21) := by
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intervalState, intervalInstructions, Program.evalInst, execInstWithSvc, execAddSubShift,
      execCondSelect, execLogicalImm, execLogicalShift, evalAddSub, evalLogical, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.readReg64, State.readReg, RegFile.write, RegFile.read, BitVec.add_assoc]

private theorem interval_instruction (i : Fin 6) :
    let slot : Slot := ⟨11 + i.val, by change 11 + i.val < 79; have := i.isLt; omega⟩
    decode words[slot.val] = some intervalInstructions[i.val]! ∧
      ∀ (s : State) (owner : State), AccessLoan owner s intervalInstructions[i.val]! := by
  intro slot
  have which : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
    have := i.isLt
    omega
  obtain ⟨i, hi⟩ := i
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp [slot]; decide +kernel +revert, fun _ _ => by constructor <;> simp [intervalInstructions, observe]⟩

theorem calculate_interval_replay {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s) (live : s.status = .Running)
    (pc : s.pc = pcAt owner.pc ⟨11, by decide⟩) :
    let next := calculateInterval owner.pc s
    ∃ trace, Replay api owner socket s none trace [] next none ∧ trace.length = 6 ∧
      next.pc = pcAt owner.pc ⟨17, by decide⟩ ∧ next.status = .Running ∧ next.mem = s.mem ∧
      next.sp = s.sp ∧ next.readReg64 (r 19) = s.readReg64 (r 19) ∧
      next.readReg64 (r 20) = s.readReg64 (r 20) ∧ next.readReg64 (r 21) = s.readReg64 (r 21) := by
  have run (i : Nat) (fit : i ≤ 6) : ∃ trace,
      Replay api owner socket s none trace [] (intervalState owner.pc s i) none ∧ trace.length = i := by
    induction i with
    | zero => exact ⟨[], .done _ _, rfl⟩
    | succ n ih =>
      let slot : Slot := ⟨11+n, by change 11+n < 79; omega⟩
      obtain ⟨dec, loan⟩ := interval_instruction ⟨n, by omega⟩
      obtain ⟨cur, running, mem, _⟩ := interval_shape owner.pc s n (by omega)
      have nextPC : (intervalState owner.pc s n).pc = pcAt owner.pc slot := by
        rw [cur, pc]
        simp [slot, pcAt, Nat.mul_add, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc, Nat.mul_comm]
      obtain ⟨one, step, size⟩ := arithmetic_step entry (frame_same_memory mem.symm stable)
        (running.trans live) slot nextPC dec (loan _ _) rfl
      obtain ⟨earlier, replay, len⟩ := ih (by omega)
      exact ⟨earlier ++ one, replay.append step, by simp [len, size]⟩
  obtain ⟨trace, replay, length⟩ := run 6 (by decide)
  obtain ⟨act, running, mem, sp, context, deadline, output⟩ := interval_shape owner.pc s 6 (by decide)
  have lastPC : (intervalState owner.pc s 6).pc = pcAt owner.pc ⟨17, by decide⟩ := by
    rw [act, pc]
    simp [pcAt, BitVec.add_assoc]
  exact ⟨trace, replay, length, lastPC, running.trans live, mem, sp, context, deadline, output⟩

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
    exact subtract_carry a b
  change s.regs.regs 23#5 = 0#64 at initial
  by_cases due : (s.regs.regs 9#5).toNat ≤ (s.regs.regs 0#5).toNat <;>
    simp [confirmDeadline, compareSample, skipRetry, setRetry, skipErrorCall, Program.evalInst,
      execInstWithSvc, execAddSubShift, execMoveWide, evalAddSub, shiftVal, shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
      RegFile.write, State.setPState, State.advancePC, State.setPC, compare, due, initial,
      BitVec.add_assoc]

theorem confirm_deadline_replay {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (initial : s.readReg64 (r 23) = 0)
    (pc : s.pc = pcAt owner.pc ⟨61, by decide⟩) :
    let next := confirmDeadline owner.pc s
    ∃ trace, Replay api owner socket s none trace [] next none ∧ trace.length ≤ 4 ∧
      next.mem = s.mem ∧ next.status = .Running ∧ next.sp = s.sp ∧
      next.readReg64 (r 21) = s.readReg64 (r 21) ∧
      next.readReg64 (r 23) =
        (if (s.readReg64 (r 9)).toNat ≤ (s.readReg64 .x0).toNat then 0 else 1237) ∧
      next.pc = pcAt owner.pc ⟨67, by decide⟩ := by
  let p := program owner.pc
  let a := p.evalInst compareSample s
  let b := p.evalInst skipRetry a
  let c := p.evalInst setRetry b
  let w := p.evalInst skipErrorCall c
  have aPC : a.pc = pcAt owner.pc ⟨62, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have aLive : a.status = .Running := live
  have aFrame : Frame owner a := frame_same_memory rfl stable
  obtain ⟨_, stepA, sizeA⟩ := arithmetic_step entry stable live ⟨61, by decide⟩ pc
    (instr := compareSample) (by decide +kernel) (by constructor <;> simp [compareSample, observe])
    (show p.evalInst compareSample s = a from rfl)
  obtain ⟨_, stepB, sizeB⟩ := arithmetic_step entry aFrame aLive ⟨62, by decide⟩ aPC
    (instr := skipRetry) (by decide +kernel) (by constructor <;> simp [skipRetry, observe])
    (show p.evalInst skipRetry a = b from rfl)
  let next := confirmDeadline owner.pc s
  have semantic := confirm_deadline owner.pc s initial
  have endPC : next.pc = pcAt owner.pc ⟨67, by decide⟩ := by
    change (confirmDeadline owner.pc s).pc = _
    rw [semantic.2, pc]
    simp [pcAt, BitVec.add_assoc]
  have path : ∃ trace, Replay api owner socket s none trace [] next none ∧ trace.length ≤ 4 ∧
      next.mem = s.mem ∧ next.status = .Running ∧ next.sp = s.sp ∧
      next.readReg64 (r 21) = s.readReg64 (r 21) := by
    cases due : ConditionHolds .CS a.pstate
    · have bState : b = a.advancePC := by
        change (if ConditionHolds .CS a.pstate then a.setPC (a.pc + 20) else a.advancePC) = _
        rw [due]
        rfl
      have bPC : b.pc = pcAt owner.pc ⟨63, by decide⟩ := by
        rw [bState]
        change a.pc + 4#64 = _
        rw [aPC]
        simp [pcAt, BitVec.add_assoc]
      have bFrame : Frame owner b := by rw [bState]; exact aFrame
      have bLive : b.status = .Running := by rw [bState]; exact aLive
      obtain ⟨_, stepC, sizeC⟩ := arithmetic_step entry bFrame bLive ⟨63, by decide⟩ bPC
        (instr := setRetry) (by decide +kernel) (by constructor <;> simp [setRetry, observe])
        (show p.evalInst setRetry b = c from rfl)
      have cPC : c.pc = pcAt owner.pc ⟨64, by decide⟩ := by
        change b.pc + 4#64 = _
        rw [bPC]
        simp [pcAt, BitVec.add_assoc]
      have cFrame : Frame owner c := bFrame
      have cLive : c.status = .Running := bLive
      obtain ⟨_, stepW, sizeW⟩ := arithmetic_step entry cFrame cLive ⟨64, by decide⟩ cPC
        (instr := skipErrorCall) (by decide +kernel) (by constructor <;> simp [skipErrorCall, observe])
        (show p.evalInst skipErrorCall c = w from rfl)
      have done : next = w := by
        change (if ConditionHolds .CS a.pstate then b else w) = w
        simp [due]
      rw [done]
      refine ⟨_, ((stepA.append stepB).append stepC).append stepW, by simp [sizeA, sizeB, sizeC, sizeW],
        ?_, cLive, ?_, ?_⟩
      · change b.mem = s.mem
        rw [bState]
        rfl
      · change b.sp = s.sp
        rw [bState]
        rfl
      · change b.readReg64 (r 21) = _
        rw [bState]
        rfl
    · have bState : b = a.setPC (a.pc + 20) := by
        change (if ConditionHolds .CS a.pstate then a.setPC (a.pc + 20) else a.advancePC) = _
        rw [due]
        rfl
      have done : next = b := by
        change (if ConditionHolds .CS a.pstate then b else w) = b
        simp [due]
      rw [done]
      refine ⟨_, stepA.append stepB, by simp [sizeA, sizeB], ?_, ?_, ?_, ?_⟩ <;>
        rw [bState] <;> first | rfl | exact live
  obtain ⟨trace, replay, count, memory, running, sp, output⟩ := path
  exact ⟨trace, replay, count, memory, running, sp, output, semantic.1, endPC⟩

end Discv5.ShellReceive.ARM64.Windows
