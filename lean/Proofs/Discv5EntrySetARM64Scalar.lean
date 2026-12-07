import Proofs.Discv5EntrySetARM64ScanBounds

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)

private theorem scalar_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst : BitVec 5) (value : Address) (op : Instr)
    (enc : instructions[i.val]! = op)
    (effect : (program initial.pc).evalInst op s = writeAt s dst value (s.pc + 4#64))
    (silent : observe s op = ⟨s.pc, none, none⟩)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst value (sitePC initial.pc next)) := by
  have step : (program initial.pc).evalInst instructions[i.val]! s = writeAt s dst value (sitePC initial.pc next) := by
    rw [enc]
    rw [effect, pc, advance]
  have run := retire_body entry i loaded live pc step
  rwa [enc, silent, pc] at run

theorem multiply_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst lhs rhs : BitVec 5)
    (enc : instructions[i.val]! = .dataProc3 .W64 .MADD (.gpr dst) (.gpr lhs) (.gpr rhs) .xzr)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (s.readReg64 (.gpr lhs) * s.readReg64 (.gpr rhs)) (sitePC initial.pc next)) := by
  apply scalar_at entry loaded live pc dst _ _ enc _ rfl advance
  change execInstWithSvc noSyscalls (.dataProc3 .W64 .MADD (.gpr dst) (.gpr lhs) (.gpr rhs) .xzr) s = _
  simp [execInstWithSvc, State.readReg64, State.writeReg, State.advancePC, State.setPC, writeAt]
  rfl

theorem add_register_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst lhs rhs : BitVec 5)
    (enc : instructions[i.val]! = .addSubShift .W64 .ADD (.gpr dst) (.gpr lhs) (.gpr rhs) .LSL 0)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (s.readReg64 (.gpr lhs) + s.readReg64 (.gpr rhs)) (sitePC initial.pc next)) := by
  apply scalar_at entry loaded live pc dst _ _ enc _ rfl advance
  change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr dst) (.gpr lhs) (.gpr rhs) .LSL 0) s = _
  simp [execInstWithSvc, evalAddSub, AddWithCarry64, shiftVal, shift64, State.readReg, State.writeReg,
    State.advancePC, State.setPC, writeAt, BitVec.setWidth_add, BitVec.add_comm]
  exact BitVec.add_comm _ _

theorem add_immediate_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst src : BitVec 5) (value : BitVec 12)
    (enc : instructions[i.val]! = .addSubImm .W64 .ADD (.gpr dst) (.gpr src) value false)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (s.readReg64 (.gpr src) + value.zeroExtend 64) (sitePC initial.pc next)) := by
  apply scalar_at entry loaded live pc dst _ _ enc _ rfl advance
  change (Discv5.Bucket.ARM64.program initial.pc).evalInst
    (.addSubImm .W64 .ADD (.gpr dst) (.gpr src) value false) s = _
  exact Discv5.Bucket.ARM64.add_imm _ _ _ _ _

theorem sub_immediate_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (dst src : BitVec 5) (value : BitVec 12)
    (enc : instructions[i.val]! = .addSubImm .W64 .SUB (.gpr dst) (.gpr src) value false)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      (writeAt s dst (s.readReg64 (.gpr src) - value.zeroExtend 64) (sitePC initial.pc next)) := by
  apply scalar_at entry loaded live pc dst _ _ enc _ rfl advance
  have subtract (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change (s.writeReg64 (.gpr dst) (AddWithCarry64 (s.readReg64 (.gpr src))
    (~~~ value.zeroExtend 64) true).1).advancePC = _
  rw [subtract]
  rfl

theorem jump_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i) (offset : Address)
    (enc : instructions[i.val]! = .b offset)
    (target : sitePC initial.pc i + offset = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i] (s.setPC (sitePC initial.pc next)) := by
  have step : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc next) := by
    rw [enc]
    change s.setPC (s.pc + offset) = _
    rw [pc, target]
  have run := retire_body entry i loaded live pc step
  rw [enc] at run
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, none, none⟩] _ at run
  rwa [pc] at run

end Discv5.EntrySet.ARM64
