import ImportedProofs.Discv5ENRDecode.ARM64PairKey
import Proofs.Discv5EntrySetARM64Compare

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def pairOrderEntry (base : BitVec 64) (s : State) : State :=
  if s.readReg64 .x26 = 0 then s.setPC (base + 0x198)
  else ((s.writeReg64 .x16 (s.mem.read64 (s.sp + 96))).writeReg64 .x9 0).setPC (base + 0x160)

/-- The first key bypasses comparison. For later keys the saved width and the
zero comparison cursor are loaded into the native lexicographic loop. -/
theorem pairOrderEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x154) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (aligned : s.spAligned = true)
    (slot : s.readReg64 .x26 ≠ 0 → s.mem.canRead (s.sp + 96#64) 8 = true) :
    Steps (program base target) s (pairOrderEntry base s) := by
  have wa : instruction base target 85 = some (.cbz .W64 false .x26 0x44) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 86 = some (.ldr .W64 .X64 false .x16 (.Offset .sp 96)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 87 = some (.moveWide .W64 .MOVZ .x9 0 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have branch := stepLoaded (by decide) wa pc loaded live
  by_cases first : s.readReg64 .x26 = 0#64
  · have step : Step (program base target) s (pairOrderEntry base s) := by
      simpa [pairOrderEntry, Program.evalInst, execInstWithSvc, State.readReg, first, pc,
        BitVec.add_assoc] using branch
    exact .step step (.refl _)
  · let a := s.advancePC
    let b := (a.writeReg64 .x16 (s.mem.read64 (s.sp + 96))).advancePC
    let c := (b.writeReg64 .x9 0).advancePC
    have apc : a.pc = base + 0x158 := by simp [a, pc, BitVec.add_assoc]
    have bpc : b.pc = base + 0x15c := by simp [b, apc, BitVec.add_assoc]
    have sa : Step (program base target) s a := by
      simpa [Program.evalInst, execInstWithSvc, State.readReg, first, a] using branch
    have sb : Step (program base target) a b := by
      have step := stepLoaded (by decide) wb apc loaded live
      have aligned' : a.spAligned = true := aligned
      have grant : a.mem.canRead (a.sp + 96#64) 8 = true := slot first
      have value : a.mem.read64 (a.sp + 96#64) = s.mem.read64 (s.sp + 96) := rfl
      simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        aligned', grant, value, b, Reg.x16] using step
    have sc : Step (program base target) b c := by
      simpa [Program.evalInst, execInstWithSvc, execMoveWide, c] using
        stepLoaded (by decide) wc bpc loaded live
    have eq : c = pairOrderEntry base s := by
      simp [pairOrderEntry, c, b, a, first, State.advancePC, State.setPC, State.writeReg64,
        pc, BitVec.add_assoc]
    exact eq ▸ (show Steps (program base target) s c from .step sa (.step sb (.step sc (.refl c))))

private theorem compareRegisters (p : Program) (s : State) (a b : Reg) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr a b .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 a) (~~~s.readReg64 b) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64]

private theorem compareUnsignedHI (a b : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  simp only [ConditionHolds, Crypto.ARM64.Imported.carry64_sub_ge, subZero]
  by_cases eq : a = b
  · simp [eq]
  · have ne : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    have le : b.toNat ≤ a.toNat ↔ b.toNat < a.toNat := by omega
    simp [eq, le]

private theorem compareUnsignedCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  simp only [ConditionHolds, Crypto.ARM64.Imported.carry64_sub_ge]
  by_cases less : a.toNat < b.toNat
  · simp [less, Nat.not_le_of_gt less]
  · simp [less, Nat.le_of_not_gt less]

def pairOrderWidths (base : BitVec 64) (s : State) : State :=
  let cursor := s.readReg64 .x9
  let prev := s.readReg64 .x16
  let next := s.readReg64 .x15
  if cursor.toNat < prev.toNat then
    (s.setPState (AddWithCarry64 cursor (~~~next) true).2).setPC
      (base + if cursor.toNat < next.toNat then 0x17c else 0x494)
  else
    (s.setPState (AddWithCarry64 next (~~~prev) true).2).setPC
      (base + if prev.toNat < next.toNat then 0x198 else 0x494)

/-- The comparator decides prefix cases before loading any key byte.
Only when both widths exceed the cursor does it reach the two byte loads. -/
theorem pairOrderWidths_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x160) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairOrderWidths base s) := by
  let cursor := s.readReg64 .x9
  let prev := s.readReg64 .x16
  let next := s.readReg64 .x15
  let a := (s.setPState (AddWithCarry64 cursor (~~~prev) true).2).advancePC
  have wa : instruction base target 88 = some (.addSubShift .W64 .SUBS .xzr .x9 .x16 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 89 = some (.bCond .CC 0x10) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 90 = some (.addSubShift .W64 .SUBS .xzr .x15 .x16 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 91 = some (.bCond .HI 0x2c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 92 = some (.b 0x324) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 93 = some (.addSubShift .W64 .SUBS .xzr .x9 .x15 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wg : instruction base target 94 = some (.bCond .CS 0x31c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x164 := by simp [a, State.setPState, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have eval := compareRegisters (program base target) s .x9 .x16
    exact (show (program base target).evalInst _ s = a from eval) ▸ stepLoaded (by decide) wa pc loaded live
  have cc : ConditionHolds .CC a.pstate = decide (cursor.toNat < prev.toNat) :=
    compareUnsignedCC cursor prev
  have branch := stepLoaded (by decide) wb apc loaded live
  by_cases inPrev : cursor.toNat < prev.toNat
  · let b := a.setPC (base + 0x174)
    let c := (b.setPState (AddWithCarry64 cursor (~~~next) true).2).advancePC
    have sb : Step (program base target) a b := by
      simpa [Program.evalInst, execInstWithSvc, cc, inPrev, apc, b, BitVec.add_assoc] using branch
    have bpc : b.pc = base + 0x174 := rfl
    have cpc : c.pc = base + 0x178 := by simp [c, bpc, State.setPState, BitVec.add_assoc]
    have sc : Step (program base target) b c := by
      have eval := compareRegisters (program base target) b .x9 .x15
      exact (show (program base target).evalInst _ b = c from eval) ▸ stepLoaded (by decide) wf bpc loaded live
    have carry : c.pstate.c = decide (next.toNat ≤ cursor.toNat) :=
      Crypto.ARM64.Imported.carry64_sub_ge cursor next
    have jump := stepLoaded (by decide) wg cpc loaded live
    let t := c.setPC (base + if cursor.toNat < next.toNat then 0x17c else 0x494)
    have st : Step (program base target) c t := by
      by_cases inNext : cursor.toNat < next.toNat
      · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, carry, inNext,
          Nat.not_le_of_gt inNext, cpc, t, State.advancePC, BitVec.add_assoc] using jump
      · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, carry, inNext,
          Nat.le_of_not_gt inNext, cpc, t, BitVec.add_assoc] using jump
    have eq : t = pairOrderWidths base s := by
      have inPrev' : (s.readReg64 .x9).toNat < (s.readReg64 .x16).toNat := inPrev
      simp only [pairOrderWidths, if_pos inPrev', t, c, b, a,
        State.advancePC, State.setPC, State.setPState]
      rfl
    exact eq ▸ (show Steps (program base target) s t from .step sa (.step sb (.step sc (.step st (.refl t)))))
  · let b := a.advancePC
    let c := (b.setPState (AddWithCarry64 next (~~~prev) true).2).advancePC
    have sb : Step (program base target) a b := by
      simpa [Program.evalInst, execInstWithSvc, cc, inPrev, b] using branch
    have bpc : b.pc = base + 0x168 := by simp [b, apc, BitVec.add_assoc]
    have cpc : c.pc = base + 0x16c := by simp [c, bpc, State.setPState, BitVec.add_assoc]
    have sc : Step (program base target) b c := by
      have eval := compareRegisters (program base target) b .x15 .x16
      exact (show (program base target).evalInst _ b = c from eval) ▸ stepLoaded (by decide) wc bpc loaded live
    have hi : ConditionHolds .HI c.pstate = decide (prev.toNat < next.toNat) :=
      compareUnsignedHI next prev
    have jump := stepLoaded (by decide) wd cpc loaded live
    let t := c.setPC (base + if prev.toNat < next.toNat then 0x198 else 0x494)
    have remainder : Steps (program base target) c t := by
      by_cases longer : prev.toNat < next.toNat
      · have st : Step (program base target) c t := by
          simpa [Program.evalInst, execInstWithSvc, hi, longer, cpc, t, BitVec.add_assoc] using jump
        exact .step st (.refl t)
      · let d := c.advancePC
        have sd : Step (program base target) c d := by
          simpa [Program.evalInst, execInstWithSvc, hi, longer, d] using jump
        have dpc : d.pc = base + 0x170 := by simp [d, cpc, BitVec.add_assoc]
        have st : Step (program base target) d t := by
          have step := stepLoaded (by decide) we dpc loaded live
          simpa [Program.evalInst, execInstWithSvc, dpc, cpc, longer, t, d,
            State.advancePC, State.setPC, BitVec.add_assoc] using step
        exact .step sd (.step st (.refl t))
    have eq : t = pairOrderWidths base s := by
      have inPrev' : ¬(s.readReg64 .x9).toNat < (s.readReg64 .x16).toNat := inPrev
      simp only [pairOrderWidths, if_neg inPrev', t, c, b, a,
        State.advancePC, State.setPC, State.setPState]
      rfl
    exact eq ▸ (show Steps (program base target) s t from .step sa (.step sb (.step sc remainder)))

open Discv5.EntrySet.ARM64 (eval_byte_index loadFinished flags32 flags32_zero flags32_carry)

private def comparedByte (s : State) (ptr : Reg) : BitVec 8 :=
  s.mem.read8 (s.readReg64 ptr + s.readReg64 .x9)

def pairOrderBytes (base : BitVec 64) (s : State) : State :=
  let a := comparedByte s .x26
  let b := comparedByte s .x14
  let state := ((s.writeReg64 .x10 (a.zeroExtend 64)).writeReg64 .x11 (b.zeroExtend 64))
    |>.setPState (flags32 (a.zeroExtend 32) (b.zeroExtend 32))
  if a = b then (state.writeReg64 .x9 (s.readReg64 .x9 + 1)).setPC (base + 0x160)
  else state.setPC (base + if a.toNat < b.toNat then 0x198 else 0x494)

private theorem extendByte (byte : BitVec 8) : (byte.zeroExtend 32).toNat = byte.toNat := by
  have small : byte.toNat < 4294967296 := by have := byte.isLt; omega
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt small]

/-- Compare the two bytes at the current cursor. Matching bytes advance the
cursor by one; differing bytes decide strict unsigned order immediately. -/
theorem pairOrderBytes_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x17c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readPrev : s.mem.canRead (s.readReg64 .x26 + s.readReg64 .x9) 1 = true)
    (readNext : s.mem.canRead (s.readReg64 .x14 + s.readReg64 .x9) 1 = true) :
    Steps (program base target) s (pairOrderBytes base s) := by
  let prev := comparedByte s .x26
  let next := comparedByte s .x14
  let a := (s.writeReg64 .x10 (prev.zeroExtend 64)).advancePC
  let b := (a.writeReg64 .x11 (next.zeroExtend 64)).advancePC
  let c := (b.setPState (flags32 (prev.zeroExtend 32) (next.zeroExtend 32))).advancePC
  have wa : instruction base target 95 =
      some (.ldr .W32 .B8 false .x10 (.RegOffset .x26 .x9 .UXTX 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 96 =
      some (.ldr .W32 .B8 false .x11 (.RegOffset .x14 .x9 .UXTX 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 97 =
      some (.addSubShift .W32 .SUBS .xzr .x10 .x11 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 98 = some (.bCond .CC 0x10) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 99 = some (.bCond .HI 0x308) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 100 = some (.addSubImm .W64 .ADD .x9 .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wg : instruction base target 101 = some (.b (-0x34)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x180 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x184 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x188 := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    have eval := eval_byte_index s 10 26 9 readPrev
    have eq : (program base target).evalInst
        (.ldr .W32 .B8 false .x10 (.RegOffset .x26 .x9 .UXTX 0)) s = a := eval
    exact eq ▸ step
  have a14 : a.readReg64 .x14 = s.readReg64 .x14 := by simp (config := {decide := true}) [a, Reg.x10, Reg.x14]
  have a9 : a.readReg64 .x9 = s.readReg64 .x9 := by simp (config := {decide := true}) [a, Reg.x10, Reg.x9]
  have sb : Step (program base target) a b := by
    have grant : a.mem.canRead (a.readReg64 .x14 + a.readReg64 .x9) 1 = true := by
      rw [a14, a9]
      exact readNext
    have step := stepLoaded (by decide) wb apc loaded live
    have eval := eval_byte_index a 11 14 9 grant
    have eq : (program base target).evalInst
        (.ldr .W32 .B8 false .x11 (.RegOffset .x14 .x9 .UXTX 0)) a = b := by
      change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 11)
        (.RegOffset (.gpr 14) (.gpr 9) .UXTX 0)) a = b
      rw [eval]
      change (a.writeReg64 .x11 ((a.mem.read8 (a.readReg64 .x14 + a.readReg64 .x9)).zeroExtend 64)).advancePC = b
      rw [a14, a9]
      rfl
    exact eq ▸ step
  have b10 : b.readReg32 .x10 = prev.zeroExtend 32 := by
    change (b.readReg64 .x10).truncate 32 = _
    simp (config := {decide := true}) [b, a, Reg.x10, Reg.x11, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend]
  have b11 : b.readReg32 .x11 = next.zeroExtend 32 := by
    change (b.readReg64 .x11).truncate 32 = _
    simp [b, Reg.x11, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg,
      State.writeReg, State.setPState, State.writeReg64, flags32, c, b10, b11] using step
  have cc : ConditionHolds .CC c.pstate = decide (prev.toNat < next.toNat) := by
    change (!(flags32 (prev.zeroExtend 32) (next.zeroExtend 32)).c) = _
    rw [flags32_carry]
    change (!decide ((next.zeroExtend 32).toNat ≤ (prev.zeroExtend 32).toNat)) = _
    rw [extendByte, extendByte]
    by_cases less : prev.toNat < next.toNat <;> simp [less, Nat.not_le_of_gt, Nat.le_of_not_gt]
  have hi : ConditionHolds .HI c.pstate = decide (next.toNat < prev.toNat) := by
    change ((flags32 (prev.zeroExtend 32) (next.zeroExtend 32)).c &&
      !(flags32 (prev.zeroExtend 32) (next.zeroExtend 32)).z) = _
    rw [flags32_carry, flags32_zero]
    have extEq : prev.zeroExtend 32 = next.zeroExtend 32 ↔ prev = next := by
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        simpa only [extendByte] using congrArg BitVec.toNat h
      · exact congrArg (BitVec.zeroExtend 32)
    have order : (next.zeroExtend 32 ≤ prev.zeroExtend 32) ↔ next.toNat ≤ prev.toNat := by
      change (next.zeroExtend 32).toNat ≤ (prev.zeroExtend 32).toNat ↔ _
      rw [extendByte, extendByte]
    by_cases same : prev = next
    · simp [same]
    · have neq : prev.toNat ≠ next.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
      have le : next.toNat ≤ prev.toNat ↔ next.toNat < prev.toNat := by omega
      simp [order, extEq, same, le]
  have low := stepLoaded (by decide) wd cpc loaded live
  by_cases lt : prev.toNat < next.toNat
  · let t := c.setPC (base + 0x198)
    have st : Step (program base target) c t := by
      simpa [Program.evalInst, execInstWithSvc, cc, lt, cpc, t, BitVec.add_assoc] using low
    have different : prev ≠ next := fun h => (Nat.lt_irrefl _) (h ▸ lt)
    have eq : t = pairOrderBytes base s := by
      simp [pairOrderBytes, t, c, b, a, prev, next, different, lt, State.advancePC,
        State.setPC, State.setPState, State.writeReg64]
    exact eq ▸ (show Steps (program base target) s t from .step sa (.step sb (.step sc (.step st (.refl t)))))
  · let d := c.advancePC
    have sd : Step (program base target) c d := by
      simpa [Program.evalInst, execInstWithSvc, cc, lt, d] using low
    have dpc : d.pc = base + 0x18c := by simp [d, cpc, BitVec.add_assoc]
    have high := stepLoaded (by decide) we dpc loaded live
    have dHi : ConditionHolds .HI d.pstate = decide (next.toNat < prev.toNat) := hi
    by_cases gt : next.toNat < prev.toNat
    · let t := d.setPC (base + 0x494)
      have st : Step (program base target) d t := by
        simpa [Program.evalInst, execInstWithSvc, dHi, gt, dpc, t, BitVec.add_assoc] using high
      have different : prev ≠ next := fun h => (Nat.lt_irrefl _) (h ▸ gt)
      have eq : t = pairOrderBytes base s := by
        simp [pairOrderBytes, t, d, c, b, a, prev, next, different, lt, State.advancePC,
          State.setPC, State.setPState, State.writeReg64]
      exact eq ▸ (show Steps (program base target) s t from
        .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))))
    · have same : prev = next := BitVec.eq_of_toNat_eq (by omega)
      let e := d.advancePC
      let f := (e.writeReg64 .x9 (s.readReg64 .x9 + 1)).advancePC
      let t := f.setPC (base + 0x160)
      have se : Step (program base target) d e := by
        simpa [Program.evalInst, execInstWithSvc, dHi, gt, e] using high
      have epc : e.pc = base + 0x190 := by simp [e, dpc, BitVec.add_assoc]
      have fpc : f.pc = base + 0x194 := by simp [f, epc, BitVec.add_assoc]
      have ef : Step (program base target) e f := by
        have e9 : e.readReg64 .x9 = s.readReg64 .x9 := by
          change b.readReg64 .x9 = _
          simp (config := {decide := true}) [b, Reg.x11, Reg.x9, a9]
        have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
          simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
        have step := stepLoaded (by decide) wf epc loaded live
        simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
          State.writeReg, e9, add, f] using step
      have ft : Step (program base target) f t := by
        have step := stepLoaded (by decide) wg fpc loaded live
        simpa [Program.evalInst, execInstWithSvc, fpc, t, BitVec.add_assoc] using step
      have eq : t = pairOrderBytes base s := by
        simp [pairOrderBytes, t, f, e, d, c, b, a, prev, next, same, State.advancePC,
          State.setPC, State.setPState, State.writeReg64]
      exact eq ▸ (show Steps (program base target) s t from
        .step sa (.step sb (.step sc (.step sd (.step se (.step ef (.step ft (.refl t))))))))

/-- Strict lexicographic comparison from the given cursor. The readers use
the two payload bases and the cursor is a natural offset into each payload. -/
def orderedFrom (prev next : Nat → BitVec 8) (prevLen nextLen cursor : Nat) : Bool :=
  if cursor < prevLen then
    if cursor < nextLen then
      if prev cursor = next cursor then orderedFrom prev next prevLen nextLen (cursor + 1)
      else decide ((prev cursor).toNat < (next cursor).toNat)
    else false
  else decide (prevLen < nextLen)
termination_by prevLen - cursor

private theorem widthsFrame (base : BitVec 64) (s : State) :
    (pairOrderWidths base s).mem = s.mem ∧ (pairOrderWidths base s).regs = s.regs ∧
      (pairOrderWidths base s).sp = s.sp ∧ (pairOrderWidths base s).status = s.status := by
  unfold pairOrderWidths
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem orderWidthsPC (base : BitVec 64) (s : State) :
    (pairOrderWidths base s).pc =
      (base + if (s.readReg64 .x9).toNat < (s.readReg64 .x16).toNat then
        if (s.readReg64 .x9).toNat < (s.readReg64 .x15).toNat then 0x17c else 0x494
      else if (s.readReg64 .x16).toNat < (s.readReg64 .x15).toNat then 0x198 else 0x494) := by
  unfold pairOrderWidths
  dsimp only
  split <;> rfl

private theorem orderBytesFrame (base : BitVec 64) (s : State) :
    (pairOrderBytes base s).mem = s.mem ∧ (pairOrderBytes base s).sp = s.sp ∧
      (pairOrderBytes base s).status = s.status ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 →
        (pairOrderBytes base s).readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  unfold pairOrderBytes
  dsimp only
  split
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro r n9 n10 n11
    simp [State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      n9, n10, n11]
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro r _ n10 n11
    simp [State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      n10, n11]

private theorem orderBytesMatch (base : BitVec 64) (s : State)
    (same : comparedByte s .x26 = comparedByte s .x14) :
    (pairOrderBytes base s).pc = base + 0x160 ∧
      (pairOrderBytes base s).readReg64 .x9 = s.readReg64 .x9 + 1 := by
  unfold pairOrderBytes
  dsimp only
  rw [if_pos same]
  exact ⟨rfl, by simp [Reg.x9]⟩

private theorem orderBytesDifference (base : BitVec 64) (s : State)
    (different : comparedByte s .x26 ≠ comparedByte s .x14) :
    (pairOrderBytes base s).pc =
      (base + if (comparedByte s .x26).toNat < (comparedByte s .x14).toNat then
        0x198 else 0x494) := by
  unfold pairOrderBytes
  dsimp only
  rw [if_neg different]
  rfl

def readPayload (mem : Memory) (ptr : BitVec 64) (offset : Nat) : BitVec 8 :=
  mem.read8 (ptr + BitVec.ofNat 64 offset)

/-- The native loop terminates and accepts precisely strict unsigned byte
order. The two readable payload spans are enough even for prefix keys. -/
theorem pairOrderLoop {base : BitVec 64} {target : Callee → BitVec 64} (s : State)
    (pc : s.pc = base + 0x160) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readPrev : ∀ i < (s.readReg64 .x16).toNat,
      s.mem.canRead (s.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true)
    (readNext : ∀ i < (s.readReg64 .x15).toNat,
      s.mem.canRead (s.readReg64 .x14 + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 16#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if orderedFrom (readPayload s.mem (s.readReg64 .x26))
        (readPayload s.mem (s.readReg64 .x14)) (s.readReg64 .x16).toNat
        (s.readReg64 .x15).toNat (s.readReg64 .x9).toNat then 0x198 else 0x494) := by
  let cursor := (s.readReg64 .x9).toNat
  let prev := (s.readReg64 .x16).toNat
  let next := (s.readReg64 .x15).toNat
  let prevBytes := readPayload s.mem (s.readReg64 .x26)
  let nextBytes := readPayload s.mem (s.readReg64 .x14)
  let w := pairOrderWidths base s
  have path : Steps (program base target) s w := pairOrderWidths_steps pc live loaded
  obtain ⟨wm, wr, ws, wl⟩ := widthsFrame base s
  have wreg (r : BitVec 5) : w.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have same : w.regs = s.regs := wr
    simp only [State.readReg64, same]
  have w9 : w.readReg64 .x9 = s.readReg64 .x9 := wreg 9
  have w14 : w.readReg64 .x14 = s.readReg64 .x14 := wreg 14
  have w26 : w.readReg64 .x26 = s.readReg64 .x26 := wreg 26
  have wpc : w.pc = base + (if cursor < prev then (if cursor < next then 0x17c else 0x494)
      else if prev < next then 0x198 else 0x494) := orderWidthsPC base s
  have common : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 16#5 →
      w.readReg64 (.gpr r) = s.readReg64 (.gpr r) := fun r _ _ _ _ => wreg r
  change ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.status = .Running ∧
    (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 16#5 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    t.pc = (base + if orderedFrom prevBytes nextBytes prev next cursor then 0x198 else 0x494)
  rw [orderedFrom]
  by_cases inPrev : cursor < prev
  · by_cases inNext : cursor < next
    · have wpc' : w.pc = base + 0x17c := by simpa [inPrev, inNext] using wpc
      have wprev : w.mem.canRead (w.readReg64 .x26 + w.readReg64 .x9) 1 = true := by
        rw [show w.mem = s.mem from wm, w26, w9]
        simpa [cursor] using readPrev cursor inPrev
      have wnext : w.mem.canRead (w.readReg64 .x14 + w.readReg64 .x9) 1 = true := by
        rw [show w.mem = s.mem from wm, w14, w9]
        simpa [cursor] using readNext cursor inNext
      let b := pairOrderBytes base w
      have bp : Steps (program base target) w b :=
        pairOrderBytes_steps wpc' (wl.trans live) (wm.symm ▸ loaded) wprev wnext
      obtain ⟨bm, bs, bl, br⟩ := orderBytesFrame base w
      have regs (r : BitVec 5) (n9 : r ≠ 9) (n10 : r ≠ 10) (n11 : r ≠ 11) :
          b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := (br r n9 n10 n11).trans (wreg r)
      have pByte : comparedByte w .x26 = prevBytes cursor := by
        change (w.mem.read8 (w.readReg64 .x26 + w.readReg64 .x9)) = _
        rw [show w.mem = s.mem from wm, w26, w9]
        simp [prevBytes, cursor, readPayload]
      have nByte : comparedByte w .x14 = nextBytes cursor := by
        change (w.mem.read8 (w.readReg64 .x14 + w.readReg64 .x9)) = _
        rw [show w.mem = s.mem from wm, w14, w9]
        simp [nextBytes, cursor, readPayload]
      by_cases same : prevBytes cursor = nextBytes cursor
      · have matchByte : comparedByte w .x26 = comparedByte w .x14 := pByte.trans (same.trans nByte.symm)
        obtain ⟨bpc, bCursor⟩ := orderBytesMatch base w matchByte
        have bcursor : (b.readReg64 .x9).toNat = cursor + 1 := by
          rw [show b.readReg64 .x9 = _ from bCursor, w9, BitVec.toNat_add]
          change (cursor + 1) % 2 ^ 64 = _
          have n : prev < 2 ^ 64 := (s.readReg64 .x16).isLt
          exact Nat.mod_eq_of_lt (by omega)
        have bmem : b.mem = s.mem := bm.trans wm
        have bprev : (b.readReg64 .x16).toNat = prev :=
          congrArg BitVec.toNat (regs 16 (by decide) (by decide) (by decide))
        have bnext : (b.readReg64 .x15).toNat = next :=
          congrArg BitVec.toNat (regs 15 (by decide) (by decide) (by decide))
        have bprevPtr : b.readReg64 .x26 = s.readReg64 .x26 := regs 26 (by decide) (by decide) (by decide)
        have bnextPtr : b.readReg64 .x14 = s.readReg64 .x14 := regs 14 (by decide) (by decide) (by decide)
        have hPrev : ∀ i < (b.readReg64 .x16).toNat,
            b.mem.canRead (b.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true := by
          intro i h
          rw [bmem, bprevPtr]
          rw [bprev] at h
          exact readPrev i h
        have hNext : ∀ i < (b.readReg64 .x15).toNat,
            b.mem.canRead (b.readReg64 .x14 + BitVec.ofNat 64 i) 1 = true := by
          intro i h
          rw [bmem, bnextPtr]
          rw [bnext] at h
          exact readNext i h
        obtain ⟨t, trace, tm, ts, tl, tr, tpc⟩ :=
          pairOrderLoop b bpc (bl.trans (wl.trans live)) (bmem.symm ▸ loaded) hPrev hNext
        refine ⟨t, appendSteps (appendSteps path bp) trace, tm.trans bmem, ts.trans (bs.trans ws),
          tl, (fun r n9 n10 n11 n16 => (tr r n9 n10 n11 n16).trans (regs r n9 n10 n11)), ?_⟩
        rw [if_pos inPrev, if_pos inNext, if_pos same]
        rw [bmem, bprevPtr, bnextPtr, bprev, bnext, bcursor] at tpc
        exact tpc
      · have different : comparedByte w .x26 ≠ comparedByte w .x14 := by
          rw [pByte, nByte]
          exact same
        refine ⟨b, appendSteps path bp, bm.trans wm, bs.trans ws, bl.trans (wl.trans live),
          (fun r n9 n10 n11 _ => regs r n9 n10 n11), ?_⟩
        rw [if_pos inPrev, if_pos inNext, if_neg same]
        simpa [pByte, nByte] using orderBytesDifference base w different
    · refine ⟨w, path, wm, ws, wl.trans live, common, ?_⟩
      simpa [inPrev, inNext] using wpc
  · refine ⟨w, path, wm, ws, wl.trans live, common, ?_⟩
    simpa [inPrev] using wpc
termination_by (s.readReg64 .x16).toNat - (s.readReg64 .x9).toNat
decreasing_by rw [bprev, bcursor]; omega

end Discv5.ENRDecode.ARM64
