import Proofs.Discv5ENRTextDecodeARM64Step

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline
open Discv5.RLPHeader.ARM64 (add64 sub64)

private theorem next_site (base : Address) (i j : Fin 104)
    (same : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    sitePC base i + 4#64 = sitePC base j := site_add base i j 4#64 same

theorem step_0 {base : Address} {s : State} (start : Cursor base 0 s) :
    let t := set s 9 (reg s 0) (sitePC base 1)
    Retires base s [plain base 0] t ∧ Cursor base 1 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 9) .xzr .x0 .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 1 := by rw [start.pc, next_site base 0 1 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_1 {base : Address} {s : State} (start : Cursor base 1 s) :
    let t := set s 0 (5) (sitePC base 2)
    Retires base s [plain base 4] t ∧ Cursor base 2 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 5 0) s = _
  have advance : s.pc + 4#64 = sitePC base 2 := by rw [start.pc, next_site base 1 2 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_8 {base : Address} {s : State} (start : Cursor base 8 s) :
    let t := set s 11 (28261) (sitePC base 9)
    Retires base s [plain base 32] t ∧ Cursor base 9 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 11) 28261 0) s = _
  have advance : s.pc + 4#64 = sitePC base 9 := by rw [start.pc, next_site base 8 9 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_9 {base : Address} {s : State} (start : Cursor base 9 s) :
    let t := set s 11 ((reg s 11 &&& (~~~(0xffff#64 <<< 16))) ||| (14962#64 <<< 16)) (sitePC base 10)
    Retires base s [plain base 36] t ∧ Cursor base 10 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVK (.gpr 11) 14962 16) s = _
  have advance : s.pc + 4#64 = sitePC base 10 := by rw [start.pc, next_site base 9 10 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_10 {base : Address} {s : State} (start : Cursor base 10 s) :
    let t := set s 11 (reg s 11 &&& (~~~(0xffff#64 <<< 32))) (sitePC base 11)
    Retires base s [plain base 40] t ∧ Cursor base 11 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVK (.gpr 11) 0 32) s = _
  have advance : s.pc + 4#64 = sitePC base 11 := by rw [start.pc, next_site base 10 11 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_11 {base : Address} {s : State} (start : Cursor base 11 s) :
    let t := set s 11 (reg s 11 &&& (~~~(0xffff#64 <<< 48))) (sitePC base 12)
    Retires base s [plain base 44] t ∧ Cursor base 12 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVK (.gpr 11) 0 48) s = _
  have advance : s.pc + 4#64 = sitePC base 12 := by rw [start.pc, next_site base 11 12 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_15 {base : Address} {s : State} (start : Cursor base 15 s) :
    let t := set s 9 (reg s 3 &&& 3) (sitePC base 16)
    Retires base s [plain base 60] t ∧ Cursor base 16 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.logicalImm .W64 .AND (.gpr 9) .x3 3) s = _
  have advance : s.pc + 4#64 = sitePC base 16 := by rw [start.pc, next_site base 15 16 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_18 {base : Address} {s : State} (start : Cursor base 18 s) :
    let t := set s 10 (0) (sitePC base 19)
    Retires base s [plain base 72] t ∧ Cursor base 19 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 0 0) s = _
  have advance : s.pc + 4#64 = sitePC base 19 := by rw [start.pc, next_site base 18 19 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_37 {base : Address} {s : State} (start : Cursor base 37 s) :
    let t := set s 9 (3) (sitePC base 38)
    Retires base s [plain base 148] t ∧ Cursor base 38 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 3 0) s = _
  have advance : s.pc + 4#64 = sitePC base 38 := by rw [start.pc, next_site base 37 38 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_38 {base : Address} {s : State} (start : Cursor base 38 s) :
    let t := set s 9 (reg s 3 * reg s 9) (sitePC base 39)
    Retires base s [plain base 152] t ∧ Cursor base 39 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.dataProc3 .W64 (.MADD) (.gpr 9) .x3 (.gpr 9) .xzr) s = _
  have advance : s.pc + 4#64 = sitePC base 39 := by rw [start.pc, next_site base 38 39 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_39 {base : Address} {s : State} (start : Cursor base 39 s) :
    let t := set s 9 (reg s 9 >>> 2) (sitePC base 40)
    Retires base s [plain base 156] t ∧ Cursor base 40 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 2 63) s = _
  have advance : s.pc + 4#64 = sitePC base 40 := by rw [start.pc, next_site base 39 40 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]
  rfl

theorem step_40 {base : Address} {s : State} (start : Cursor base 40 s) :
    let t := set s 0 (1) (sitePC base 41)
    Retires base s [plain base 160] t ∧ Cursor base 41 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 1 0) s = _
  have advance : s.pc + 4#64 = sitePC base 41 := by rw [start.pc, next_site base 40 41 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_46 {base : Address} {s : State} (start : Cursor base 46 s) :
    let t := set s 0 (5) (sitePC base 47)
    Retires base s [plain base 184] t ∧ Cursor base 47 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 5 0) s = _
  have advance : s.pc + 4#64 = sitePC base 47 := by rw [start.pc, next_site base 46 47 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_48 {base : Address} {s : State} (start : Cursor base 48 s) :
    let t := set s 5 (0) (sitePC base 49)
    Retires base s [plain base 192] t ∧ Cursor base 49 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x5 0 0) s = _
  have advance : s.pc + 4#64 = sitePC base 49 := by rw [start.pc, next_site base 48 49 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_49 {base : Address} {s : State} (start : Cursor base 49 s) :
    let t := set s 6 (0) (sitePC base 50)
    Retires base s [plain base 196] t ∧ Cursor base 50 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x6 0 0) s = _
  have advance : s.pc + 4#64 = sitePC base 50 := by rw [start.pc, next_site base 49 50 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_64 {base : Address} {s : State} (start : Cursor base 64 s) :
    let t := set s 11 (62) (sitePC base 65)
    Retires base s [plain base 256] t ∧ Cursor base 65 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W32 .MOVZ (.gpr 11) 62 0) s = _
  have advance : s.pc + 4#64 = sitePC base 65 := by rw [start.pc, next_site base 64 65 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_67 {base : Address} {s : State} (start : Cursor base 67 s) :
    let t := set s 11 (63) (sitePC base 68)
    Retires base s [plain base 268] t ∧ Cursor base 68 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W32 .MOVZ (.gpr 11) 63 0) s = _
  have advance : s.pc + 4#64 = sitePC base 68 := by rw [start.pc, next_site base 67 68 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_70 {base : Address} {s : State} (start : Cursor base 70 s) :
    let t := set s 5 (reg s 11 ||| (reg s 5 <<< 6)) (sitePC base 71)
    Retires base s [plain base 280] t ∧ Cursor base 71 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.logicalShift .W64 .ORR .x5 (.gpr 11) .x5 .LSL 6) s = _
  have advance : s.pc + 4#64 = sitePC base 71 := by rw [start.pc, next_site base 70 71 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_75 {base : Address} {s : State} (start : Cursor base 75 s) :
    let t := set s 10 (reg s 5 >>> ((reg s 6).toNat % 64)) (sitePC base 76)
    Retires base s [plain base 300] t ∧ Cursor base 76 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.dataProc2 .W64 (.LSRV) (.gpr 10) .x5 .x6) s = _
  have advance : s.pc + 4#64 = sitePC base 76 := by rw [start.pc, next_site base 75 76 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_78 {base : Address} {s : State} (start : Cursor base 78 s) :
    let t := set s 9 (24) (sitePC base 79)
    Retires base s [plain base 312] t ∧ Cursor base 79 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 24 0) s = _
  have advance : s.pc + 4#64 = sitePC base 79 := by rw [start.pc, next_site base 78 79 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_83 {base : Address} {s : State} (start : Cursor base 83 s) :
    let t := set s 0 (0) (sitePC base 84)
    Retires base s [plain base 332] t ∧ Cursor base 84 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s = _
  have advance : s.pc + 4#64 = sitePC base 84 := by rw [start.pc, next_site base 83 84 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64]

theorem step_6 {base : Address} {s : State} (start : Cursor base 6 s) :
    let t := set s 2 (reg s 9 + reg s 2) (sitePC base 7)
    Retires base s [plain base 24] t ∧ Cursor base 7 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubShift .W64 .ADD .x2 (.gpr 9) .x2 .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 7 := by rw [start.pc, next_site base 6 7 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .ADD a b).2 = none from fun _ _ => rfl]

theorem step_14 {base : Address} {s : State} (start : Cursor base 14 s) :
    let t := set s 3 (reg s 3 - 4#64) (sitePC base 15)
    Retires base s [plain base 56] t ∧ Cursor base 15 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .SUB .x3 .x3 4 false) s = _
  have advance : s.pc + 4#64 = sitePC base 15 := by rw [start.pc, next_site base 14 15 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .SUB a b).2 = none from fun _ _ => rfl]

theorem step_22 {base : Address} {s : State} (start : Cursor base 22 s) :
    let t := set s 10 (reg s 10 + 1#64) (sitePC base 23)
    Retires base s [plain base 88] t ∧ Cursor base 23 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 1 false) s = _
  have advance : s.pc + 4#64 = sitePC base 23 := by rw [start.pc, next_site base 22 23 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .ADD a b).2 = none from fun _ _ => rfl]

theorem step_47 {base : Address} {s : State} (start : Cursor base 47 s) :
    let t := set s 4 (reg s 1 + 24#64) (sitePC base 48)
    Retires base s [plain base 188] t ∧ Cursor base 48 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .ADD .x4 .x1 24 false) s = _
  have advance : s.pc + 4#64 = sitePC base 48 := by rw [start.pc, next_site base 47 48 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .ADD a b).2 = none from fun _ _ => rfl]

theorem step_52 {base : Address} {s : State} (start : Cursor base 52 s) :
    let t := set s 3 (reg s 3 - 1#64) (sitePC base 53)
    Retires base s [plain base 208] t ∧ Cursor base 53 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .SUB .x3 .x3 1 false) s = _
  have advance : s.pc + 4#64 = sitePC base 53 := by rw [start.pc, next_site base 52 53 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .SUB a b).2 = none from fun _ _ => rfl]

theorem step_71 {base : Address} {s : State} (start : Cursor base 71 s) :
    let t := set s 6 (reg s 6 + 6#64) (sitePC base 72)
    Retires base s [plain base 284] t ∧ Cursor base 72 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .ADD .x6 .x6 6 false) s = _
  have advance : s.pc + 4#64 = sitePC base 72 := by rw [start.pc, next_site base 71 72 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .ADD a b).2 = none from fun _ _ => rfl]

theorem step_74 {base : Address} {s : State} (start : Cursor base 74 s) :
    let t := set s 6 (reg s 6 - 8#64) (sitePC base 75)
    Retires base s [plain base 296] t ∧ Cursor base 75 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .SUB .x6 .x6 8 false) s = _
  have advance : s.pc + 4#64 = sitePC base 75 := by rw [start.pc, next_site base 74 75 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .SUB a b).2 = none from fun _ _ => rfl]

theorem step_80 {base : Address} {s : State} (start : Cursor base 80 s) :
    let t := set s 9 (reg s 1 + 24#64) (sitePC base 81)
    Retires base s [plain base 320] t ∧ Cursor base 81 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 9) .x1 24 false) s = _
  have advance : s.pc + 4#64 = sitePC base 81 := by rw [start.pc, next_site base 80 81 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .ADD a b).2 = none from fun _ _ => rfl]

theorem step_81 {base : Address} {s : State} (start : Cursor base 81 s) :
    let t := set s 9 (reg s 4 - reg s 9) (sitePC base 82)
    Retires base s [plain base 324] t ∧ Cursor base 82 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 9) .x4 (.gpr 9) .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 82 := by rw [start.pc, next_site base 81 82 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    add64, sub64, show ∀ a b, (evalAddSub .W64 .SUB a b).2 = none from fun _ _ => rfl]

theorem step_23 {base : Address} {s : State} (start : Cursor base 23 s) :
    let t := set s 12 (((reg s 11).truncate 32 - 65#32).zeroExtend 64) (sitePC base 24)
    Retires base s [plain base 92] t ∧ Cursor base 24 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 65 false) s = _
  have advance : s.pc + 4#64 = sitePC base 24 := by rw [start.pc, next_site base 23 24 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967230#32 = ~~~(65#32) from rfl, sub32]

theorem step_26 {base : Address} {s : State} (start : Cursor base 26 s) :
    let t := set s 12 (((reg s 11).truncate 32 - 97#32).zeroExtend 64) (sitePC base 27)
    Retires base s [plain base 104] t ∧ Cursor base 27 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 97 false) s = _
  have advance : s.pc + 4#64 = sitePC base 27 := by rw [start.pc, next_site base 26 27 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967198#32 = ~~~(97#32) from rfl, sub32]

theorem step_29 {base : Address} {s : State} (start : Cursor base 29 s) :
    let t := set s 12 (((reg s 11).truncate 32 - 48#32).zeroExtend 64) (sitePC base 30)
    Retires base s [plain base 116] t ∧ Cursor base 30 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 48 false) s = _
  have advance : s.pc + 4#64 = sitePC base 30 := by rw [start.pc, next_site base 29 30 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967247#32 = ~~~(48#32) from rfl, sub32]

theorem step_53 {base : Address} {s : State} (start : Cursor base 53 s) :
    let t := set s 11 (((reg s 10).truncate 32 - 65#32).zeroExtend 64) (sitePC base 54)
    Retires base s [plain base 212] t ∧ Cursor base 54 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 65 false) s = _
  have advance : s.pc + 4#64 = sitePC base 54 := by rw [start.pc, next_site base 53 54 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967230#32 = ~~~(65#32) from rfl, sub32]

theorem step_56 {base : Address} {s : State} (start : Cursor base 56 s) :
    let t := set s 11 (((reg s 10).truncate 32 - 97#32).zeroExtend 64) (sitePC base 57)
    Retires base s [plain base 224] t ∧ Cursor base 57 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 97 false) s = _
  have advance : s.pc + 4#64 = sitePC base 57 := by rw [start.pc, next_site base 56 57 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967198#32 = ~~~(97#32) from rfl, sub32]

theorem step_58 {base : Address} {s : State} (start : Cursor base 58 s) :
    let t := set s 11 (((reg s 11).truncate 32 + 26#32).zeroExtend 64) (sitePC base 59)
    Retires base s [plain base 232] t ∧ Cursor base 59 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .ADD (.gpr 11) (.gpr 11) 26 false) s = _
  have advance : s.pc + 4#64 = sitePC base 59 := by rw [start.pc, next_site base 58 59 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_60 {base : Address} {s : State} (start : Cursor base 60 s) :
    let t := set s 11 (((reg s 10).truncate 32 - 48#32).zeroExtend 64) (sitePC base 61)
    Retires base s [plain base 240] t ∧ Cursor base 61 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 48 false) s = _
  have advance : s.pc + 4#64 = sitePC base 61 := by rw [start.pc, next_site base 60 61 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]
  rw [show 4294967247#32 = ~~~(48#32) from rfl, sub32]

theorem step_62 {base : Address} {s : State} (start : Cursor base 62 s) :
    let t := set s 11 (((reg s 11).truncate 32 + 52#32).zeroExtend 64) (sitePC base 63)
    Retires base s [plain base 248] t ∧ Cursor base 63 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W32 .ADD (.gpr 11) (.gpr 11) 52 false) s = _
  have advance : s.pc + 4#64 = sitePC base 63 := by rw [start.pc, next_site base 62 63 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_3 {base : Address} {s : State} (start : Cursor base 3 s) :
    let t := (s.setPState (AddWithCarry64 (reg s 3) (~~~(4#64)) true).2).setPC (sitePC base 4)
    Retires base s [plain base 12] t ∧ Cursor base 4 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x3 4 false) s = _
  have advance : s.pc + 4#64 = sitePC base 4 := by rw [start.pc, next_site base 3 4 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_12 {base : Address} {s : State} (start : Cursor base 12 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 10).truncate 32) (~~~((reg s 11).truncate 32)) true).2).setPC (sitePC base 13)
    Retires base s [plain base 48] t ∧ Cursor base 13 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubShift .W32 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 13 := by rw [start.pc, next_site base 12 13 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_16 {base : Address} {s : State} (start : Cursor base 16 s) :
    let t := (s.setPState (AddWithCarry64 (reg s 9) (~~~(1#64)) true).2).setPC (sitePC base 17)
    Retires base s [plain base 64] t ∧ Cursor base 17 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) s = _
  have advance : s.pc + 4#64 = sitePC base 17 := by rw [start.pc, next_site base 16 17 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_19 {base : Address} {s : State} (start : Cursor base 19 s) :
    let t := (s.setPState (AddWithCarry64 (reg s 10) (~~~(reg s 3)) true).2).setPC (sitePC base 20)
    Retires base s [plain base 76] t ∧ Cursor base 20 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) .x3 .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 20 := by rw [start.pc, next_site base 19 20 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_24 {base : Address} {s : State} (start : Cursor base 24 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 12).truncate 32) (~~~(26#32)) true).2).setPC (sitePC base 25)
    Retires base s [plain base 96] t ∧ Cursor base 25 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 12) 26 false) s = _
  have advance : s.pc + 4#64 = sitePC base 25 := by rw [start.pc, next_site base 24 25 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_27 {base : Address} {s : State} (start : Cursor base 27 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 12).truncate 32) (~~~(26#32)) true).2).setPC (sitePC base 28)
    Retires base s [plain base 108] t ∧ Cursor base 28 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 12) 26 false) s = _
  have advance : s.pc + 4#64 = sitePC base 28 := by rw [start.pc, next_site base 27 28 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_30 {base : Address} {s : State} (start : Cursor base 30 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 12).truncate 32) (~~~(10#32)) true).2).setPC (sitePC base 31)
    Retires base s [plain base 120] t ∧ Cursor base 31 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 12) 10 false) s = _
  have advance : s.pc + 4#64 = sitePC base 31 := by rw [start.pc, next_site base 30 31 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_32 {base : Address} {s : State} (start : Cursor base 32 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 11).truncate 32) (~~~(45#32)) true).2).setPC (sitePC base 33)
    Retires base s [plain base 128] t ∧ Cursor base 33 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 11) 45 false) s = _
  have advance : s.pc + 4#64 = sitePC base 33 := by rw [start.pc, next_site base 32 33 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_34 {base : Address} {s : State} (start : Cursor base 34 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 11).truncate 32) (~~~(95#32)) true).2).setPC (sitePC base 35)
    Retires base s [plain base 136] t ∧ Cursor base 35 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 11) 95 false) s = _
  have advance : s.pc + 4#64 = sitePC base 35 := by rw [start.pc, next_site base 34 35 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_44 {base : Address} {s : State} (start : Cursor base 44 s) :
    let t := (s.setPState (AddWithCarry64 (reg s 10) (~~~(reg s 9)) true).2).setPC (sitePC base 45)
    Retires base s [plain base 176] t ∧ Cursor base 45 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0) s = _
  have advance : s.pc + 4#64 = sitePC base 45 := by rw [start.pc, next_site base 44 45 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_54 {base : Address} {s : State} (start : Cursor base 54 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 11).truncate 32) (~~~(26#32)) true).2).setPC (sitePC base 55)
    Retires base s [plain base 216] t ∧ Cursor base 55 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 11) 26 false) s = _
  have advance : s.pc + 4#64 = sitePC base 55 := by rw [start.pc, next_site base 54 55 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_57 {base : Address} {s : State} (start : Cursor base 57 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 11).truncate 32) (~~~(26#32)) true).2).setPC (sitePC base 58)
    Retires base s [plain base 228] t ∧ Cursor base 58 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 11) 26 false) s = _
  have advance : s.pc + 4#64 = sitePC base 58 := by rw [start.pc, next_site base 57 58 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_61 {base : Address} {s : State} (start : Cursor base 61 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 11).truncate 32) (~~~(10#32)) true).2).setPC (sitePC base 62)
    Retires base s [plain base 244] t ∧ Cursor base 62 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 11) 10 false) s = _
  have advance : s.pc + 4#64 = sitePC base 62 := by rw [start.pc, next_site base 61 62 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_65 {base : Address} {s : State} (start : Cursor base 65 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 10).truncate 32) (~~~(45#32)) true).2).setPC (sitePC base 66)
    Retires base s [plain base 260] t ∧ Cursor base 66 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 10) 45 false) s = _
  have advance : s.pc + 4#64 = sitePC base 66 := by rw [start.pc, next_site base 65 66 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_68 {base : Address} {s : State} (start : Cursor base 68 s) :
    let t := (s.setPState (AddWithCarry32 ((reg s 10).truncate 32) (~~~(95#32)) true).2).setPC (sitePC base 69)
    Retires base s [plain base 272] t ∧ Cursor base 69 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 10) 95 false) s = _
  have advance : s.pc + 4#64 = sitePC base 69 := by rw [start.pc, next_site base 68 69 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

theorem step_72 {base : Address} {s : State} (start : Cursor base 72 s) :
    let t := (s.setPState (AddWithCarry64 (reg s 6) (~~~(8#64)) true).2).setPC (sitePC base 73)
    Retires base s [plain base 288] t ∧ Cursor base 73 t := by
  apply flags start _ rfl
  change (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x6 8 false) s = _
  have advance : s.pc + 4#64 = sitePC base 73 := by rw [start.pc, next_site base 72 73 rfl]
  simp [Program.evalInst, execInstWithSvc, evalLogical, evalBitfield, shiftVal, shift64, shift32,
    State.readReg, State.readReg32, State.readReg64, State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
    evalAddSub, add32, sub32]

end Discv5.ENRTextDecode.ARM64
