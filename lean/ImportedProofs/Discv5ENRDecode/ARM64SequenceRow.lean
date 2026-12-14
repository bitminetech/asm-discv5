import ImportedProofs.Discv5ENRDecode.ARM64Signature

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The sequence row is the third row of the canonical pre-order table. -/
theorem sequencePresentGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xcc) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x13 = 2 ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
      t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
      t.pc = base + (if (s.readReg64 .x24).toNat ≤ 2 then 0x494 else 0xd8) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  apply tableIndexGate (site := 51) (index := 2) (jump := 0x3c0)
    (by decide) ?_ ?_ ?_ (by decide) pc live loaded
  · rw [fixedInstruction (by decide)]; decide +kernel
  · rw [fixedInstruction (by decide)]; decide +kernel
  · rw [fixedInstruction (by decide)]; decide +kernel

/-- The native sequence-row code rejects a list before reading its span.
For a byte string it computes the pointer from the original ByteList base
and loads the selected row's actual payload width. -/
theorem sequenceRow {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xd8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (index : s.readReg64 .x13 = 2)
    (kindRead : s.mem.canRead (s.readReg64 .x23 + 64) 8 = true)
    (offRead : s.mem.canRead (s.readReg64 .x23 + 64 + 8) 8 = true)
    (lenRead : s.mem.canRead (s.readReg64 .x23 + 64 + 16) 8 = true) :
    let row := s.readReg64 .x23 + 64
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      (if s.mem.read64 row = 1 then t.pc = base + 0xf4 ∧
        t.readReg64 .x10 = s.readReg64 .x22 + s.mem.read64 (row + 8) ∧
        t.readReg64 .x11 = s.mem.read64 (row + 16)
       else t.pc = base + 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.regs.read r = s.regs.read r) := by
  let row := s.readReg64 .x23 + 64#64
  let kind := s.mem.read64 row
  let offset := s.mem.read64 (row + 8#64)
  let width := s.mem.read64 (row + 16#64)
  let data := s.readReg64 .x22 + offset
  let a := (s.writeReg64 .x12 row).advancePC
  let b := (a.writeReg64 .x9 kind).advancePC
  let c := (b.setPState (AddWithCarry64 kind (~~~1#64) true).2).advancePC
  let d := c.advancePC
  let e := (d.writeReg64 .x10 offset).advancePC
  let f := (e.writeReg64 .x10 data).advancePC
  let out := (f.writeReg64 .x11 width).advancePC
  have wa : instruction base target 54 = some (.addSubShift .W64 .ADD .x12 .x23 .x13 .LSL 5) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 55 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 56 = some (.addSubImm .W64 .SUBS .xzr .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 57 = some (.bCond .NE 0x3b0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 58 = some (.ldr .W64 .X64 false .x10 (.Offset .x12 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 59 = some (.addSubShift .W64 .ADD .x10 .x22 .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wo : instruction base target 60 = some (.ldr .W64 .X64 false .x11 (.Offset .x12 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0xdc := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0xe0 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0xe4 := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have dpc : d.pc = base + 0xe8 := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0xec := by simp [e, dpc, BitVec.add_assoc]
  have fpc : f.pc = base + 0xf0 := by simp [f, epc, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, add, a, row, Reg.x12, Reg.x13, Reg.x23, index] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc loaded live
    have read : s.mem.canRead row 8 = true := kindRead
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, a, b,
      kind, Reg.x9, Reg.x12, read] using step
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc loaded live
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, b, c, Reg.x9] using step
  have flag : c.pstate.z = (kind == 1#64) := subZero kind 1#64
  have branch := stepLoaded (by decide) wd cpc
    (show (program base target).CodeLoaded c.mem from loaded) (show c.status = .Running from live)
  by_cases valid : kind = 1#64
  · have sd : Step (program base target) c d := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, valid, d] using branch
    have d12 : d.readReg64 .x12 = row := by
      change b.readReg64 .x12 = row
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12]
    have se : Step (program base target) d e := by
      have step := stepLoaded (by decide) we dpc loaded live
      have grant : d.mem.canRead (row + 8#64) 8 = true := offRead
      have value : d.mem.read64 (row + 8#64) = offset := rfl
      simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, e, d12,
        Reg.x10, Reg.x12, grant, value] using step
    have e22 : e.readReg64 .x22 = s.readReg64 .x22 := by
      change (b.writeReg64 .x10 offset).readReg64 .x22 = _
      simp (config := {decide := true}) [a, b, Reg.x9, Reg.x10, Reg.x12, Reg.x22]
    have sf : Step (program base target) e f := by
      have step := stepLoaded (by decide) wf epc loaded live
      have e10 : e.readReg64 .x10 = offset := by simp [e, Reg.x10]
      simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
        State.writeReg, add, f, data, e10, e22] using step
    have f12 : f.readReg64 .x12 = row := by
      change ((b.writeReg64 .x10 offset).writeReg64 .x10 data).readReg64 .x12 = row
      simp (config := {decide := true}) [a, b, Reg.x9, Reg.x10, Reg.x12]
    have so : Step (program base target) f out := by
      have step := stepLoaded (by decide) wo fpc loaded live
      have grant : f.mem.canRead (row + 16#64) 8 = true := lenRead
      have value : f.mem.read64 (row + 16#64) = width := rfl
      simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        out, f12, Reg.x11, Reg.x12, grant, value] using step
    have oRegs : out.regs =
        (((b.writeReg64 .x10 offset).writeReg64 .x10 data).writeReg64 .x11 width).regs := rfl
    refine ⟨out, .step sa (.step sb (.step sc (.step sd (.step se (.step sf (.step so (.refl out))))))),
      rfl, rfl, live, ?_, ?_, ?_, ?_⟩
    · change out.regs.read 0#5 = s.regs.read 0#5
      rw [oRegs]
      simp (config := {decide := true}) [a, b, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write]
    · change out.regs.read 21#5 = s.regs.read 21#5
      rw [oRegs]
      simp (config := {decide := true}) [a, b, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write]
    · have valid' : kind = 1 := valid
      change (if kind = 1 then out.pc = base + 0xf4 ∧ out.readReg64 .x10 = data ∧
        out.readReg64 .x11 = width else out.pc = base + 0x494)
      rw [if_pos valid']
      exact ⟨by simp [out, fpc, BitVec.add_assoc],
        by change out.regs.read 10#5 = data
           rw [oRegs]
           simp (config := {decide := true}) [State.writeReg64, RegFile.read, RegFile.write],
        by simp [out, Reg.x11]⟩
    · intro r lower _
      have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
      have n10 : r ≠ 10#5 := fun h => (by decide : ¬ 19 ≤ (10#5).toNat) (h ▸ lower)
      have n11 : r ≠ 11#5 := fun h => (by decide : ¬ 19 ≤ (11#5).toNat) (h ▸ lower)
      have n12 : r ≠ 12#5 := fun h => (by decide : ¬ 19 ≤ (12#5).toNat) (h ▸ lower)
      change out.regs.read r = s.regs.read r
      rw [oRegs]
      simp (config := {decide := true}) [a, b, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        if_neg n9, if_neg n10, if_neg n11, if_neg n12]
  · let t := c.setPC (base + 0x494)
    have st : Step (program base target) c t := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, valid, cpc, t,
        BitVec.add_assoc] using branch
    refine ⟨t, .step sa (.step sb (.step sc (.step st (.refl t)))), rfl, rfl, live, ?_, ?_, ?_, ?_⟩
    · change b.readReg64 .x0 = _
      simp (config := {decide := true}) [a, b, Reg.x0, Reg.x9, Reg.x12]
    · change b.readReg64 .x21 = _
      simp (config := {decide := true}) [a, b, Reg.x9, Reg.x12, Reg.x21]
    · have invalid : kind ≠ 1 := valid
      change (if kind = 1 then t.pc = base + 0xf4 ∧ t.readReg64 .x10 = data ∧
        t.readReg64 .x11 = width else t.pc = base + 0x494)
      rw [if_neg invalid]
      rfl
    · intro r lower _
      have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
      have n12 : r ≠ 12#5 := fun h => (by decide : ¬ 19 ≤ (12#5).toNat) (h ▸ lower)
      change b.regs.read r = s.regs.read r
      simp (config := {decide := true}) [a, b, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        if_neg n9, if_neg n12]

end Discv5.ENRDecode.ARM64
