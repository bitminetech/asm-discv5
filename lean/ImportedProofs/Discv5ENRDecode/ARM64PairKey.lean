import ImportedProofs.Discv5ENRDecode.ARM64PairGate

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem registerOverwrite (regs : RegFile) (r : BitVec 5) (a b : BitVec 64) :
    (regs.write r a).write r b = regs.write r b := by
  cases regs with
  | mk slots =>
    simp only [RegFile.write, RegFile.mk.injEq]
    funext i
    by_cases same : i = r <;> simp [same]

def pairKeyRow (s : State) : BitVec 64 := s.readReg64 .x23 + (s.readReg64 .x25 <<< 5)

def pairKeySelect (base : BitVec 64) (s : State) : State :=
  let row := pairKeyRow s
  let kind := s.mem.read64 row
  let a := (s.writeReg64 .x13 (s.readReg64 .x25)).writeReg64 .x12 row
  let b := (a.writeReg64 .x9 kind).setPState (AddWithCarry64 kind (~~~1#64) true).2
  if kind = 1 then
    ((b.writeReg64 .x14 (s.readReg64 .x22 + s.mem.read64 (row + 8))).writeReg64
      .x15 (s.mem.read64 (row + 16))).setPC (base + 0x154)
  else b.setPC (base + 0x494)

/-- A pair key must be a byte string before the code loads its pointer and width. -/
theorem pairKeySelect_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x134) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (kindRead : s.mem.canRead (pairKeyRow s) 8 = true)
    (offRead : s.mem.canRead (pairKeyRow s + 8) 8 = true)
    (lenRead : s.mem.canRead (pairKeyRow s + 16) 8 = true) :
    Steps (program base target) s (pairKeySelect base s) := by
  let row := pairKeyRow s
  let kind := s.mem.read64 row
  let off := s.mem.read64 (row + 8)
  let len := s.mem.read64 (row + 16)
  let data := s.readReg64 .x22 + off
  let a := (s.writeReg64 .x13 (s.readReg64 .x25)).advancePC
  let b := (a.writeReg64 .x12 row).advancePC
  let c := (b.writeReg64 .x9 kind).advancePC
  let d := (c.setPState (AddWithCarry64 kind (~~~1#64) true).2).advancePC
  let e := d.advancePC
  let f := (e.writeReg64 .x14 off).advancePC
  let g := (f.writeReg64 .x14 data).advancePC
  let t := (g.writeReg64 .x15 len).advancePC
  have wa : instruction base target 77 = some (.logicalShift .W64 .ORR .x13 .xzr .x25 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 78 = some (.addSubShift .W64 .ADD .x12 .x23 .x13 .LSL 5) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 79 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 80 = some (.addSubImm .W64 .SUBS .xzr .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 81 = some (.bCond .NE 0x350) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 82 = some (.ldr .W64 .X64 false .x14 (.Offset .x12 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wg : instruction base target 83 = some (.addSubShift .W64 .ADD .x14 .x22 .x14 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 84 = some (.ldr .W64 .X64 false .x15 (.Offset .x12 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x138 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x13c := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x140 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x144 := by simp [d, cpc, State.setPState, BitVec.add_assoc]
  have epc : e.pc = base + 0x148 := by simp [e, dpc, BitVec.add_assoc]
  have fpc : f.pc = base + 0x14c := by simp [f, epc, BitVec.add_assoc]
  have gpc : g.pc = base + 0x150 := by simp [g, fpc, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.xzr] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, add, a, b, row, pairKeyRow, Reg.x12, Reg.x13, Reg.x23] using step
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc loaded live
    have b12 : b.readReg64 .x12 = row := by simp [b, Reg.x12]
    have grant : b.mem.canRead row 8 = true := kindRead
    have value : b.mem.read64 row = kind := rfl
    have eval : (program base target).evalInst
        (.ldr .W64 .X64 false .x9 (.Offset .x12 0)) b =
        (b.writeReg64 .x9 kind).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
        State.writeReg, b12, Reg.x12, Reg.x9]
      rw [grant, value]
      rfl
    change Step (program base target) b ((b.writeReg64 .x9 kind).advancePC)
    exact eval ▸ step
  have sd : Step (program base target) c d := by
    have step := stepLoaded (by decide) wd cpc loaded live
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, c, d, Reg.x9] using step
  have flag : d.pstate.z = (kind == 1#64) := subZero kind 1#64
  have branch := stepLoaded (by decide) we dpc
    (show (program base target).CodeLoaded d.mem from loaded) (show d.status = .Running from live)
  have head {out : State} (tail : Steps (program base target) d out) :
      Steps (program base target) s out := .step sa (.step sb (.step sc (.step sd tail)))
  by_cases valid : kind = 1#64
  · have se : Step (program base target) d e := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, valid, e] using branch
    have e12 : e.readReg64 .x12 = row := by
      change c.readReg64 .x12 = _
      simp (config := {decide := true}) [c, b, Reg.x9, Reg.x12]
    have sf : Step (program base target) e f := by
      have step := stepLoaded (by decide) wf epc loaded live
      have grant : e.mem.canRead (row + 8#64) 8 = true := offRead
      have value : e.mem.read64 (row + 8#64) = off := rfl
      have eval : (program base target).evalInst
          (.ldr .W64 .X64 false .x14 (.Offset .x12 8)) e =
          (e.writeReg64 .x14 off).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
          State.writeReg, e12, Reg.x12, Reg.x14]
        rw [grant, value]
        rfl
      change Step (program base target) e ((e.writeReg64 .x14 off).advancePC)
      exact eval ▸ step
    have f22 : f.readReg64 .x22 = s.readReg64 .x22 := by
      change (c.writeReg64 .x14 off).readReg64 .x22 = _
      simp (config := {decide := true}) [a, b, c, Reg.x9, Reg.x12, Reg.x13, Reg.x14, Reg.x22]
    have sg : Step (program base target) f g := by
      have step := stepLoaded (by decide) wg fpc loaded live
      have f14 : f.readReg64 .x14 = off := by simp [f, Reg.x14]
      simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
        State.writeReg, add, g, data, f14, f22, Reg.x14, Reg.x22] using step
    have g12 : g.readReg64 .x12 = row := by
      have regs : g.regs = ((e.writeReg64 .x14 off).writeReg64 .x14 data).regs := rfl
      change g.regs.read 12#5 = row
      rw [regs]
      have orig : e.regs.read 12#5 = row := e12
      simpa (config := {decide := true}) [State.writeReg64, RegFile.read, RegFile.write] using orig
    have st : Step (program base target) g t := by
      have step := stepLoaded (by decide) wt gpc loaded live
      have grant : g.mem.canRead (row + 16#64) 8 = true := lenRead
      have value : g.mem.read64 (row + 16#64) = len := rfl
      have eval : (program base target).evalInst
          (.ldr .W64 .X64 false .x15 (.Offset .x12 16)) g =
          (g.writeReg64 .x15 len).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
          State.writeReg, g12, Reg.x12, Reg.x15]
        rw [grant, value]
        rfl
      change Step (program base target) g ((g.writeReg64 .x15 len).advancePC)
      exact eval ▸ step
    have eq : t = pairKeySelect base s := by
      unfold pairKeySelect
      dsimp only
      have valid' : s.mem.read64 (pairKeyRow s) = 1 := valid
      rw [if_pos valid']
      simp [t, g, f, e, d, c, b, a, row, data, off, len, kind, State.advancePC,
        State.setPC, State.writeReg64, State.setPState, pc, BitVec.add_assoc, registerOverwrite]
    have chain : Steps (program base target) s t :=
      head (.step se (.step sf (.step sg (.step st (.refl t)))))
    exact eq ▸ chain
  · let bad := d.setPC (base + 0x494)
    have step : Step (program base target) d bad := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, valid, dpc, bad,
        BitVec.add_assoc] using branch
    have eq : bad = pairKeySelect base s := by
      unfold pairKeySelect
      dsimp only
      have invalid : s.mem.read64 (pairKeyRow s) ≠ 1 := valid
      rw [if_neg invalid]
      rfl
    exact eq ▸ head (.step step (.refl bad))

end Discv5.ENRDecode.ARM64
