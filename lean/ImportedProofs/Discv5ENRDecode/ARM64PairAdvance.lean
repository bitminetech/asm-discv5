import ImportedProofs.Discv5ENRDecode.ARM64PairAddress

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def pairNextValueIndex (s : State) : BitVec 64 := s.readReg64 .x25 + 1

def pairNextValueRow (s : State) : BitVec 64 :=
  s.readReg64 .x23 + (pairNextValueIndex s <<< 5)

def pairAdvance (base : BitVec 64) (s : State) : State :=
  let index := pairNextValueIndex s
  let row := pairNextValueRow s
  let count := s.mem.read64 (row + 24)
  let a := (s.writeReg64 .x27 (s.readReg64 .x27 + 1)).writeReg64 .x13 index
  let b := (a.writeReg64 .x12 row).writeReg64 .x9 count
  (b.writeReg64 .x25 (index + count)).setPC (base + 0x12c)

/-- Advance over the value's entire pre-order subtree. For a byte string the
row count is one. The branch reaches the same bounded cursor gate for every value. -/
theorem pairAdvance_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x3b0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (pairNextValueRow s + 24#64) 8 = true) :
    Steps (program base target) s (pairAdvance base s) := by
  let index := pairNextValueIndex s
  let row := pairNextValueRow s
  let count := s.mem.read64 (row + 24#64)
  let a := (s.writeReg64 .x27 (s.readReg64 .x27 + 1)).advancePC
  let b := (a.writeReg64 .x13 index).advancePC
  let c := (b.writeReg64 .x12 row).advancePC
  let d := (c.writeReg64 .x9 count).advancePC
  let e := (d.writeReg64 .x25 (index + count)).advancePC
  have wa : instruction base target 236 = some (.addSubImm .W64 .ADD .x27 .x27 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 237 = some (.addSubImm .W64 .ADD .x13 .x25 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 238 = some (.addSubShift .W64 .ADD .x12 .x23 .x13 .LSL 5) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 239 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 24)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 240 = some (.addSubShift .W64 .ADD .x25 .x13 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 241 = some (.b (-0x298)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3b4 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x3b8 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x3bc := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x3c0 := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x3c4 := by simp [e, dpc, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have a25 : a.readReg64 .x25 = s.readReg64 .x25 := by
      simp (config := {decide := true}) [a, Reg.x25, Reg.x27]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a25, index, pairNextValueIndex, b, add] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have b23 : b.readReg64 .x23 = s.readReg64 .x23 := by
      simp (config := {decide := true}) [b, a, Reg.x13, Reg.x23, Reg.x27]
    have b13 : b.readReg64 .x13 = index := by simp [b, Reg.x13]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, b23, b13, index, row, pairNextValueRow, c, add] using
      stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := by
    have c12 : c.readReg64 .x12 = row := by simp [c, Reg.x12]
    have grant : c.mem.canRead (row + 24#64) 8 = true := read
    have value : c.mem.read64 (row + 24#64) = count := rfl
    have step := stepLoaded (by decide) wd cpc loaded live
    have eval : (program base target).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x12 24)) c =
        (c.writeReg64 .x9 count).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        c12, Reg.x12, Reg.x9]
      rw [grant, value]
      rfl
    change Step (program base target) c ((c.writeReg64 .x9 count).advancePC)
    exact eval ▸ step
  have se : Step (program base target) d e := by
    have d13 : d.readReg64 .x13 = index := by
      have rg : d.regs = ((b.writeReg64 .x12 row).writeReg64 .x9 count).regs := rfl
      change d.regs.read 13#5 = index
      rw [rg]
      simp (config := {decide := true}) [b, State.advancePC, State.writeReg64, RegFile.read, RegFile.write]
    have d9 : d.readReg64 .x9 = count := by simp [d, Reg.x9]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, d13, d9, add, e] using stepLoaded (by decide) we dpc loaded live
  have st : Step (program base target) e (pairAdvance base s) := by
    have eq : e.setPC (base + 0x12c) = pairAdvance base s := rfl
    rw [← eq]
    have step := stepLoaded (by decide) wt epc loaded live
    simpa [Program.evalInst, execInstWithSvc, epc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.step sc (.step sd (.step se (.step st (.refl _))))))

end Discv5.ENRDecode.ARM64
