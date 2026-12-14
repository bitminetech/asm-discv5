import ImportedProofs.Discv5ENRDecode.ARM64PairValueGate

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def pairValueRow (s : State) : BitVec 64 := s.readReg64 .x23 + (s.readReg64 .x13 <<< 5)

def pairOutputAddress (s : State) : BitVec 64 :=
  s.readReg64 .x21 + 136 + s.readReg64 .x27 * 24

def pairAddresses (base : BitVec 64) (s : State) : State :=
  let a := (s.writeReg64 .x12 (pairValueRow s)).writeReg64 .x9 24
  let b := (a.writeReg64 .x9 (s.readReg64 .x27 * 24)).writeReg64 .x17 (s.readReg64 .x21 + 136)
  (b.writeReg64 .x17 (pairOutputAddress s)).setPC (base + 0x1c8)

/-- Compute the reported value row and the reserved output slot using the
actual item and pair strides. This phase leaves the table and output intact. -/
theorem pairAddresses_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1b4) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairAddresses base s) := by
  let a := (s.writeReg64 .x12 (pairValueRow s)).advancePC
  let b := (a.writeReg64 .x9 24).advancePC
  let c := (b.writeReg64 .x9 (s.readReg64 .x27 * 24)).advancePC
  let d := (c.writeReg64 .x17 (s.readReg64 .x21 + 136)).advancePC
  let t := (d.writeReg64 .x17 (pairOutputAddress s)).advancePC
  have wa : instruction base target 109 = some (.addSubShift .W64 .ADD .x12 .x23 .x13 .LSL 5) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 110 = some (.moveWide .W64 .MOVZ .x9 24 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 111 = some (.dataProc3 .W64 .MADD .x9 .x27 .x9 .xzr) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 112 = some (.addSubImm .W64 .ADD .x17 .x21 136 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 113 = some (.addSubShift .W64 .ADD .x17 .x17 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1b8 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x1bc := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x1c0 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x1c4 := by simp [d, cpc, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, add, a, pairValueRow] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, b] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have b27 : b.readReg64 .x27 = s.readReg64 .x27 := by
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12, Reg.x27]
    have b9 : b.readReg64 .x9 = 24 := by simp [b, Reg.x9]
    simpa [Program.evalInst, execInstWithSvc, execDataProc3, c, b27, b9, Reg.xzr] using
      stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := by
    have c21 : c.readReg64 .x21 = s.readReg64 .x21 := by
      simp (config := {decide := true}) [c, b, a, Reg.x9, Reg.x12, Reg.x21]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, d, add, c21] using stepLoaded (by decide) wd cpc loaded live
  have st : Step (program base target) d t := by
    have d9 : d.readReg64 .x9 = s.readReg64 .x27 * 24 := by
      simp (config := {decide := true}) [d, c, Reg.x9, Reg.x17]
    have d17 : d.readReg64 .x17 = s.readReg64 .x21 + 136 := by simp [d, Reg.x17]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, add, t, pairOutputAddress, d9, d17] using
      stepLoaded (by decide) wt dpc loaded live
  have eq : t = pairAddresses base s := by
    simp [t, d, c, b, a, pairAddresses, State.advancePC, State.setPC, State.writeReg64,
      pc, BitVec.add_assoc]
  exact eq ▸ (show Steps (program base target) s t from
    .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))))

end Discv5.ENRDecode.ARM64
