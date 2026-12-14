import ImportedProofs.Discv5ENRDecode.ARM64AuthEntry
import ImportedProofs.Discv5ENRDecode.ARM64LinkedBytes

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def decompressReturnGate (base : BitVec 64) (s : State) : State :=
  (((s.writeReg64 .x9 (s.readReg64 .x0)).writeReg64 .x0 4).setPC
    (base + if s.readReg64 .x0 = 0 then 0x3ec else 0x494))

theorem decompressReturnGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x3e0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (decompressReturnGate base s) := by
  let a := (s.writeReg64 .x9 (s.readReg64 .x0)).advancePC
  let b := (a.writeReg64 .x0 4).advancePC
  have wa : instruction base target 248 = some (.logicalShift .W64 .ORR .x9 .xzr .x0 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 249 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 250 = some (.cbz .W64 true .x9 0xac) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3e4 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x3e8 := by simp [b, apc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.x9, Reg.x0] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := stepLoaded (by decide) wb apc loaded live
  have saved : b.readReg64 .x9 = s.readReg64 .x0 := by simp [b, a, Reg.x9, Reg.x0]
  have sc : Step (program base target) b (decompressReturnGate base s) := by
    have shape : decompressReturnGate base s =
      b.setPC (base + if s.readReg64 .x0 = 0#64 then 0x3ec else 0x494) := rfl
    rw [shape]
    have step := stepLoaded (by decide) wc bpc loaded live
    by_cases ok : s.readReg64 .x0 = 0#64
    · have next : b.pc + 4#64 = base + 0x3ec := by rw [bpc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, State.readReg, saved, ok, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, State.readReg, saved, ok, bpc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.step sc (.refl _)))

def pointHashEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let a := s.writeReg64 .x0 (s.readReg64 .x20 + 376)
  let b := a.writeReg64 .x1 64
  let c := b.writeReg64 .x2 (s.readReg64 .x21)
  let d := c.writeReg64 .x3 1
  (d.writeReg64 .lr (base + 0x400)).setPC (target .hash)

/-- Send the 64 decompressed point bytes to the Keccak selector, with
the digest destination at the first byte of the ENR output. -/
theorem pointHashEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x3ec) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .hash - (base + 0x3fc) = imm.signExtend 64 <<< 2) :
    Steps (program base target) s (pointHashEntry base target s) := by
  let a := (s.writeReg64 .x0 (s.readReg64 .x20 + 376)).advancePC
  let b := (a.writeReg64 .x1 64).advancePC
  let c := (b.writeReg64 .x2 (s.readReg64 .x21)).advancePC
  let d := (c.writeReg64 .x3 1).advancePC
  let t := (d.writeReg64 .lr (d.pc + 4)).setPC (target .hash)
  have wa : instruction base target 251 = some (.addSubImm .W64 .ADD .x0 .x20 376 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 252 = some (.moveWide .W64 .MOVZ .x1 64 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 253 = some (.addSubImm .W64 .ADD .x2 .x21 0 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 254 = some (.moveWide .W64 .MOVZ .x3 1 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3f0 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x3f4 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x3f8 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x3fc := by simp [d, cpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have reg : b.readReg64 .x21 = s.readReg64 .x21 := by simp [b, a, Reg.x0, Reg.x1, Reg.x21]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, c, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := stepLoaded (by decide) wd cpc loaded live
  have st : Step (program base target) d t :=
    stepLinked (i := 255) (by decide) (by decide) (by decide) disp dpc loaded live
  have next : d.pc + 4#64 = base + 0x400 := by rw [dpc, BitVec.add_assoc]; rfl
  have eq : t = pointHashEntry base target s :=
    congrArg (fun link => (d.writeReg64 .lr link).setPC (target .hash)) next
  exact eq ▸ .step sa (.step sb (.step sc (.step sd (.step st (.refl _)))))

def contentHashEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let input := s.readReg64 .x20 + 72
  let a := s.writeReg64 .x1 (s.readReg64 .x0 - input)
  let b := a.writeReg64 .x0 input
  let c := b.writeReg64 .x2 (s.readReg64 .x20 + 440)
  let d := c.writeReg64 .x3 1
  (d.writeReg64 .lr (base + 0x468)).setPC (target .hash)

/-- Hash the reconstructed list from its scratch base up to the cursor
returned by the content copy, using the native Keccak selector. -/
theorem contentHashEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x450) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .hash - (base + 0x464) = imm.signExtend 64 <<< 2) :
    Steps (program base target) s (contentHashEntry base target s) := by
  let input := s.readReg64 .x20 + 72
  let a := (s.writeReg64 .x1 input).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x0 - input)).advancePC
  let c := (b.writeReg64 .x0 input).advancePC
  let d := (c.writeReg64 .x2 (s.readReg64 .x20 + 440)).advancePC
  let e := (d.writeReg64 .x3 1).advancePC
  let t := (e.writeReg64 .lr (e.pc + 4)).setPC (target .hash)
  have wa : instruction base target 276 = some (.addSubImm .W64 .ADD .x1 .x20 72 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 277 = some (.addSubShift .W64 .SUB .x1 .x0 .x1 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 278 = some (.addSubImm .W64 .ADD .x0 .x20 72 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 279 = some (.addSubImm .W64 .ADD .x2 .x20 440 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 280 = some (.moveWide .W64 .MOVZ .x3 1 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x454 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x458 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x45c := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x460 := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x464 := by simp [e, dpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, input, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have aa : a.readReg64 .x1 = input := by simp [a, Reg.x1]
    have ax : a.readReg64 .x0 = s.readReg64 .x0 := by simp [a, Reg.x0, Reg.x1]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, b, aa, ax, Crypto.ARM64.Imported.addWithCarry64_sub] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have reg : b.readReg64 .x20 = s.readReg64 .x20 := by simp [b, a, Reg.x1, Reg.x20]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, c, input, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := by
    have reg : c.readReg64 .x20 = s.readReg64 .x20 := by simp [c, b, a, Reg.x0, Reg.x1, Reg.x20]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, d, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wd cpc loaded live
  have se : Step (program base target) d e := stepLoaded (by decide) we dpc loaded live
  have st : Step (program base target) e t :=
    stepLinked (i := 281) (by decide) (by decide) (by decide) disp epc loaded live
  have next : e.pc + 4#64 = base + 0x468 := by rw [epc, BitVec.add_assoc]; rfl
  have eq : t = contentHashEntry base target s := by
    have regs : a.writeReg64 .x1 (s.readReg64 .x0 - input) =
        (s.writeReg64 .x1 (s.readReg64 .x0 - input)).advancePC := by
      simp [a, State.writeReg64, State.advancePC, RegFile.write]
      funext i
      by_cases h : i = 1#5 <;> simp [h]
    have link := congrArg (fun link => (e.writeReg64 .lr link).setPC (target .hash)) next
    refine link.trans ?_
    simp only [e, d, c, b, regs, contentHashEntry]
    rfl
  exact eq ▸ .step sa (.step sb (.step sc (.step sd (.step se (.step st (.refl _))))))

end Discv5.ENRDecode.ARM64
