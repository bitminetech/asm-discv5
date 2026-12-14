import ImportedProofs.Discv5ENRDecode.ARM64VerifyReturn
import ImportedProofs.Discv5ENRDecode.ARM64Signature
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def requiredKeysGate (base : BitVec 64) (s : State) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 .x28) (~~~(3#64)) true).2).setPC
    (base + if s.readReg64 .x28 = 3 then 0x3d0 else 0x494)

theorem requiredKeysGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x3c8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (requiredKeysGate base s) := by
  let bits := s.readReg64 .x28
  let a := (s.setPState (AddWithCarry64 bits (~~~(3#64)) true).2).advancePC
  have wa : instruction base target 242 = some (.addSubImm .W64 .SUBS .xzr .x28 3 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 243 = some (.bCond .NE 0xc8) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3cc := by simp [a, pc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.writeReg, a, bits, Reg.x28] using stepLoaded (by decide) wa pc loaded live
  have equal : a.pstate.z = (bits == 3#64) := subZero bits 3
  have st : Step (program base target) a (requiredKeysGate base s) := by
    have shape : requiredKeysGate base s =
      a.setPC (base + if bits = 3#64 then 0x3d0 else 0x494) := rfl
    rw [shape]
    have step := stepLoaded (by decide) wt apc loaded live
    by_cases yes : bits = 3#64
    · have next : a.pc + 4#64 = base + 0x3d0 := by rw [apc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, equal, yes,
        next, State.advancePC] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, equal, yes, apc,
        BitVec.add_assoc] using step
  exact .step sa (.step st (.refl _))

def decompressEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let m := s.mem.write64 (s.readReg64 .x21 + 128) (s.readReg64 .x27)
  let a := (s.setMem m).advancePC
  let b := (a.writeReg64 .x0 (s.readReg64 .x21 + 32)).advancePC
  let c := (b.writeReg64 .x1 (s.readReg64 .x20 + 376)).advancePC
  (c.writeReg64 .lr (base + 0x3e0)).setPC (target .decompress)

/-- After both required keys, publish the pair count and call the checked
decompressor on the compressed key and the point area in ENR scratch. -/
theorem decompressEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x3d0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .decompress - (base + 0x3dc) = imm.signExtend 64 <<< 2)
    (write : s.mem.canWrite (s.readReg64 .x21 + 128#64) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 128 + BitVec.ofNat 64 j) :
    Steps (program base target) s (decompressEntry base target s) := by
  let a := (s.setMem (s.mem.write64 (s.readReg64 .x21 + 128) (s.readReg64 .x27))).advancePC
  let b := (a.writeReg64 .x0 (s.readReg64 .x21 + 32)).advancePC
  let c := (b.writeReg64 .x1 (s.readReg64 .x20 + 376)).advancePC
  let t := (c.writeReg64 .lr (c.pc + 4)).setPC (target .decompress)
  have wa : instruction base target 244 = some (.str .X64 .x27 (.Offset .x21 128)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 245 = some (.addSubImm .W64 .ADD .x0 .x21 32 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 246 = some (.addSubImm .W64 .ADD .x1 .x20 376 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3d4 := by simp [a, pc, State.setMem, BitVec.add_assoc]
  have bpc : b.pc = base + 0x3d8 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x3dc := by simp [c, bpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    change s.mem.canWrite (s.readReg64 (.gpr 21#5) + 128#64) 8 = true at write
    simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, a, Reg.x21, write] using
      stepLoaded (by decide) wa pc loaded live
  have aLoaded : (program base target).CodeLoaded a.mem := loadedAfterWordStore loaded apart
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have a21 : a.readReg64 .x21 = s.readReg64 .x21 := rfl
  have sb : Step (program base target) a b := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.writeReg, a21, b, add] using stepLoaded (by decide) wb apc aLoaded live
  have b20 : b.readReg64 .x20 = s.readReg64 .x20 := by
    simp (config := {decide := true}) [b, a, Reg.x0, Reg.x20]
  have sc : Step (program base target) b c := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.writeReg, b20, c, add] using stepLoaded (by decide) wc bpc aLoaded live
  have st : Step (program base target) c t :=
    stepLinked (i := 247) (by decide) (by decide) (by decide) disp cpc aLoaded live
  have eq : t = decompressEntry base target s := by
    have next : c.pc + 4#64 = base + 0x3e0 := by rw [cpc, BitVec.add_assoc]; rfl
    exact congrArg (fun link => (c.writeReg64 .lr link).setPC (target .decompress)) next
  exact eq ▸ .step sa (.step sb (.step sc (.step st (.refl _))))

end Discv5.ENRDecode.ARM64
