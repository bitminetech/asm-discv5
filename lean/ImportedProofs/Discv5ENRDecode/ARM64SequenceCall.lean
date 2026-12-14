import ImportedProofs.Discv5ENRDecode.ARM64LoadBECall
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64

open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The sequence-number call forwards the validated byte span and links back
to the store in the ENR output. -/
theorem enterSequenceLoad {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x108) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .loadBE - (base + 0x110) = imm.signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ t.pc = target .loadBE ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.readReg64 .lr = base + 0x114 ∧
      t.readReg64 .x0 = s.readReg64 .x10 ∧ t.readReg64 .x1 = s.readReg64 .x11 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.regs.read r = s.regs.read r) := by
  let a := (s.writeReg64 .x0 (s.readReg64 .x10)).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x11)).advancePC
  let t := (b.writeReg64 .lr (b.pc + 4)).setPC (target .loadBE)
  have first : instruction base target 66 = some (.logicalShift .W64 .ORR .x0 .xzr .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have second : instruction base target 67 = some (.logicalShift .W64 .ORR .x1 .xzr .x11 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x10c := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x110 := by simp [b, apc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) first pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.x0, Reg.x10] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) second apc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, b, Reg.x0, Reg.x1, Reg.x11] using step
  have st : Step (program base target) b t :=
    stepLinked (i := 68) (by decide) (by decide) (by decide) disp bpc loaded live
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, live, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change (b.writeReg64 .lr (b.pc + 4)).readReg64 .lr = _
    simp [Reg.lr, bpc, BitVec.add_assoc]
  · change (b.writeReg64 .lr _).readReg64 .x0 = _
    simp (config := {decide := true}) [a, b, Reg.x0, Reg.x1, Reg.lr]
  · change (b.writeReg64 .lr _).readReg64 .x1 = _
    simp (config := {decide := true}) [b, Reg.x1, Reg.lr]
  · intro r lower upper
    have n0 : r ≠ 0#5 := fun h => (by decide : ¬ 19 ≤ (0#5).toNat) (h ▸ lower)
    have n1 : r ≠ 1#5 := fun h => (by decide : ¬ 19 ≤ (1#5).toNat) (h ▸ lower)
    have n30 : r ≠ 30#5 := fun h => (by decide : ¬ (30#5).toNat ≤ 24) (h ▸ upper)
    change (((s.regs.write 0#5 (s.readReg64 .x10)).write 1#5 (a.readReg64 .x11)).write 30#5 (b.pc + 4)).read r = s.regs.read r
    simp (config := {decide := true}) [RegFile.read, RegFile.write, n0, n1, n30]

/-- Store the helper's returned number and restore the default error status
before checking the pair list. -/
theorem publishSequence {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x114) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (write : s.mem.canWrite (s.readReg64 .x21 + 72) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 72 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x11c ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = 4 ∧
      t.mem = s.mem.write64 (s.readReg64 .x21 + 72) (s.readReg64 .x0) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.regs.read r = s.regs.read r) := by
  let a := (s.setMem (s.mem.write64 (s.readReg64 .x21 + 72) (s.readReg64 .x0))).advancePC
  let t := (a.writeReg64 .x0 4).advancePC
  have first : instruction base target 69 = some (.str .X64 .x0 (.Offset .x21 72)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have second : instruction base target 70 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x118 := by simp [a, pc, State.setMem, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) first pc loaded live
    change s.mem.canWrite (s.readReg64 (.gpr 21#5) + 72#64) 8 = true at write
    simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, a, Reg.x21, write] using step
  have aLoaded : (program base target).CodeLoaded a.mem := loadedAfterWordStore loaded apart
  have st : Step (program base target) a t := stepLoaded (by decide) second apc aLoaded live
  refine ⟨t, .step sa (.step st (.refl t)), by simp [t, apc, BitVec.add_assoc], live, rfl,
    by simp [t, Reg.x0], rfl, ?_⟩
  intro r lower _
  have n0 : r ≠ 0#5 := fun h => (by decide : ¬ 19 ≤ (0#5).toNat) (h ▸ lower)
  change (s.regs.write 0#5 4).read r = s.regs.read r
  simp (config := {decide := true}) [RegFile.read, RegFile.write, n0]

set_option maxHeartbeats 600000 in
/-- Run the validated sequence span through the linked checked byte loader
and publish its value in the native ENR sequence field. -/
theorem runSequenceLoad {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} {n : Nat}
    (pc : s.pc = base + 0x108) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .loadBE - (base + 0x110) = imm.signExtend 64 <<< 2)
    (size : n ≤ 8) (count : s.readReg64 .x11 = BitVec.ofNat 64 n)
    (image : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (codeExtent : LoadLayout base target)
    (inputExtent : (s.readReg64 .x10).toNat + n ≤ 2 ^ 64)
    (readable : Discv5.LoadBE.ARM64.Readable s.mem (s.readReg64 .x10) n)
    (aligned : s.sp.toNat % 16 = 0) (linkAligned : (base + 0x114#64).toNat % 4 = 0)
    (write : s.mem.canWrite (s.readReg64 .x21 + 72) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 72 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x11c ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = 4 ∧
      t.mem = s.mem.write64 (s.readReg64 .x21 + 72) (BitVec.ofNat 64
        (Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) n))) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.regs.read r = s.regs.read r) := by
  obtain ⟨a, sa, entryPC, running, stack, memory, link, arg0, arg1, argRegs⟩ :=
    enterSequenceLoad pc live loaded disp
  have entry : Discv5.LoadBE.ARM64.CallEntry a n := by
    refine ⟨running, size, arg1.trans count, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact memory.symm ▸ (entryPC.symm ▸ image)
    · rw [entryPC]; exact codeExtent.valid
    · change (a.readReg64 .x0).toNat + n ≤ 2 ^ 64
      rwa [arg0]
    · exact memory.symm ▸ (arg0.symm ▸ readable)
    · exact stack.symm ▸ aligned
    · exact link.symm ▸ linkAligned
  obtain ⟨b, ab, bpc, brun, value, keep⟩ :=
    loadBERunsInCaller (base := base) entryPC entry codeExtent 0x114 link (by decide) (memory.symm ▸ loaded)
  have bm := keep.memory.trans memory
  have b21 : b.readReg64 .x21 = s.readReg64 .x21 :=
    (keep.otherRegisters 21#5 (by decide) (by decide) (by decide) (by decide)).trans (argRegs 21#5 (by decide) (by decide))
  obtain ⟨t, bt, tpc, trun, sp, status, output, kept⟩ :=
    publishSequence (bpc.trans link) brun (bm.symm ▸ loaded)
      (by rwa [bm, b21]) (by rwa [b21])
  have b0 : b.readReg64 .x0 = BitVec.ofNat 64
      (Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) n)) := by
    rw [memory, arg0] at value
    rw [← value]
    exact (BitVec.ofNat_toNat 64 (b.readReg64 .x0)).symm
  refine ⟨t, appendSteps (appendSteps sa ab) bt, tpc, trun,
    sp.trans (keep.stack.trans stack), status, by rw [output, bm, b21, b0], ?_⟩
  intro r lower upper
  have n0 : r ≠ 0#5 := fun h => (by decide : ¬ 19 ≤ (0#5).toNat) (h ▸ lower)
  have n1 : r ≠ 1#5 := fun h => (by decide : ¬ 19 ≤ (1#5).toNat) (h ▸ lower)
  have n2 : r ≠ 2#5 := fun h => (by decide : ¬ 19 ≤ (2#5).toNat) (h ▸ lower)
  have n3 : r ≠ 3#5 := fun h => (by decide : ¬ 19 ≤ (3#5).toNat) (h ▸ lower)
  have across : b.regs.read r = a.regs.read r := keep.otherRegisters r n0 n1 n2 n3
  exact (kept r lower upper).trans (across.trans (argRegs r lower upper))

end Discv5.ENRDecode.ARM64
