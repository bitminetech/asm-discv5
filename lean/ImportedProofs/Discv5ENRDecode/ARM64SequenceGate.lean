import ImportedProofs.Discv5ENRDecode.ARM64Gate
import ImportedProofs.Discv5ENRDecode.ARM64SequenceCall

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The sequence payload must fit one word and have no leading zero. The
empty payload is canonical zero and does not require a byte read. -/
theorem sequenceUintGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xf4) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : 0 < (s.readReg64 .x11).toNat → (s.readReg64 .x11).toNat ≤ 8 →
      s.mem.canRead (s.readReg64 .x10) 1 = true) :
    let n := (s.readReg64 .x11).toNat
    let valid := n ≤ 8 ∧ (n = 0 ∨ s.mem.read8 (s.readReg64 .x10) ≠ 0)
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x10 = s.readReg64 .x10 ∧
      t.readReg64 .x11 = s.readReg64 .x11 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.pc = base + (if valid then 0x108 else 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  dsimp only
  let width := s.readReg64 .x11
  let data := s.readReg64 .x10
  let byte := s.mem.read8 data
  let a := (s.setPState (AddWithCarry64 width (~~~8#64) true).2).advancePC
  let b := a.advancePC
  let c := b.advancePC
  let d := (c.writeReg64 .x9 (byte.zeroExtend 64)).advancePC
  have wa : instruction base target 61 = some (.addSubImm .W64 .SUBS .xzr .x11 8 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 62 = some (.bCond .HI 0x39c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 63 = some (.cbz .W64 false .x11 0xc) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 64 = some (.ldr .W32 .B8 false .x9 (.Offset .x10 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 65 = some (.cbz .W32 false .x9 0x390) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0xf8 := by simp [a, pc, State.setPState, BitVec.add_assoc]
  have bpc : b.pc = base + 0xfc := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x100 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x104 := by simp [d, cpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, width, a] using step
  have carry : a.pstate.c = decide (8 ≤ width.toNat) :=
    Crypto.ARM64.Imported.carry64_sub_ge width 8#64
  have zero : a.pstate.z = decide (width.toNat = 8) := by
    change ((AddWithCarry64 width (~~~8#64) true).1 == 0) = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have equal := congrArg (fun x : BitVec 64 => x + 8#64) h
      change width - 8#64 + 8#64 = 0#64 + 8#64 at equal
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at equal
      exact congrArg BitVec.toNat equal
    · intro h
      have equal : width = 8#64 := BitVec.eq_of_toNat_eq h
      rw [equal, BitVec.sub_self]
      rfl
  have cc : ConditionHolds .HI a.pstate = decide (8 < width.toNat) := by
    simp only [ConditionHolds, carry, zero]
    by_cases ge : 8 ≤ width.toNat <;> by_cases eq : width.toNat = 8 <;>
      simp [ge, eq, show (8 < width.toNat) ↔ 8 ≤ width.toNat ∧ width.toNat ≠ 8 by omega]
  have cmp := stepLoaded (by decide) wb apc
    (show (program base target).CodeLoaded a.mem from loaded) (show a.status = .Running from live)
  by_cases oversized : 8 < width.toNat
  · let t := a.setPC (base + 0x494)
    have st : Step (program base target) a t := by
      simpa [Program.evalInst, execInstWithSvc, cc, oversized, apc, t, BitVec.add_assoc] using cmp
    have invalid : ¬(width.toNat ≤ 8 ∧ (width.toNat = 0 ∨ byte ≠ 0)) :=
      fun h => (Nat.not_le.mpr oversized) h.1
    refine ⟨t, .step sa (.step st (.refl t)), rfl, rfl, live, rfl, rfl, rfl, rfl, ?_, fun _ _ _ => rfl⟩
    change base + 0x494 = base + (if width.toNat ≤ 8 ∧ (width.toNat = 0 ∨ byte ≠ 0) then 0x108 else 0x494)
    rw [if_neg invalid]
  · have sb : Step (program base target) a b := by
      simpa [Program.evalInst, execInstWithSvc, cc, oversized, b] using cmp
    have cb := stepLoaded (by decide) wc bpc
      (show (program base target).CodeLoaded b.mem from loaded) (show b.status = .Running from live)
    have b11 : b.readReg64 .x11 = width := rfl
    by_cases empty : width = 0#64
    · let t := b.setPC (base + 0x108)
      have st : Step (program base target) b t := by
        simpa [Program.evalInst, execInstWithSvc, State.readReg, b11, empty, bpc, t, BitVec.add_assoc] using cb
      refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, rfl, rfl, rfl, rfl, ?_, fun _ _ _ => rfl⟩
      change base + 0x108 = base + (if width.toNat ≤ 8 ∧ (width.toNat = 0 ∨ byte ≠ 0) then 0x108 else 0x494)
      simp [empty]
    · have sc : Step (program base target) b c := by
        simpa [Program.evalInst, execInstWithSvc, State.readReg, b11, empty, c] using cb
      have nonzero : width.toNat ≠ 0 := fun eq => empty (BitVec.eq_of_toNat_eq eq)
      have grant : c.mem.canRead (c.readReg64 .x10) 1 = true :=
        read (Nat.pos_of_ne_zero nonzero) (Nat.le_of_not_gt oversized)
      have sd : Step (program base target) c d := by
        have step := stepLoaded (by decide) wd cpc
          (show (program base target).CodeLoaded c.mem from loaded) (show c.status = .Running from live)
        change c.mem.canRead (c.readReg64 (.gpr 10#5)) 1 = true at grant
        simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
          State.writeReg, Reg.x9, Reg.x10, grant, d, byte, data, BitVec.truncate_eq_setWidth] using step
      let t := d.setPC (base + (if byte = 0#8 then 0x494 else 0x108))
      have val : d.readReg .W32 .x9 = byte.zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        simp [d, State.readReg, State.readReg32, Reg.x9, BitVec.truncate_eq_setWidth,
          BitVec.zeroExtend]
      have st : Step (program base target) d t := by
        have step := stepLoaded (by decide) wt dpc
          (show (program base target).CodeLoaded d.mem from loaded) (show d.status = .Running from live)
        by_cases firstZero : byte = 0#8
        · simpa [Program.evalInst, execInstWithSvc, val, firstZero, dpc, t, BitVec.add_assoc] using step
        · have notZero : byte.zeroExtend 64 ≠ 0#64 := by
            intro h
            apply firstZero
            have small : byte.toNat < 18446744073709551616 := by have := byte.isLt; omega
            exact BitVec.eq_of_toNat_eq (by
              simpa [BitVec.zeroExtend, Nat.mod_eq_of_lt small] using congrArg BitVec.toNat h)
          simpa [Program.evalInst, execInstWithSvc, val, notZero, firstZero, dpc, t,
            State.advancePC, BitVec.add_assoc] using step
      refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))), rfl, rfl, live,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change d.readReg64 .x0 = _
        simp (config := {decide := true}) [d, Reg.x9, Reg.x0]; rfl
      · change d.readReg64 .x10 = _
        simp (config := {decide := true}) [d, Reg.x9, Reg.x10]; rfl
      · change d.readReg64 .x11 = _
        simp (config := {decide := true}) [d, Reg.x9, Reg.x11]; rfl
      · change d.readReg64 .x21 = _
        simp (config := {decide := true}) [d, Reg.x9, Reg.x21]; rfl
      · change base + (if byte = 0#8 then 0x494 else 0x108) =
          base + (if width.toNat ≤ 8 ∧ (width.toNat = 0 ∨ byte ≠ 0#8) then 0x108 else 0x494)
        by_cases firstZero : byte = 0#8 <;> simp [firstZero, nonzero, Nat.le_of_not_gt oversized]
      · intro r lower _
        have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
        change (s.regs.write 9#5 _).read r = s.regs.read r
        simp (config := {decide := true}) [RegFile.read, RegFile.write, n9]

set_option maxHeartbeats 1200000 in
/-- Starting with the sequence row's payload pointer and width, the native
guard and linked byte loader agree with the canonical unsigned field rule. -/
theorem checkAndPublishSequence {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} {n : Nat}
    (pc : s.pc = base + 0xf4) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .loadBE - (base + 0x110) = imm.signExtend 64 <<< 2)
    (bound : n < 2^64) (count : s.readReg64 .x11 = BitVec.ofNat 64 n)
    (image : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (codeExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64)
    (inputExtent : (s.readReg64 .x10).toNat + n ≤ 2 ^ 64)
    (readable : Discv5.LoadBE.ARM64.Readable s.mem (s.readReg64 .x10) n)
    (aligned : s.sp.toNat % 16 = 0) (linkAligned : (base + 0x114#64).toNat % 4 = 0)
    (write : s.mem.canWrite (s.readReg64 .x21 + 72) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 72 + BitVec.ofNat 64 j) :
    let valid := n ≤ 8 ∧ (n = 0 ∨ s.mem.read8 (s.readReg64 .x10) ≠ 0)
    ∃ t, Steps (program base target) s t ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.pc = base + (if valid then 0x11c else 0x494) ∧
      t.mem = (if valid then s.mem.write64 (s.readReg64 .x21 + 72) (BitVec.ofNat 64
        (Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) n)))
        else s.mem) ∧
      t.readReg64 .x0 = (if valid then 4 else s.readReg64 .x0) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  dsimp only
  have width : (s.readReg64 .x11).toNat = n := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have first : 0 < (s.readReg64 .x11).toNat → (s.readReg64 .x11).toNat ≤ 8 →
      s.mem.canRead (s.readReg64 .x10) 1 = true := by
    rw [width]
    intro positive _
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readable 0 positive
  obtain ⟨a, sa, am, asp, arun, a0, a10, a11, a21, apc, kept⟩ := sequenceUintGate pc live loaded first
  rw [width] at apc
  by_cases valid : n ≤ 8 ∧ (n = 0 ∨ s.mem.read8 (s.readReg64 .x10) ≠ 0)
  · simp only [if_pos valid] at apc ⊢
    have read : Discv5.LoadBE.ARM64.Readable a.mem (a.readReg64 .x10) n :=
      am.symm ▸ (a10.symm ▸ readable)
    have grant : a.mem.canWrite (a.readReg64 .x21 + 72) 8 = true :=
      am.symm ▸ (a21.symm ▸ write)
    have separation : ∀ i < (program base target).code.length, ∀ j < 8,
        base + BitVec.ofNat 64 i ≠ a.readReg64 .x21 + 72 + BitVec.ofNat 64 j :=
      a21.symm ▸ apart
    obtain ⟨t, atLoad, tpc, trun, tsp, t0, tm, held⟩ :=
      runSequenceLoad apc arun (am.symm ▸ loaded) disp valid.1 (a11.trans count)
        (am.symm ▸ image) codeExtent (a10.symm ▸ inputExtent) read (asp.symm ▸ aligned)
        linkAligned grant separation
    refine ⟨t, appendSteps sa atLoad, trun, tsp.trans asp, tpc, ?_, t0, fun r lo hi => (held r lo hi).trans (kept r lo hi)⟩
    rw [tm, am, a21, a10]
  · simp only [if_neg valid] at apc ⊢
    exact ⟨a, sa, arun, asp, apc, am, a0, kept⟩

end Discv5.ENRDecode.ARM64
