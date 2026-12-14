import ImportedProofs.Discv5ENRDecode.ARM64Gate

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192

/-- The shared signature and sequence index checks may inspect a table row
only when the native parser reported it. -/
theorem tableIndexGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {index : BitVec 16} {jump : BitVec 64}
    (extent : 4 * (site + 2) < 2 ^ 64)
    (wa : instruction base target site = some (.moveWide .W64 .MOVZ .x13 index 0))
    (wb : instruction base target (site + 1) = some (.addSubShift .W64 .SUBS .xzr .x13 .x24 .LSL 0))
    (wt : instruction base target (site + 2) = some (.bCond .CS jump))
    (landing : BitVec.ofNat 64 (4 * (site + 2)) + jump = 0x494)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x13 = index.zeroExtend 64 ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
      t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
      t.pc = base + (if (s.readReg64 .x24).toNat ≤ index.toNat then 0x494 else BitVec.ofNat 64 (4 * (site + 3))) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  let count := s.readReg64 .x24
  let idx := index.zeroExtend 64
  let a := (s.writeReg64 .x13 idx).advancePC
  let b := (a.setPState (AddWithCarry64 idx (~~~count) true).2).advancePC
  let t := b.setPC (base + (if count.toNat ≤ index.toNat then 0x494 else BitVec.ofNat 64 (4 * (site + 3))))
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    simp [a, pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (site + 2)) := by
    change a.pc + 4#64 = _
    rw [apc, show 4 * (site + 2) = 4 * (site + 1) + 4 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by omega) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, a, idx] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by omega) wb apc (show (program base target).CodeLoaded a.mem from loaded)
      (show a.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, a, b, count, Reg.x13, Reg.x24] using step
  have idxNat : idx.toNat = index.toNat := by
    have small : index.toNat < 18446744073709551616 := by have := index.isLt; omega
    simp [idx, Nat.mod_eq_of_lt small]
  have cc : b.pstate.c = decide (count.toNat ≤ index.toNat) := by
    rw [← idxNat]
    exact Crypto.ARM64.Imported.carry64_sub_ge idx count
  have st : Step (program base target) b t := by
    have step := stepLoaded extent wt bpc (show (program base target).CodeLoaded b.mem from loaded)
      (show b.status = .Running from live)
    by_cases missing : count.toNat ≤ index.toNat
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, bpc, t,
        missing, BitVec.add_assoc, landing] using step
    · have next : b.pc + 4#64 = base + BitVec.ofNat 64 (4 * (site + 3)) := by
        rw [bpc, show 4 * (site + 3) = 4 * (site + 2) + 4 by omega,
          BitVec.ofNat_add, BitVec.add_assoc]
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, t,
        missing, State.advancePC, next] using step
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change a.readReg64 .x0 = s.readReg64 .x0
    simp (config := {decide := true}) [a, Reg.x0, Reg.x13]
  · change a.readReg64 .x13 = _
    simp [a, Reg.x13]; rfl
  · change a.readReg64 .x21 = s.readReg64 .x21
    simp (config := {decide := true}) [a, Reg.x13, Reg.x21]
  · change a.readReg64 .x22 = s.readReg64 .x22
    simp (config := {decide := true}) [a, Reg.x13, Reg.x22]
  · change a.readReg64 .x23 = s.readReg64 .x23
    simp (config := {decide := true}) [a, Reg.x13, Reg.x23]
  · change a.readReg64 .x24 = s.readReg64 .x24
    simp (config := {decide := true}) [a, Reg.x13, Reg.x24]
  · intro r lower _
    have n13 : r ≠ 13#5 := fun h => (by decide : ¬ 19 ≤ (13#5).toNat) (h ▸ lower)
    change (s.regs.write 13#5 idx).read r = s.regs.read r
    simp (config := {decide := true}) [RegFile.read, RegFile.write, n13]

/-- Record index one can be inspected only if the parser published it. -/
theorem signaturePresentGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xa0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x13 = 1 ∧
      t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
      t.pc = base + (if (s.readReg64 .x24).toNat ≤ 1 then 0x494 else 0xac) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  have wa : instruction base target 40 = some (.moveWide .W64 .MOVZ .x13 1 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 41 = some (.addSubShift .W64 .SUBS .xzr .x13 .x24 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 42 = some (.bCond .CS 0x3ec) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  obtain ⟨t, steps, mem, stack, run, x0, x13, _, _, x23, x24, branch, kept⟩ :=
    tableIndexGate (site := 40) (index := 1) (jump := 0x3ec)
      (by decide) wa wb wt (by decide) pc live loaded
  exact ⟨t, steps, mem, stack, run, x0, x13, x23, x24, branch, kept⟩

theorem subZero (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((AddWithCarry64 x (~~~y) true).1 == 0) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have eq := congrArg (fun a : BitVec 64 => a + y) h
    change x - y + y = 0#64 + y at eq
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at eq
  · intro eq
    rw [eq, BitVec.sub_self]
    rfl

set_option maxHeartbeats 1400000 in
/-- The signature row must be a 64-byte string. Otherwise the native guard
branches to the invalid-record epilogue before saving the signature slot. -/
theorem signatureFieldsGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xac) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (index : s.readReg64 .x13 = 1)
    (kindRead : s.mem.canRead (s.readReg64 .x23 + 32) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x23 + 32 + 16) 8 = true) :
    let row := s.readReg64 .x23 + 32
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x12 = row ∧
      t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
      t.pc = base + (if s.mem.read64 row = 1 ∧ s.mem.read64 (row + 16) = 64 then 0xc8 else 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  let row := s.readReg64 .x23 + 32#64
  let kind := s.mem.read64 row
  let length := s.mem.read64 (row + 16#64)
  let a := (s.writeReg64 .x12 row).advancePC
  let b := (a.writeReg64 .x9 kind).advancePC
  let c := (b.setPState (AddWithCarry64 kind (~~~1#64) true).2).advancePC
  let d := c.advancePC
  let e := (d.writeReg64 .x9 length).advancePC
  let f := (e.setPState (AddWithCarry64 length (~~~64#64) true).2).advancePC
  have wa : instruction base target 43 = some (.addSubShift .W64 .ADD .x12 .x23 .x13 .LSL 5) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 44 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 45 = some (.addSubImm .W64 .SUBS .xzr .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 46 = some (.bCond .NE 0x3dc) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 47 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 48 = some (.addSubImm .W64 .SUBS .xzr .x9 64 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 49 = some (.bCond .NE 0x3d0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0xb0 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0xb4 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0xb8 := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have dpc : d.pc = base + 0xbc := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0xc0 := by simp [e, dpc, BitVec.add_assoc]
  have fpc : f.pc = base + 0xc4 := by simp [f, epc, State.setPState, BitVec.add_assoc]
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
  have cflag : c.pstate.z = (kind == 1#64) := subZero kind 1#64
  have skip := stepLoaded (by decide) wd cpc
    (show (program base target).CodeLoaded c.mem from loaded) (show c.status = .Running from live)
  by_cases validKind : kind = 1#64
  · have sd : Step (program base target) c d := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cflag, validKind, d] using skip
    have se : Step (program base target) d e := by
      have step := stepLoaded (by decide) we dpc loaded live
      have read : d.mem.canRead (row + 16#64) 8 = true := lengthRead
      have readLength : d.mem.read64 (row + 16#64) = length := rfl
      have addr : d.readReg64 .x12 = row := by
        change b.readReg64 .x12 = row
        simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12]
      simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, e,
        addr, Reg.x9, Reg.x12, read, readLength] using step
    have sf : Step (program base target) e f := by
      have step := stepLoaded (by decide) wf epc loaded live
      simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
        State.writeReg, e, f, Reg.x9] using step
    let t := f.setPC (base + (if length = 64#64 then 0xc8 else 0x494))
    have fflag : f.pstate.z = (length == 64#64) := subZero length 64#64
    have st : Step (program base target) f t := by
      have step := stepLoaded (by decide) wt fpc
        (show (program base target).CodeLoaded f.mem from loaded) (show f.status = .Running from live)
      by_cases width : length = 64#64 <;>
        simpa [Program.evalInst, execInstWithSvc, ConditionHolds, fflag, fpc, t,
          width, State.advancePC, BitVec.add_assoc] using step
    refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step se (.step sf (.step st (.refl t))))))),
      rfl, rfl, live, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (d.writeReg64 .x9 length).readReg64 .x0 = _
      change (b.writeReg64 .x9 length).readReg64 .x0 = _
      simp (config := {decide := true}) [b, a, Reg.x0, Reg.x9, Reg.x12]
    · change (b.writeReg64 .x9 length).readReg64 .x12 = row
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12]
    · change (b.writeReg64 .x9 length).readReg64 .x23 = _
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12, Reg.x23]
    · change (b.writeReg64 .x9 length).readReg64 .x24 = _
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12, Reg.x24]
    · change base + (if length = 64#64 then 0xc8 else 0x494) =
        base + (if kind = 1#64 ∧ length = 64#64 then 0xc8 else 0x494)
      simp [validKind]
    · intro r lower _
      have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
      have n12 : r ≠ 12#5 := fun h => (by decide : ¬ 19 ≤ (12#5).toNat) (h ▸ lower)
      change (((s.regs.write 12#5 row).write 9#5 kind).write 9#5 length).read r = s.regs.read r
      simp (config := {decide := true}) [RegFile.read, RegFile.write, n9, n12]
  · let t := c.setPC (base + 0x494)
    have st : Step (program base target) c t := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cflag, cpc, t,
        validKind, BitVec.add_assoc] using skip
    refine ⟨t, .step sa (.step sb (.step sc (.step st (.refl t)))), rfl, rfl, live, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change b.readReg64 .x0 = _
      simp (config := {decide := true}) [b, a, Reg.x0, Reg.x9, Reg.x12]
    · change b.readReg64 .x12 = row
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12]
    · change b.readReg64 .x23 = _
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12, Reg.x23]
    · change b.readReg64 .x24 = _
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12, Reg.x24]
    · change base + 0x494 = base + (if kind = 1#64 ∧ length = 64#64 then 0xc8 else 0x494)
      simp [validKind]
    · intro r lower _
      have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
      have n12 : r ≠ 12#5 := fun h => (by decide : ¬ 19 ≤ (12#5).toNat) (h ▸ lower)
      change ((s.regs.write 12#5 row).write 9#5 kind).read r = s.regs.read r
      simp (config := {decide := true}) [RegFile.read, RegFile.write, n9, n12]

/-- Save the checked signature row in the second local stack slot. -/
theorem saveSignature {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0xc8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 104) 8 = true) :
    ∃ t, Step (program base target) s t ∧ t.pc = base + 0xcc ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.regs = s.regs ∧
      t.mem = s.mem.write64 (s.sp + 104) (s.readReg64 .x12) := by
  let t := (s.setMem (s.mem.write64 (s.sp + 104#64) (s.readReg64 .x12))).advancePC
  have instr : instruction base target 50 = some (.str .X64 .x12 (.Offset .sp 104)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have step := stepLoaded (by decide) instr pc loaded live
  have grant : s.mem.canWrite (s.sp + 104#64) 8 = true := write
  have result : Step (program base target) s t := by
    simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, t, aligned, grant] using step
  exact ⟨t, result, by simp [t, pc, State.setMem, BitVec.add_assoc], live, rfl, rfl, rfl⟩

end Discv5.ENRDecode.ARM64
