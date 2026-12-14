import ImportedProofs.Discv5ENRDecode.ARM64Gate

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192

/-- The first instructions after a successful parser call load the published
table offset and count, then reject a root whose kind is other than list. -/
theorem checkRLPRoot {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x84) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (offsetRead : s.mem.canRead (s.readReg64 .x20 + 480 + 8) 8 = true)
    (countRead : s.mem.canRead (s.readReg64 .x20 + 480 + 16) 8 = true)
    (rootRead : s.mem.canRead (s.readReg64 .x20 + 480 +
      s.mem.read64 (s.readReg64 .x20 + 480 + 8)) 8 = true) :
    let table := s.readReg64 .x20 + 480
    let rows := table + s.mem.read64 (table + 8)
    ∃ out, Steps (program base target) s out ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x23 = rows ∧
      out.readReg64 .x24 = s.mem.read64 (table + 16) ∧
      out.pc = base + (if s.mem.read64 rows = 2 then 0xa0 else 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 22 → out.regs.read r = s.regs.read r) := by
  change s.mem.canRead (s.readReg64 .x20 + 480#64 + 8#64) 8 = true at offsetRead
  change s.mem.canRead (s.readReg64 .x20 + 480#64 + 16#64) 8 = true at countRead
  change s.mem.canRead (s.readReg64 .x20 + 480#64 +
    s.mem.read64 (s.readReg64 .x20 + 480#64 + 8#64)) 8 = true at rootRead
  let table := s.readReg64 .x20 + 480
  let offset := s.mem.read64 (table + 8)
  let count := s.mem.read64 (table + 16)
  let rows := table + offset
  let kind := s.mem.read64 rows
  let a := (s.writeReg64 .x10 table).advancePC
  let b := (a.writeReg64 .x11 offset).advancePC
  let c := (b.writeReg64 .x23 rows).advancePC
  let d := (c.writeReg64 .x24 count).advancePC
  let e := (d.writeReg64 .x9 kind).advancePC
  let f := (e.setPState (AddWithCarry64 kind (~~~2#64) true).2).advancePC
  let out := f.setPC (base + (if kind = 2#64 then 0xa0 else 0x494))
  have wa : instruction base target 33 = some (.addSubImm .W64 .ADD .x10 .x20 480 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 34 = some (.ldr .W64 .X64 false .x11 (.Offset .x10 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 35 = some (.addSubShift .W64 .ADD .x23 .x10 .x11 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 36 = some (.ldr .W64 .X64 false .x24 (.Offset .x10 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 37 = some (.ldr .W64 .X64 false .x9 (.Offset .x23 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 38 = some (.addSubImm .W64 .SUBS .xzr .x9 2 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wo : instruction base target 39 = some (.bCond .NE 0x3f8) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x88 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x8c := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x90 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x94 := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x98 := by simp [e, dpc, BitVec.add_assoc]
  have fpc : f.pc = base + 0x9c := by simp [f, epc, State.setPState, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, add, a, table, Reg.x10, Reg.x20] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, offset, table,
      a, b, Reg.x10, Reg.x11, offsetRead] using step
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, add, a, b, c, rows, Reg.x10, Reg.x11, Reg.x23] using step
  have sd : Step (program base target) c d := by
    have step := stepLoaded (by decide) wd cpc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, count, table,
      a, b, c, d, Reg.x10, Reg.x11, Reg.x23, Reg.x24, countRead] using step
  have se : Step (program base target) d e := by
    have step := stepLoaded (by decide) we dpc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, kind, rows, offset, table,
      a, b, c, d, e, Reg.x9, Reg.x23, Reg.x24, rootRead] using step
  have sf : Step (program base target) e f := by
    have step := stepLoaded (by decide) wf epc loaded live
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, e, f, Reg.x9] using step
  have flag : f.pstate.z = (kind == 2#64) := by
    change ((AddWithCarry64 kind (~~~2#64) true).1 == 0) = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have eq := congrArg (fun x : BitVec 64 => x + 2#64) h
      change kind - 2#64 + 2#64 = 0#64 + 2#64 at eq
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at eq
    · intro eq
      rw [eq, BitVec.sub_self]; rfl
  have so : Step (program base target) f out := by
    have step := stepLoaded (by decide) wo fpc
      (show (program base target).CodeLoaded f.mem from loaded) (show f.status = .Running from live)
    by_cases list : kind = 2#64
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, out, fpc,
        list, State.advancePC, BitVec.add_assoc] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, flag, out, fpc,
        list, State.advancePC, BitVec.add_assoc] using step
  refine ⟨out, .step sa (.step sb (.step sc (.step sd (.step se (.step sf (.step so (.refl out))))))),
    rfl, rfl, live, ?_, ?_, ?_, rfl, ?_⟩
  · change e.readReg64 .x0 = s.readReg64 .x0
    simp (config := {decide := true}) [e, d, c, b, a, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x23, Reg.x24]
  · change e.readReg64 .x23 = rows
    simp (config := {decide := true}) [e, d, c, Reg.x9, Reg.x23, Reg.x24]
  · change e.readReg64 .x24 = count
    simp (config := {decide := true}) [e, d, Reg.x9, Reg.x24]

  · intro r lower upper
    have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
    have n10 : r ≠ 10#5 := fun h => (by decide : ¬ 19 ≤ (10#5).toNat) (h ▸ lower)
    have n11 : r ≠ 11#5 := fun h => (by decide : ¬ 19 ≤ (11#5).toNat) (h ▸ lower)
    have n23 : r ≠ 23#5 := fun h => (by decide : ¬ (23#5).toNat ≤ 22) (h ▸ upper)
    have n24 : r ≠ 24#5 := fun h => (by decide : ¬ (24#5).toNat ≤ 22) (h ▸ upper)
    change (((((s.regs.write 10#5 table).write 11#5 offset).write 23#5 rows).write 24#5 count).write 9#5 kind).read r =
      s.regs.read r
    simp (config := {decide := true}) [RegFile.read, RegFile.write, n9, n10, n11, n23, n24]

end Discv5.ENRDecode.ARM64
