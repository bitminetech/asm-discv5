import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.ARM64.ImportedArithmetic

namespace Discv5.ENRDecode.ARM64

open Arm64
open Image

set_option maxRecDepth 8192

/-- The capacity test executes five instructions after the caller has saved
its incoming argument registers. It performs only the capacity-word load. -/
theorem scratchGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x28) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x20) 8 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧ t.readReg64 .x0 = 1 ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.pc = base + (if (s.mem.read64 (s.readReg64 .x20)).toNat < 10240 then 0x494 else 0x3c) := by
  let a := (s.writeReg64 .x0 1).advancePC
  let b := (a.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x20))).advancePC
  let c := (b.writeReg64 .x10 10240).advancePC
  let d := (c.setPState (AddWithCarry64 (s.mem.read64 (s.readReg64 .x20)) (~~~10240#64) true).2).advancePC
  let t := d.setPC (base + (if (s.mem.read64 (s.readReg64 .x20)).toNat < 10240 then 0x494 else 0x3c))
  have aPC : a.pc = base + 0x2c := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x30 := by simp [b, aPC, BitVec.add_assoc]
  have cPC : c.pc = base + 0x34 := by simp [c, bPC, BitVec.add_assoc]
  have dPC : d.pc = base + 0x38 := by simp [d, cPC, State.setPState, BitVec.add_assoc]
  have wa : instruction base target 10 = some (.moveWide .W64 .MOVZ .x0 1 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 11 = some (.ldr .W64 .X64 false .x9 (.Offset .x20 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 12 = some (.moveWide .W64 .MOVZ .x10 0x2800 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 13 = some (.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 14 = some (.bCond .CC 0x45c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have sa : Step (program base target) s a :=
    stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb aPC (show (program base target).CodeLoaded a.mem from loaded)
      (show a.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, MemWidth.bytes,
      Memory.readSized, State.writeReg, Reg.x20, Reg.x0, a, b, read] using step
  have sc : Step (program base target) b c :=
    stepLoaded (by decide) wc bPC loaded live
  have sd : Step (program base target) c d := by
    have step := stepLoaded (by decide) wd cPC (show (program base target).CodeLoaded c.mem from loaded)
      (show c.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal,
      State.readReg, State.writeReg, Reg.x9, Reg.x10, c, b, d] using step
  have st : Step (program base target) d t := by
    have step := stepLoaded (by decide) wt dPC (show (program base target).CodeLoaded d.mem from loaded)
      (show d.status = .Running from live)
    have carry : d.pstate.c = decide (10240 ≤ (s.mem.read64 (s.readReg64 .x20)).toNat) :=
      Crypto.ARM64.Imported.carry64_sub_ge _ 10240#64
    by_cases enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x20)).toNat
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, carry, enough, t, dPC,
        Nat.not_lt.mpr enough, State.advancePC, BitVec.add_assoc] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, carry, enough, t, dPC,
        Nat.lt_of_not_ge enough, BitVec.add_assoc] using step
  refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))), rfl, rfl,
    live, ?_, ?_, ?_, ?_, rfl⟩
  · change c.readReg64 .x0 = 1
    simp (config := {decide := true}) [c, b, a, Reg.x0, Reg.x9, Reg.x10]
  · change c.readReg64 .x19 = s.readReg64 .x19
    simp (config := {decide := true}) [c, b, a, Reg.x0, Reg.x9, Reg.x10, Reg.x19]
  · change c.readReg64 .x20 = s.readReg64 .x20
    simp (config := {decide := true}) [c, b, a, Reg.x0, Reg.x9, Reg.x10, Reg.x20]
  · change c.readReg64 .x21 = s.readReg64 .x21
    simp (config := {decide := true}) [c, b, a, Reg.x0, Reg.x9, Reg.x10, Reg.x21]

private def mov (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

private theorem exec_mov (base : BitVec 64) (target : Callee → BitVec 64)
    (dst src : Reg) (s : State) :
    (program base target).evalInst (mov dst src) s = (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, mov, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg]

/-- The entry copies the arguments to the saved register bank before
using x0 as a status register and x1 as a callee argument register. -/
theorem saveArguments {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧ t.pc = base + 0x28 ∧
      t.readReg64 .x19 = s.readReg64 .x0 ∧ t.readReg64 .x20 = s.readReg64 .x1 ∧
      t.readReg64 .x21 = s.readReg64 .x2 := by
  let a := (s.writeReg64 .x19 (s.readReg64 .x0)).advancePC
  let b := (a.writeReg64 .x20 (a.readReg64 .x1)).advancePC
  let t := (b.writeReg64 .x21 (b.readReg64 .x2)).advancePC
  have wa : instruction base target 7 = some (mov .x19 .x0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 8 = some (mov .x20 .x1) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 9 = some (mov .x21 .x2) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have sa : Step (program base target) s a := by
    simpa only [exec_mov] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    simpa only [exec_mov] using stepLoaded (by decide) wb (by simp [a, pc, BitVec.add_assoc])
      (show (program base target).CodeLoaded a.mem from loaded) (show a.status = .Running from live)
  have st : Step (program base target) b t := by
    simpa only [exec_mov] using stepLoaded (by decide) wt (by simp [a, b, pc, BitVec.add_assoc])
      (show (program base target).CodeLoaded b.mem from loaded) (show b.status = .Running from live)
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, ?_, ?_, ?_, ?_⟩
  · simp [t, b, a, pc, BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [t, b, a, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.x21]

/-- The success branch calls the linked zero helper for the complete output object. -/
theorem enterZero {base : BitVec 64} {target : Callee → BitVec 64} {s : State} {imm : BitVec 26}
    (pc : s.pc = base + 0x3c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .zero - (base + 0x44) = imm.signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.pc = target .zero ∧ t.readReg64 .lr = base + 0x48 ∧
      t.readReg64 .x0 = s.readReg64 .x21 ∧ t.readReg64 .x1 = 3208 ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x21 = s.readReg64 .x21 := by
  let a := (s.writeReg64 .x0 (s.readReg64 .x21)).advancePC
  let b := (a.writeReg64 .x1 3208).advancePC
  let t := (b.writeReg64 .lr (b.pc + 4)).setPC (target .zero)
  have wa : instruction base target 15 = some (mov .x0 .x21) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 16 = some (.moveWide .W64 .MOVZ .x1 0xc88 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have aPC : a.pc = base + 0x40 := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x44 := by simp [b, aPC, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa only [exec_mov] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := stepLoaded (by decide) wb aPC loaded live
  have st : Step (program base target) b t :=
    stepLinked (i := 17) (by decide) (by decide) (by decide) disp bPC loaded live
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, bPC, BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [t, b, a, Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x21, Reg.lr]

/-- From the saved-stack entry, the initial branch consults the scratch
capacity. A short buffer reaches the epilogue with status one. A sufficient
buffer reaches the exact linked output-clear helper with all 3208 bytes. -/
theorem firstDispatch {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {imm : BitVec 26}
    (pc : s.pc = base + 0x1c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (disp : target .zero - (base + 0x44) = imm.signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      if (s.mem.read64 (s.readReg64 .x1)).toNat < 10240 then
        t.pc = base + 0x494 ∧ t.readReg64 .x0 = 1
      else
        t.pc = target .zero ∧ t.readReg64 .lr = base + 0x48 ∧
          t.readReg64 .x0 = s.readReg64 .x2 ∧ t.readReg64 .x1 = 3208 := by
  obtain ⟨a, sa, amem, asp, alive, apc, _, scratch, output⟩ := saveArguments pc live loaded
  obtain ⟨b, sb, bmem, bsp, blive, returnCode, _, _, keepOutput, bpc⟩ :=
    scratchGate apc alive (amem.symm ▸ loaded) (by rwa [amem, scratch])
  rw [amem, scratch] at bpc
  by_cases tooSmall : (s.mem.read64 (s.readReg64 .x1)).toNat < 10240
  · exact ⟨b, appendSteps sa sb, bmem.trans amem, bsp.trans asp, blive,
      by simpa [tooSmall] using And.intro bpc returnCode⟩
  · obtain ⟨t, st, tmem, tsp, tlive, tpc, link, out, extent, _, _, _⟩ :=
      enterZero (by simpa [tooSmall] using bpc) blive ((bmem.trans amem).symm ▸ loaded) disp
    exact ⟨t, appendSteps (appendSteps sa sb) st, tmem.trans (bmem.trans amem),
      tsp.trans (bsp.trans asp), tlive,
      by simpa [tooSmall] using And.intro tpc ⟨link, out.trans (keepOutput.trans output), extent⟩⟩

/-- After clearing the output, the entry admits exactly 1 through 300 bytes
to RLP setup. Empty and oversized records reach the same invalid-record exit. -/
theorem recordLengthGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x48) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true) :
    let count := (s.mem.read64 (s.readReg64 .x19 + 16)).toNat
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 4 ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.pc = base + (if count = 0 ∨ 300 < count then 0x494 else 0x5c) := by
  let value := s.mem.read64 (s.readReg64 .x19 + 16)
  let a := (s.writeReg64 .x0 4).advancePC
  let b := (a.writeReg64 .x9 value).advancePC
  let c := b.advancePC
  let flags := (AddWithCarry64 value (~~~300#64) true).2
  let d := (c.setPState flags).advancePC
  have wa : instruction base target 18 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 19 = some (.ldr .W64 .X64 false .x9 (.Offset .x19 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 20 = some (.cbz .W64 false .x9 0x444) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 21 = some (.addSubImm .W64 .SUBS .xzr .x9 300 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 22 = some (.bCond .HI 0x43c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have aPC : a.pc = base + 0x4c := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x50 := by simp [b, aPC, BitVec.add_assoc]
  have cPC : c.pc = base + 0x54 := by simp [c, bPC, BitVec.add_assoc]
  have dPC : d.pc = base + 0x58 := by simp [d, cPC, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb aPC (show (program base target).CodeLoaded a.mem from loaded)
      (show a.status = .Running from live)
    simp [Reg.x19] at read
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, value, Reg.x19, Reg.x0, a, b, read] using step
  have sz : ∀ t : State, t = b.setPC t.pc ∨ t = d.setPC t.pc → t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧ t.readReg64 .x0 = 4 ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 := by
    intro t shape
    rcases shape with h | h
    · rw [h]
      change s.mem = s.mem ∧ s.sp = s.sp ∧ s.status = .Running ∧ b.readReg64 .x0 = 4 ∧
        b.readReg64 .x19 = _ ∧ b.readReg64 .x20 = _ ∧ b.readReg64 .x21 = _
      simp (config := {decide := true}) [b, a, live, Reg.x0, Reg.x9, Reg.x19, Reg.x20, Reg.x21]
    · rw [h]
      change s.mem = s.mem ∧ s.sp = s.sp ∧ s.status = .Running ∧ b.readReg64 .x0 = 4 ∧
        b.readReg64 .x19 = _ ∧ b.readReg64 .x20 = _ ∧ b.readReg64 .x21 = _
      simp (config := {decide := true}) [b, a, live, Reg.x0, Reg.x9, Reg.x19, Reg.x20, Reg.x21]
  have vreg : b.readReg64 .x9 = value := by simp [b, Reg.x9]
  by_cases empty : value.toNat = 0
  · let t := b.setPC (base + 0x494)
    have step := stepLoaded (by decide) wc bPC (show (program base target).CodeLoaded b.mem from loaded)
      (show b.status = .Running from live)
    have val : value = 0 := BitVec.eq_of_toNat_eq empty
    have st : Step (program base target) b t := by
      simpa [Program.evalInst, execInstWithSvc, State.readReg, t, bPC, vreg, val, BitVec.add_assoc] using step
    obtain ⟨tm, ts, tl, tx, te, tc, tout⟩ := sz t (.inl rfl)
    refine ⟨t, .step sa (.step sb (.step st (.refl t))), tm, ts, tl, tx, te, tc, tout, ?_⟩
    change base + 0x494 = base + (if value.toNat = 0 ∨ 300 < value.toNat then 0x494 else 0x5c)
    simp [empty]
  · have val : value ≠ 0#64 := fun equal => empty (congrArg BitVec.toNat equal)
    have sc : Step (program base target) b c := by
      have step := stepLoaded (by decide) wc bPC (show (program base target).CodeLoaded b.mem from loaded)
        (show b.status = .Running from live)
      simpa [Program.evalInst, execInstWithSvc, State.readReg, vreg, val, c] using step
    have sd : Step (program base target) c d := by
      have step := stepLoaded (by decide) wd cPC (show (program base target).CodeLoaded c.mem from loaded)
        (show c.status = .Running from live)
      simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
        c, d, flags, vreg] using step
    let t := d.setPC (base + (if 300 < value.toNat then 0x494 else 0x5c))
    have carry : d.pstate.c = decide (300 ≤ value.toNat) :=
      Crypto.ARM64.Imported.carry64_sub_ge value 300#64
    have zero : d.pstate.z = decide (value.toNat = 300) := by
      change ((AddWithCarry64 value (~~~300#64) true).1 == 0) = _
      rw [Crypto.ARM64.Imported.addWithCarry64_sub]
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have equal := congrArg (fun x : BitVec 64 => x + 300#64) h
        change value - 300#64 + 300#64 = 0#64 + 300#64 at equal
        rw [BitVec.sub_add_cancel, BitVec.zero_add] at equal
        exact congrArg BitVec.toNat equal
      · intro h
        have equal : value = 300#64 := BitVec.eq_of_toNat_eq h
        rw [equal, BitVec.sub_self]
        rfl
    have cc : ConditionHolds .HI d.pstate = decide (300 < value.toNat) := by
      simp only [ConditionHolds, carry, zero]
      by_cases ge : 300 ≤ value.toNat <;> by_cases eq : value.toNat = 300 <;>
        simp [ge, eq, show (300 < value.toNat) ↔ 300 ≤ value.toNat ∧ value.toNat ≠ 300 by omega]
    have st : Step (program base target) d t := by
      have step := stepLoaded (by decide) wt dPC (show (program base target).CodeLoaded d.mem from loaded)
        (show d.status = .Running from live)
      by_cases large : 300 < value.toNat <;>
        simpa [Program.evalInst, execInstWithSvc, cc, large, t, dPC, State.advancePC, BitVec.add_assoc] using step
    obtain ⟨tm, ts, tl, tx, te, tc, tout⟩ := sz t (.inr rfl)
    refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))), tm, ts, tl, tx, te, tc, tout, ?_⟩
    change base + (if 300 < value.toNat then 0x494 else 0x5c) =
      base + (if value.toNat = 0 ∨ 300 < value.toNat then 0x494 else 0x5c)
    simp [empty]

end Discv5.ENRDecode.ARM64
