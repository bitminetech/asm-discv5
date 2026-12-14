import ImportedProofs.Discv5ENRDecode.ARM64DispatchShort
import ImportedProofs.Discv5ENRDecode.ARM64LoadBECall
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

abbrev portValueValid (s : State) : Prop :=
  (s.readReg64 .x11).toNat ≤ 2 ∧
    ((s.readReg64 .x11).toNat = 0 ∨ s.mem.read8 (s.readReg64 .x10) ≠ 0#8)

private theorem portUintGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {tooLong leadingZero : BitVec 64}
    (extent : 4 * (site + 5) < 2 ^ 64)
    (wa : instruction base target site = some (.addSubImm .W64 .SUBS .xzr .x11 2 false))
    (wb : instruction base target (site + 1) = some (.bCond .HI tooLong))
    (wc : instruction base target (site + 2) = some (.cbz .W64 false .x11 12))
    (wd : instruction base target (site + 3) = some (.ldr .W32 .B8 false .x9 (.Offset .x10 0)))
    (we : instruction base target (site + 4) = some (.cbz .W32 false .x9 leadingZero))
    (longTarget : BitVec.ofNat 64 (4 * (site + 1)) + tooLong = 0x3b0)
    (zeroTarget : BitVec.ofNat 64 (4 * (site + 4)) + leadingZero = 0x3b0)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : 0 < (s.readReg64 .x11).toNat → (s.readReg64 .x11).toNat ≤ 2 →
      s.mem.canRead (s.readReg64 .x10) 1 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if portValueValid s then BitVec.ofNat 64 (4 * (site + 5)) else 0x3b0) := by
  let width := s.readReg64 .x11
  let data := s.readReg64 .x10
  let byte := s.mem.read8 data
  let a := (s.setPState (AddWithCarry64 width (~~~2#64) true).2).advancePC
  let b := a.advancePC
  let c := b.advancePC
  let d := (c.writeReg64 .x9 (byte.zeroExtend 64)).advancePC
  have pcAdd (j k : Nat) : base + BitVec.ofNat 64 (4 * (site + j)) + BitVec.ofNat 64 (4 * k) =
      base + BitVec.ofNat 64 (4 * (site + (j + k))) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show 4 * (site + j) + 4 * k = 4 * (site + (j + k)) by omega]
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pcAdd 0 1
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (site + 2)) := by
    change a.pc + 4#64 = _
    rw [apc]
    exact pcAdd 1 1
  have cpc : c.pc = base + BitVec.ofNat 64 (4 * (site + 3)) := by
    change b.pc + 4#64 = _
    rw [bpc]
    exact pcAdd 2 1
  have dpc : d.pc = base + BitVec.ofNat 64 (4 * (site + 4)) := by
    change c.pc + 4#64 = _
    rw [cpc]
    exact pcAdd 3 1
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, width] using stepLoaded (by omega) wa pc loaded live
  have carry : a.pstate.c = decide (2 ≤ width.toNat) :=
    Crypto.ARM64.Imported.carry64_sub_ge width 2#64
  have zero : a.pstate.z = (width == 2#64) := subZero width 2#64
  have hi : ConditionHolds .HI a.pstate = decide (2 < width.toNat) := by
    simp only [ConditionHolds, carry, zero]
    by_cases eq : width = 2#64
    · simp [eq]
    · have ne : width.toNat ≠ 2 := fun h => eq (BitVec.eq_of_toNat_eq h)
      have le : 2 ≤ width.toNat ↔ 2 < width.toNat := by omega
      simp [eq, le]
  have gate := stepLoaded (by omega) wb apc
    (show (program base target).CodeLoaded a.mem from loaded) (show a.status = .Running from live)
  change ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    t.pc = base + (if width.toNat ≤ 2 ∧ (width.toNat = 0 ∨ byte ≠ 0#8) then
      BitVec.ofNat 64 (4 * (site + 5)) else 0x3b0)
  by_cases oversized : 2 < width.toNat
  · let t := a.setPC (base + 0x3b0)
    have st : Step (program base target) a t := by
      simpa [Program.evalInst, execInstWithSvc, hi, oversized, apc, t, BitVec.add_assoc, longTarget] using gate
    have invalid : ¬(width.toNat ≤ 2 ∧ (width.toNat = 0 ∨ byte ≠ 0#8)) :=
      fun v => Nat.not_le_of_gt oversized v.1
    refine ⟨t, .step sa (.step st (.refl t)), rfl, rfl, live, (fun _ _ => rfl), ?_⟩
    change base + 0x3b0 = _
    rw [if_neg invalid]
  · have sb : Step (program base target) a b := by
      simpa [Program.evalInst, execInstWithSvc, hi, oversized, b] using gate
    have emptyGate := stepLoaded (by omega) wc bpc
      (show (program base target).CodeLoaded b.mem from loaded) (show b.status = .Running from live)
    have b11 : b.readReg64 .x11 = width := rfl
    by_cases empty : width = 0#64
    · let t := b.setPC (base + BitVec.ofNat 64 (4 * (site + 5)))
      have next : b.pc + 12#64 = base + BitVec.ofNat 64 (4 * (site + 5)) := by
        rw [bpc]
        exact pcAdd 2 3
      have st : Step (program base target) b t := by
        simpa [Program.evalInst, execInstWithSvc, State.readReg, b11, empty, next, t] using emptyGate
      refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, (fun _ _ => rfl), ?_⟩
      change base + BitVec.ofNat 64 (4 * (site + 5)) = _
      simp [empty]
    · have sc : Step (program base target) b c := by
        simpa [Program.evalInst, execInstWithSvc, State.readReg, b11, empty, c] using emptyGate
      have nonzero : width.toNat ≠ 0 := fun h => empty (BitVec.eq_of_toNat_eq h)
      have grant : c.mem.canRead (c.readReg64 .x10) 1 = true :=
        read (Nat.pos_of_ne_zero nonzero) (Nat.le_of_not_gt oversized)
      have sd : Step (program base target) c d := by
        have step := stepLoaded (by omega) wd cpc
          (show (program base target).CodeLoaded c.mem from loaded) (show c.status = .Running from live)
        change c.mem.canRead (c.readReg64 (.gpr 10#5)) 1 = true at grant
        simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
          Reg.x9, Reg.x10, grant, d, byte, data, BitVec.truncate_eq_setWidth] using step
      have val : d.readReg .W32 .x9 = byte.zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        simp [d, State.readReg, State.readReg32, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
      let t := d.setPC (base + if byte = 0#8 then 0x3b0 else BitVec.ofNat 64 (4 * (site + 5)))
      have st : Step (program base target) d t := by
        have step := stepLoaded (by omega) we dpc
          (show (program base target).CodeLoaded d.mem from loaded) (show d.status = .Running from live)
        by_cases firstZero : byte = 0#8
        · simpa [Program.evalInst, execInstWithSvc, val, firstZero, dpc, t, BitVec.add_assoc,
            zeroTarget] using step
        · have notZero : byte.zeroExtend 64 ≠ 0#64 := by
            intro h
            apply firstZero
            have small : byte.toNat < 18446744073709551616 := by have := byte.isLt; omega
            exact BitVec.eq_of_toNat_eq (by
              simpa [BitVec.zeroExtend, Nat.mod_eq_of_lt small] using congrArg BitVec.toNat h)
          have next : d.pc + 4#64 = base + BitVec.ofNat 64 (4 * (site + 5)) := by
            rw [dpc]
            exact pcAdd 4 1
          simpa [Program.evalInst, execInstWithSvc, val, notZero, firstZero, t,
            State.advancePC, next] using step
      refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))), rfl, rfl, live, ?_, ?_⟩
      · intro r n9
        change (c.writeReg64 .x9 (byte.zeroExtend 64)).readReg64 (.gpr r) = _
        simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n9]
        rfl
      · change base + (if byte = 0#8 then 0x3b0 else BitVec.ofNat 64 (4 * (site + 5))) =
          base + (if width.toNat ≤ 2 ∧ (width.toNat = 0 ∨ byte ≠ 0#8) then BitVec.ofNat 64
            (4 * (site + 5)) else 0x3b0)
        by_cases firstZero : byte = 0#8 <;> simp [firstZero, nonzero, Nat.le_of_not_gt oversized]

/-- Replay the canonical uint16 guard before the native UDP/IPv4 call. -/
theorem udp4UintGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x2b4) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : 0 < (s.readReg64 .x11).toNat → (s.readReg64 .x11).toNat ≤ 2 →
      s.mem.canRead (s.readReg64 .x10) 1 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if portValueValid s then 0x2c8 else 0x3b0) := by
  apply portUintGate (site := 173) (tooLong := 0xf8) (leadingZero := 0xec)
    (by decide) ?_ ?_ ?_ ?_ ?_ (by decide) (by decide) pc live loaded read <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

/-- Replay the canonical uint16 guard before the native UDP/IPv6 call. -/
theorem udp6UintGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x330) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : 0 < (s.readReg64 .x11).toNat → (s.readReg64 .x11).toNat ≤ 2 →
      s.mem.canRead (s.readReg64 .x10) 1 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if portValueValid s then 0x344 else 0x3b0) := by
  apply portUintGate (site := 204) (tooLong := 0x7c) (leadingZero := 0x70)
    (by decide) ?_ ?_ ?_ ?_ ?_ (by decide) (by decide) pc live loaded read <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

inductive PortSlot where
  | udp4 | udp6

def PortSlot.callSite : PortSlot → Nat
  | .udp4 => 180
  | .udp6 => 211

def portLoadEntry (base : BitVec 64) (target : Callee → BitVec 64) (slot : PortSlot) (s : State) : State :=
  let a := (s.writeReg64 .x0 (s.readReg64 .x10)).writeReg64 .x1 (s.readReg64 .x11)
  (a.writeReg64 .lr (base + BitVec.ofNat 64 (4 * (slot.callSite + 1)))).setPC (target .loadBE)

/-- Both port blocks pass the validated wire span to the existing linked
byte loader and set the link to the first publication instruction. -/
theorem enterPortLoad {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (slot : PortSlot)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * (slot.callSite - 2))) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = imm.signExtend 64 <<< 2) :
    Steps (program base target) s (portLoadEntry base target slot s) := by
  let k := slot.callSite
  let a := (s.writeReg64 .x0 (s.readReg64 .x10)).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x11)).advancePC
  have wa : instruction base target (k - 2) = some (.logicalShift .W64 .ORR .x0 .xzr .x10 .LSL 0) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have wb : instruction base target (k - 1) = some (.logicalShift .W64 .ORR .x1 .xzr .x11 .LSL 0) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (k - 1)) := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    cases slot <;> rfl
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * k) := by
    change a.pc + 4#64 = _
    rw [apc, BitVec.add_assoc]
    cases slot <;> rfl
  have sa : Step (program base target) s a := by
    have bound : 4 * (k - 2) < 2 ^ 64 := by cases slot <;> decide
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.x0, Reg.x10] using stepLoaded bound wa pc loaded live
  have sb : Step (program base target) a b := by
    have bound : 4 * (k - 1) < 2 ^ 64 := by cases slot <;> decide
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, b, Reg.x0, Reg.x1, Reg.x11] using stepLoaded bound wb apc loaded live
  have st : Step (program base target) b (portLoadEntry base target slot s) := by
    have bound : 4 * k < 2 ^ 64 := by cases slot <;> decide
    have call : callSites.lookup (4 * k) = some .loadBE := by cases slot <;> decide
    have inside : k < fixedWords.length := by cases slot <;> decide
    have step := stepLinked bound call inside disp bpc loaded live
    have link : b.pc + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
      rw [bpc, BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 by omega, BitVec.ofNat_add]
    have eq : (b.writeReg64 .lr (b.pc + 4#64)).setPC (target .loadBE) = portLoadEntry base target slot s := by
      rw [link]
      rfl
    exact eq ▸ step
  exact .step sa (.step sb (.step st (.refl _)))

/-- Use the supplier's actual byte loader execution for the native UDP fields. -/
theorem runPortLoad {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} {n : Nat} (slot : PortSlot)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * (slot.callSite - 2))) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = imm.signExtend 64 <<< 2)
    (size : n ≤ 2) (count : s.readReg64 .x11 = BitVec.ofNat 64 n)
    (image : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (codeExtent : LoadLayout base target)
    (inputExtent : (s.readReg64 .x10).toNat + n ≤ 2 ^ 64)
    (readable : Discv5.LoadBE.ARM64.Readable s.mem (s.readReg64 .x10) n)
    (aligned : s.sp.toNat % 16 = 0)
    (linkAligned : (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + BitVec.ofNat 64 (4 * (slot.callSite + 1)) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = BitVec.ofNat 64
        (Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) n)) ∧
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 30#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let a := portLoadEntry base target slot s
  have path := enterPortLoad slot pc live loaded disp
  have a0 : a.readReg64 .x0 = s.readReg64 .x10 := by
    simp (config := {decide := true}) [a, portLoadEntry, Reg.x0, Reg.x1, Reg.lr]
  have a1 : a.readReg64 .x1 = s.readReg64 .x11 := by
    simp (config := {decide := true}) [a, portLoadEntry, Reg.x1, Reg.lr]
  have link : a.readReg64 .lr = base + BitVec.ofNat 64 (4 * (slot.callSite + 1)) := by
    simp [a, portLoadEntry, Reg.lr]
  have apc : a.pc = target .loadBE := rfl
  have entry : Discv5.LoadBE.ARM64.CallEntry a n := by
    refine ⟨live, by omega, a1.trans count, image, codeExtent.valid, ?_, ?_, aligned, link.symm ▸ linkAligned⟩
    · change (a.readReg64 .x0).toNat + n ≤ 2 ^ 64
      rwa [a0]
    · exact a0.symm ▸ readable
  obtain ⟨b, ab, bpc, brun, value, keep⟩ := loadBERunsInCaller (base := base) apc entry
    codeExtent (4 * (slot.callSite + 1)) link (by cases slot <;> decide) loaded
  refine ⟨b, appendSteps path ab, bpc.trans link, brun, keep.memory, keep.stack, ?_, ?_⟩
  · have mem : a.mem = s.mem := rfl
    rw [mem, a0] at value
    rw [← value]
    exact (BitVec.ofNat_toNat 64 (b.readReg64 .x0)).symm
  · intro r n0 n1 n2 n3 n30
    have before : a.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      simp [a, portLoadEntry, State.setPC, State.readReg64, State.writeReg64, RegFile.read,
        RegFile.write, n0, n1, n30]
    have after : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
      simp only [State.readReg64, keep.otherRegisters r n0 n1 n2 n3]
    exact after.trans before

def PortSlot.outputOffset : PortSlot → Nat
  | .udp4 => 88
  | .udp6 => 112

def PortSlot.presence : PortSlot → BitVec 64
  | .udp4 => 2
  | .udp6 => 8

private def PortSlot.jumpToAdvance : PortSlot → BitVec 64
  | .udp4 => 0xc8
  | .udp6 => 0x4c

private theorem portStoreApart (slot : PortSlot) (out : BitVec 64) (i j : Nat)
    (hi : i < 8) (hj : j < 8) :
    out + 120#64 + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j := by
  intro eq
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm out, BitVec.add_comm out] at eq
  have sum := congrArg (fun v : BitVec 64 => (v - out).toNat) eq
  have cancel : (120#64 + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j).toNat := by
    simpa only [BitVec.add_sub_cancel] using sum
  cases slot <;>
    simp only [PortSlot.outputOffset, BitVec.toNat_add, BitVec.toNat_ofNat] at cancel <;> omega

/-- Publish a successfully loaded port, including a canonical empty payload's
zero value. The presence bit distinguishes it from an absent port. -/
theorem publishPort_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (slot : PortSlot)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * (slot.callSite + 1))) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (writePort : s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset) 8 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartPort : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j)
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = 4#64 ∧
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = (s.mem.write64 (s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset) (s.readReg64 .x0)).write64
        (s.readReg64 .x21 + 120#64) (s.mem.read64 (s.readReg64 .x21 + 120#64) ||| slot.presence) := by
  let k := slot.callSite
  let port := s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset
  let has := s.readReg64 .x21 + 120#64
  let present := s.mem.read64 has
  let m := s.mem.write64 port (s.readReg64 .x0)
  let n := m.write64 has (present ||| slot.presence)
  let a := (s.setMem m).advancePC
  let b := (a.writeReg64 .x9 present).advancePC
  let c := (b.writeReg64 .x9 (present ||| slot.presence)).advancePC
  let d := (c.setMem n).advancePC
  let e := (d.writeReg64 .x0 4).advancePC
  let t := e.setPC (base + 0x3b0)
  let jump := slot.jumpToAdvance
  have wa : instruction base target (k + 1) =
      some (.str .X64 .x0 (.Offset .x21 (BitVec.ofNat 64 slot.outputOffset))) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have wb : instruction base target (k + 2) = some (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have wc : instruction base target (k + 3) = some (.logicalImm .W64 .ORR .x9 .x9 slot.presence) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have wd : instruction base target (k + 4) = some (.str .X64 .x9 (.Offset .x21 120)) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have we : instruction base target (k + 5) = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have wt : instruction base target (k + 6) = some (.b jump) := by
    cases slot <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have succPC (j : Nat) : base + BitVec.ofNat 64 (4 * (k + j)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (k + (j + 1))) := by
    rw [BitVec.add_assoc, show 4 * (k + (j + 1)) = 4 * (k + j) + 4 by omega, BitVec.ofNat_add]
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (k + 2)) := by
    change s.pc + 4#64 = _
    rw [pc]
    exact succPC 1
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (k + 3)) := by
    change a.pc + 4#64 = _
    rw [apc]
    exact succPC 2
  have cpc : c.pc = base + BitVec.ofNat 64 (4 * (k + 4)) := by
    change b.pc + 4#64 = _
    rw [bpc]
    exact succPC 3
  have dpc : d.pc = base + BitVec.ofNat 64 (4 * (k + 5)) := by
    change c.pc + 4#64 = _
    rw [cpc]
    exact succPC 4
  have epc : e.pc = base + BitVec.ofNat 64 (4 * (k + 6)) := by
    change d.pc + 4#64 = _
    rw [dpc]
    exact succPC 5
  have small (j : Nat) (hj : j ≤ 6) : 4 * (k + j) < 2 ^ 64 := by
    cases slot <;> simp [k, PortSlot.callSite] <;> omega
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, writePort, a, m, port] using
      stepLoaded (small 1 (by decide)) wa pc loaded live
  have lm : (program base target).CodeLoaded m := loadedAfterWordStore loaded apartPort
  have same : ∀ j < 8, a.mem.cells (has + BitVec.ofNat 64 j) = s.mem.cells (has + BitVec.ofNat 64 j) := by
    intro j bound
    exact writeWord_outside s.mem port _ (portStoreApart slot (s.readReg64 .x21) j · bound ·)
  have sb : Step (program base target) a b := by
    have step := stepLoaded (small 2 (by decide)) wb apc lm live
    have grant : a.mem.canRead has 8 = true :=
      (Discv5.ENREndpoint.ARM64.canRead_same has 8 same).trans readHas
    have val : a.mem.read64 has = present := Discv5.ENREndpoint.ARM64.read64_same has same
    have addr : a.readReg64 .x21 + 120#64 = has := rfl
    have eq : (program base target).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) a = b := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        addr, grant, val, b]
    exact eq ▸ step
  have sc : Step (program base target) b c := by
    have step := stepLoaded (small 3 (by decide)) wc bpc lm live
    change Step (program base target) b ((b.writeReg64 .x9 (b.readReg64 .x9 ||| slot.presence)).advancePC) at step
    have b9 : b.readReg64 .x9 = present := by simp [b, Reg.x9]
    rw [b9] at step
    exact step
  have sd : Step (program base target) c d := by
    have c21 : c.readReg64 .x21 = s.readReg64 .x21 := by
      simp (config := {decide := true}) [c, b, a, State.setMem, Reg.x9, Reg.x21]
      rfl
    have c9 : c.readReg64 .x9 = present ||| slot.presence := by simp [c, Reg.x9]
    have grant : c.mem.canWrite has 8 = true :=
      (Discv5.ENREndpoint.ARM64.allPerm_same (fun p => p.w && !p.x) has 8 same).trans writeHas
    have addr : c.readReg64 .x21 + 120#64 = has := congrArg (· + 120#64) c21
    have step := stepLoaded (small 4 (by decide)) wd cpc lm live
    have eq : (program base target).evalInst (.str .X64 .x9 (.Offset .x21 120)) c = d := by
      simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, addr, c9, grant, d, n]
      rfl
    exact eq ▸ step
  have ln : (program base target).CodeLoaded n := loadedAfterWordStore lm apartHas
  have se : Step (program base target) d e := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, e] using
      stepLoaded (small 5 (by decide)) we dpc ln live
  have st : Step (program base target) e t := by
    have landing : e.pc + jump = base + 0x3b0 := by
      rw [epc, BitVec.add_assoc]
      cases slot <;> rfl
    simpa [Program.evalInst, execInstWithSvc, t, landing] using
      stepLoaded (small 6 (by decide)) wt epc ln live
  refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step se (.step st (.refl t)))))), rfl,
    live, rfl, ?_, ?_, rfl⟩
  · change e.readReg64 .x0 = _
    simp [e, Reg.x0]
  · intro r n0 n9
    let regState := ((s.writeReg64 .x9 present).writeReg64 .x9 (present ||| slot.presence)).writeReg64 .x0 4
    have regs : t.regs = regState.regs := rfl
    simp [State.readReg64, regs, regState, State.writeReg64, RegFile.read, RegFile.write, n0, n9]

end Discv5.ENRDecode.ARM64
