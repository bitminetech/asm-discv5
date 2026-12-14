import ImportedProofs.Discv5ENRDecode.ARM64PairWrite
import Proofs.Discv5RLPHeaderARM64

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.RLPHeader.ARM64 (add64 sub64 clz_width compare_hi)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def listHeaderSize (width : BitVec 64) : Nat :=
  if width.toNat ≤ 55 then 1 else 1 + (Discv5.LogDistance.bitLength width + 7) / 8

def listHeaderGate (base : BitVec 64) (s : State) : State :=
  let width := s.readReg64 .x11
  ((s.writeReg64 .x9 1).setPState (AddWithCarry64 width (~~~55#64) true).2).setPC
    (base + if width.toNat ≤ 55 then 0x20c else 0x1f8)

/-- Canonical short lists have one header byte. Long lists compute the
byte length of the payload size using the executed CLZ sequence. -/
theorem listHeaderGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1ec) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (listHeaderGate base s) := by
  let width := s.readReg64 .x11
  let a := (s.writeReg64 .x9 1).advancePC
  let b := (a.setPState (AddWithCarry64 width (~~~55#64) true).2).advancePC
  have wa : instruction base target 123 = some (.moveWide .W64 .MOVZ .x9 1 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 124 = some (.addSubImm .W64 .SUBS .xzr .x11 55 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 125 = some (.bCond .LS 0x18) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1f0 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x1f4 := by simp [b, apc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, a] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have a11 : a.readReg64 .x11 = width := by simp (config := {decide := true}) [a, width, Reg.x9, Reg.x11]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a11, b] using stepLoaded (by decide) wb apc loaded live
  have flag : ConditionHolds .LS b.pstate = decide (width.toNat ≤ 55) := by
    have hi : ConditionHolds .HI b.pstate = decide (55 < width.toNat) := compare_hi width
    have neg : ConditionHolds .LS b.pstate = !ConditionHolds .HI b.pstate := by
      simp [ConditionHolds, Bool.not_and]
    rw [neg, hi]
    by_cases small : width.toNat ≤ 55 <;> simp [small, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  have st : Step (program base target) b (listHeaderGate base s) := by
    have shape : listHeaderGate base s =
        b.setPC (base + if width.toNat ≤ 55 then 0x20c else 0x1f8) := rfl
    rw [shape]
    have branch := stepLoaded (by decide) wt bpc loaded live
    by_cases small : width.toNat ≤ 55
    · simpa [Program.evalInst, execInstWithSvc, flag, small, bpc, BitVec.add_assoc] using branch
    · have next : b.pc + 4#64 = base + 0x1f8 := by rw [bpc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, flag, small, next, State.advancePC] using branch
  exact .step sa (.step sb (.step st (.refl _)))

def longListHeader (base : BitVec 64) (s : State) : State :=
  let width := s.readReg64 .x11
  let a := s.writeReg64 .x16 71
  let n := BitVec.ofNat 64 (1 + (Discv5.LogDistance.bitLength width + 7) / 8)
  (a.writeReg64 .x9 n).setPC (base + 0x20c)

/-- The computed long-list header is one tag byte followed by the minimum
number of bytes required to encode the payload length. -/
theorem longListHeader_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1f8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (longListHeader base s) := by
  let width := s.readReg64 .x11
  let bits := Discv5.LogDistance.bitLength width
  let zeros := BitVec.ofNat 64 (countLeadingZeros width)
  let rounded := BitVec.ofNat 64 (bits + 7)
  let bytes := BitVec.ofNat 64 ((bits + 7) / 8)
  let a := (s.writeReg64 .x9 zeros).advancePC
  let b := (a.writeReg64 .x16 71).advancePC
  let c := (b.writeReg64 .x9 rounded).advancePC
  let d := (c.writeReg64 .x9 bytes).advancePC
  let t := (d.writeReg64 .x9 (bytes + 1)).advancePC
  have wa : instruction base target 126 = some (.dataProc1 .W64 .CLZ .x9 .x11) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 127 = some (.moveWide .W64 .MOVZ .x16 71 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 128 = some (.addSubShift .W64 .SUB .x9 .x16 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 129 = some (.bitfield .W64 .UBFM .x9 .x9 3 63) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 130 = some (.addSubImm .W64 .ADD .x9 .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1fc := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x200 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x204 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x208 := by simp [d, cpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    change Step (program base target) s ((program base target).evalInst (.dataProc1 .W64 .CLZ .x9 .x11) s)
    exact stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, b] using stepLoaded (by decide) wb apc loaded live
  have bitsBound : bits ≤ 64 := Discv5.LogDistance.bitLength_bound width 64
  have sc : Step (program base target) b c := by
    have b9 : b.readReg64 .x9 = zeros := by simp (config := {decide := true}) [b, a, Reg.x9, Reg.x16]
    have b16 : b.readReg64 .x16 = 71 := by simp [b, Reg.x16]
    have amount : 71#64 - zeros = rounded := by
      change BitVec.ofNat 64 71 - BitVec.ofNat 64 (countLeadingZeros width) = _
      rw [clz_width, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
      change BitVec.ofNat 64 (71 - (64 - bits)) = _
      rw [show 71 - (64 - bits) = bits + 7 by omega]
    simpa [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg, shiftVal, shift64,
      State.writeReg, sub64, b9, b16, amount, c] using stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := by
    have c9 : c.readReg64 .x9 = rounded := by simp [c, Reg.x9]
    have shift : rounded >>> 3 = bytes := by
      apply BitVec.eq_of_toNat_eq
      simp only [rounded, bytes, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show bits + 7 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show (bits + 7) / 8 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
    have step := stepLoaded (by decide) wd cpc loaded live
    change Step (program base target) c ((c.writeReg64 .x9 (c.readReg64 .x9 >>> 3)).advancePC) at step
    rw [c9, shift] at step
    exact step
  have st : Step (program base target) d t := by
    have d9 : d.readReg64 .x9 = bytes := by simp [d, Reg.x9]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, add64, d9, t] using stepLoaded (by decide) wt dpc loaded live
  have regs : ∀ (r : RegFile) index (a b : BitVec 64), (r.write index a).write index b = r.write index b := by
    intro r i a b
    cases r with
    | mk slots =>
      simp only [RegFile.write, RegFile.mk.injEq]
      funext q
      by_cases same : q = i <;> simp [same]
  have commute : ∀ (r : RegFile) (a b : BitVec 64), (r.write 9#5 a).write 16#5 b =
      (r.write 16#5 b).write 9#5 a := by
    intro r a b
    cases r with
    | mk slots =>
      simp only [RegFile.write, RegFile.mk.injEq]
      funext q
      by_cases one : q = 9#5 <;> by_cases two : q = 16#5 <;> simp_all
  have amount : bytes + 1#64 = BitVec.ofNat 64 (1 + (bits + 7) / 8) := by
    change BitVec.ofNat 64 ((bits + 7) / 8) + BitVec.ofNat 64 1 = _
    rw [BitVec.add_comm, BitVec.ofNat_add]
  have eq : t = longListHeader base s := by
    simp [t, d, c, b, a, longListHeader, State.advancePC, State.setPC, State.writeReg64, pc,
      BitVec.add_assoc, regs, commute, amount]
    rfl
  exact eq ▸ (show Steps (program base target) s t from
    .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))))

end Discv5.ENRDecode.ARM64
