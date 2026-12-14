import ImportedProofs.Discv5ENRDecode.ARM64Signature

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def pairInitial (s : State) : State :=
  let a := (s.writeReg64 .x25 3).advancePC
  let b := (a.writeReg64 .x26 0).advancePC
  let c := (b.writeReg64 .x27 0).advancePC
  (c.writeReg64 .x28 0).advancePC

/-- Initialize the table cursor, previous key, pair count, and required-key mask. -/
theorem initializePairs {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x11c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairInitial s) ∧ (pairInitial s).pc = base + 0x12c := by
  let a := (s.writeReg64 .x25 3).advancePC
  let b := (a.writeReg64 .x26 0).advancePC
  let c := (b.writeReg64 .x27 0).advancePC
  let t := (c.writeReg64 .x28 0).advancePC
  have wa : instruction base target 71 = some (.moveWide .W64 .MOVZ .x25 3 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 72 = some (.moveWide .W64 .MOVZ .x26 0 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 73 = some (.moveWide .W64 .MOVZ .x27 0 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 74 = some (.moveWide .W64 .MOVZ .x28 0 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x120 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x124 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x128 := by simp [c, bpc, BitVec.add_assoc]
  have tpc : t.pc = base + 0x12c := by simp [t, cpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, a] using
      stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, b] using
      stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, c] using
      stepLoaded (by decide) wc bpc loaded live
  have st : Step (program base target) c t := by
    simpa [Program.evalInst, execInstWithSvc, execMoveWide, t] using
      stepLoaded (by decide) wt cpc loaded live
  exact ⟨.step sa (.step sb (.step sc (.step st (.refl t)))), tpc⟩

def pairBoundary (base : BitVec 64) (s : State) : State :=
  let i := s.readReg64 .x25
  let count := s.readReg64 .x24
  (s.setPState (AddWithCarry64 i (~~~count) true).2).setPC
    (base + if count.toNat ≤ i.toNat then 0x3c8 else 0x134)

/-- Finish the pair scan when the reported item count is exhausted. -/
theorem pairBoundary_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x12c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairBoundary base s) := by
  let i := s.readReg64 .x25
  let count := s.readReg64 .x24
  let cmp := (s.setPState (AddWithCarry64 i (~~~count) true).2).advancePC
  have wa : instruction base target 75 =
      some (.addSubShift .W64 .SUBS .xzr .x25 .x24 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 76 = some (.bCond .CS 0x298) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have cmpPC : cmp.pc = base + 0x130 := by simp [cmp, pc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s cmp := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, cmp, i, count, Reg.x25, Reg.x24] using
      stepLoaded (by decide) wa pc loaded live
  have cc : cmp.pstate.c = decide (count.toNat ≤ i.toNat) :=
    Crypto.ARM64.Imported.carry64_sub_ge i count
  have sb : Step (program base target) cmp (pairBoundary base s) := by
    have step := stepLoaded (by decide) wb cmpPC loaded live
    have next : cmp.pc + 4#64 = base + 0x134 := by rw [cmpPC, BitVec.add_assoc]; rfl
    by_cases done : count.toNat ≤ i.toNat
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, cmpPC,
        pairBoundary, count, i, done, BitVec.add_assoc] using step
    · have step' : Step (program base target) cmp cmp.advancePC := by
        simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, done] using step
      have eq : cmp.advancePC = pairBoundary base s := by
        change cmp.setPC (cmp.pc + 4#64) =
          (s.setPState (AddWithCarry64 i (~~~count) true).2).setPC
            (base + if count.toNat ≤ i.toNat then 0x3c8 else 0x134)
        rw [if_neg done]
        rw [next]
        rfl
      exact eq ▸ step'
  exact .step sa (.step sb (.refl _))

end Discv5.ENRDecode.ARM64
