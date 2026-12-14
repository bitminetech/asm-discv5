import ImportedProofs.Discv5ENRDecode.ARM64PairGate
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def pairKeptKey (s : State) : State :=
  (s.writeReg64 .x26 (s.readReg64 .x14)).setMem (s.mem.write64 (s.sp + 96) (s.readReg64 .x15))

/-- After the key passes ordering, the native code preserves it as the next
predecessor before checking the current pair's output and item bounds. -/
theorem pairKeepKey {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x198) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (write : s.mem.canWrite (s.sp + 96#64) 8 = true) :
    Steps (program base target) s ((pairKeptKey s).setPC (base + 0x1a0)) := by
  let a := (s.writeReg64 .x26 (s.readReg64 .x14)).advancePC
  let b := (pairKeptKey s).setPC (base + 0x1a0)
  have wa : instruction base target 102 = some (.logicalShift .W64 .ORR .x26 .xzr .x14 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 103 = some (.str .X64 .x15 (.Offset .sp 96)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x19c := by simp [a, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.xzr] using step
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc loaded live
    let stored := (a.setMem (s.mem.write64 (s.sp + 96#64) (s.readReg64 .x15))).advancePC
    have aAlign : a.spAligned = true := aligned
    have grant : a.mem.canWrite (a.sp + 96#64) 8 = true := write
    have data : a.readReg64 .x15 = s.readReg64 .x15 := by
      simp (config := {decide := true}) [a, Reg.x15, Reg.x26]
    have store : Step (program base target) a stored := by
      simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, aAlign, grant, data,
        stored] using step
    have eq : stored = b := by
      simp [stored, a, b, pairKeptKey, pc, State.writeReg64, State.advancePC, State.setPC,
        State.setMem, BitVec.add_assoc]
    exact eq ▸ store
  exact .step sa (.step sb (.refl b))

def pairRoom (base : BitVec 64) (s : State) : State :=
  let count := s.readReg64 .x27
  (s.setPState (AddWithCarry64 count (~~~128#64) true).2).setPC
    (base + if 128 ≤ count.toNat then 0x494 else 0x1a8)

theorem pairRoom_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1a0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairRoom base s) := by
  let count := s.readReg64 .x27
  let a := (s.setPState (AddWithCarry64 count (~~~128#64) true).2).advancePC
  have wa : instruction base target 104 = some (.addSubImm .W64 .SUBS .xzr .x27 128 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 105 = some (.bCond .CS 0x2f0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1a4 := by simp [a, pc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, count] using stepLoaded (by decide) wa pc loaded live
  have cc : a.pstate.c = decide (128 ≤ count.toNat) := Crypto.ARM64.Imported.carry64_sub_ge count 128
  have sb : Step (program base target) a (pairRoom base s) := by
    have step := stepLoaded (by decide) wb apc loaded live
    by_cases full : 128 ≤ count.toNat
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, apc,
        pairRoom, count, full, BitVec.add_assoc] using step
    · have next : a.pc + 4#64 = base + 0x1a8 := by rw [apc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, cc, pairRoom,
        count, full, State.advancePC, next] using step
  exact .step sa (.step sb (.refl _))

def pairValueGate (base : BitVec 64) (s : State) : State :=
  let index := s.readReg64 .x25 + 1
  let count := s.readReg64 .x24
  ((s.writeReg64 .x13 index).setPState (AddWithCarry64 index (~~~count) true).2).setPC
    (base + if count.toNat ≤ index.toNat then 0x494 else 0x1b4)

/-- Reject a key missing its following value, before reading the value row. -/
theorem pairValueGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1a8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (pairValueGate base s) := by
  let index := s.readReg64 .x25 + 1
  let count := s.readReg64 .x24
  let a := (s.writeReg64 .x13 index).advancePC
  let b := (a.setPState (AddWithCarry64 index (~~~count) true).2).advancePC
  have wa : instruction base target 106 = some (.addSubImm .W64 .ADD .x13 .x25 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 107 = some (.addSubShift .W64 .SUBS .xzr .x13 .x24 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 108 = some (.bCond .CS 0x2e4) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1ac := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x1b0 := by simp [b, apc, State.setPState, BitVec.add_assoc]
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, index, add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, a, b, count, Reg.x13, Reg.x24] using stepLoaded (by decide) wb apc loaded live
  have cc : b.pstate.c = decide (count.toNat ≤ index.toNat) :=
    Crypto.ARM64.Imported.carry64_sub_ge index count
  have st : Step (program base target) b (pairValueGate base s) := by
    have step := stepLoaded (by decide) wc bpc loaded live
    have shape : pairValueGate base s =
        b.setPC (base + if count.toNat ≤ index.toNat then 0x494 else 0x1b4) := rfl
    rw [shape]
    by_cases missing : count.toNat ≤ index.toNat
    · have landing : b.pc + 0x2e4 = base + 0x494 := by rw [bpc, BitVec.add_assoc]; rfl
      simpa only [Program.evalInst, execInstWithSvc, ConditionHolds, cc, missing, if_pos,
        decide_true, landing] using step
    · have next : b.pc + 4#64 = base + 0x1b4 := by rw [bpc, BitVec.add_assoc]; rfl
      have branch : Step (program base target) b b.advancePC := by
        simpa only [Program.evalInst, execInstWithSvc, ConditionHolds, cc, missing, decide_false,
          Bool.false_eq_true, if_false] using step
      rw [if_neg missing, ← next]
      exact branch
  exact .step sa (.step sb (.step st (.refl _)))

end Discv5.ENRDecode.ARM64
