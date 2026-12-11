import ImportedProofs.Discv5MessageDecrypt.ARM64.Code
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.MessageDecrypt.ARM64

open Arm64

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

private theorem subtraction (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).1 = left - right := by
  change (1#65 + ((~~~right).setWidth 65 + left.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~right + left) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~right), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem lower (s : State) (delta left right : BitVec 64)
    (flags : s.pstate = compareFlags left right) :
    execInstWithSvc noSyscalls (.bCond .CC delta) s =
      if left.toNat < right.toNat then s.setPC (s.pc + delta) else s.advancePC :=
  Discv5.Action.ARM64.branch_low 0#64 s delta left right flags

theorem higher (s : State) (delta left right : BitVec 64)
    (flags : s.pstate = compareFlags left right) :
    execInstWithSvc noSyscalls (.bCond .HI delta) s =
      if right.toNat < left.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  change (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + delta) else s.advancePC) = _
  rw [flags, compare_carry, compare_zero]
  by_cases high : right.toNat < left.toNat
  · have different : left ≠ right := fun eq => by rw [eq] at high; omega
    simp [high, Nat.le_of_lt high, different]
  · by_cases same : left = right
    · simp [high, same]
    · have ne : left.toNat ≠ right.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
      have below : ¬ right.toNat ≤ left.toNat := by omega
      simp [high, below]

def sealedCount (s : State) : BitVec 64 := s.readReg64 .x24 - s.readReg64 .x23

/-- The guard changes the machine state only through its seven decoded instructions.
The two early exits do not execute the remaining checks. -/
def executeGuard (s : State) : State :=
  let run (i : Nat) := execInstWithSvc noSyscalls guardInstructions[i]!
  let adjust := run 0 s
  let first := run 1 adjust
  if first.pc = s.pc + 108#64 then first else
    let checkedMin := run 2 first
    let second := run 3 checkedMin
    if second.pc = s.pc + 108#64 then second else
      run 6 (run 5 (run 4 second))

theorem adjusted_effect (s : State) :
    execInstWithSvc noSyscalls guardInstructions[0]! s =
      ((s.writeReg64 .x24 (sealedCount s)).setPState
        (compareFlags (s.readReg64 .x24) (s.readReg64 .x23))).advancePC := by
  change execInstWithSvc noSyscalls (.addSubShift .W64 .SUBS .x24 .x24 .x23 .LSL 0) s = _
  simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, Nat.zero_mod,
    BitVec.shiftLeft_zero, State.readReg]
  change (((s.writeReg64 .x24 (AddWithCarry64 (s.readReg64 .x24) (~~~(s.readReg64 .x23)) true).1).setPState (compareFlags (s.readReg64 .x24) (s.readReg64 .x23))).advancePC) = _
  rw [subtraction]
  rfl

theorem minimum_effect (s : State) :
    execInstWithSvc noSyscalls guardInstructions[2]! s =
      (s.setPState (compareFlags (s.readReg64 .x24) 17#64)).advancePC := rfl

theorem maximum_effect (s : State) :
    execInstWithSvc noSyscalls guardInstructions[5]! s =
      (s.setPState (compareFlags (s.readReg64 .x24) (s.readReg64 .x9))).advancePC := by
  exact Discv5.Action.ARM64.compare_gpr 0#64 s .x24 .x9

theorem executeGuard_result (s : State) :
    let out := executeGuard s
    out.pc = (if (s.readReg64 .x24).toNat < (s.readReg64 .x23).toNat ∨ (sealedCount s).toNat < 17 ∨
      1304 < (sealedCount s).toNat then s.pc + 108#64 else s.pc + 28#64) ∧
    out.readReg64 .x24 = sealedCount s ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  let adjusted := ((s.writeReg64 .x24 (sealedCount s)).setPState
    (compareFlags (s.readReg64 .x24) (s.readReg64 .x23))).advancePC
  have first : execInstWithSvc noSyscalls guardInstructions[1]! adjusted =
      if (s.readReg64 .x24).toNat < (s.readReg64 .x23).toNat then adjusted.setPC (s.pc + 108#64)
      else adjusted.advancePC := by
    rw [show guardInstructions[1]! = .bCond .CC 104#64 from rfl,
      lower _ _ (s.readReg64 .x24) (s.readReg64 .x23) rfl]
    change (if _ then adjusted.setPC (s.pc + 4#64 + 104#64) else adjusted.advancePC) = _
    rw [BitVec.add_assoc]
    rfl
  have pc4 : adjusted.advancePC.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have count : adjusted.advancePC.readReg64 .x24 = sealedCount s := by
    simp [adjusted, Reg.x24, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write]
  let minChecked := (adjusted.advancePC.setPState (compareFlags (sealedCount s) 17#64)).advancePC
  have second : execInstWithSvc noSyscalls guardInstructions[3]! minChecked =
      if (sealedCount s).toNat < 17 then minChecked.setPC (s.pc + 108#64)
      else minChecked.advancePC := by
    rw [show guardInstructions[3]! = .bCond .CC 96#64 from rfl, lower _ _ (sealedCount s) 17#64 rfl]
    change (if _ then minChecked.setPC (adjusted.advancePC.pc + 4#64 + 96#64) else minChecked.advancePC) = _
    rw [pc4, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have pc16 : minChecked.advancePC.pc = s.pc + 16#64 := by
    change adjusted.advancePC.pc + 4#64 + 4#64 = _
    rw [pc4, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  let withMaximum := (minChecked.advancePC.writeReg64 .x9 1304#64).advancePC
  have setMaximum : execInstWithSvc noSyscalls guardInstructions[4]! minChecked.advancePC = withMaximum := rfl
  have maximumReg : withMaximum.readReg64 .x9 = 1304#64 := by
    simp [withMaximum, Reg.x9, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, RegFile.read, RegFile.write]
  have maximumCount : withMaximum.readReg64 .x24 = sealedCount s := by
    simpa [withMaximum, minChecked, Reg.x24, Reg.x9, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write] using count
  let maxChecked := (withMaximum.setPState (compareFlags (sealedCount s) 1304#64)).advancePC
  have last : execInstWithSvc noSyscalls guardInstructions[6]! maxChecked =
      if 1304 < (sealedCount s).toNat then maxChecked.setPC (s.pc + 108#64)
      else maxChecked.setPC (s.pc + 28#64) := by
    rw [show guardInstructions[6]! = .bCond .HI 84#64 from rfl, higher _ _ (sealedCount s) 1304#64 rfl]
    change (if _ then maxChecked.setPC (minChecked.advancePC.pc + 4#64 + 4#64 + 84#64)
      else maxChecked.setPC (minChecked.advancePC.pc + 4#64 + 4#64 + 4#64)) = _
    rw [pc16]
    simp only [BitVec.add_assoc]
    rfl
  dsimp only
  simp only [executeGuard, adjusted_effect]
  rw [show ((s.writeReg64 .x24 (sealedCount s)).setPState
    (compareFlags (s.readReg64 .x24) (s.readReg64 .x23))).advancePC = adjusted from rfl]
  rw [first]
  by_cases short : (s.readReg64 .x24).toNat < (s.readReg64 .x23).toNat
  · rw [if_pos short]
    simp only [State.setPC, if_pos rfl, short, or_true, true_or, if_true]
    simp [adjusted, State.setPC, State.advancePC, State.setPState, State.writeReg64, State.writeReg,
      State.readReg64, State.readReg, Reg.x24, RegFile.read, RegFile.write]
  · rw [if_neg short]
    have notEarly : adjusted.advancePC.pc ≠ s.pc + 108#64 := by rw [pc4]; bv_omega
    rw [if_neg notEarly, minimum_effect, count]
    rw [show (adjusted.advancePC.setPState (compareFlags (sealedCount s) 17#64)).advancePC =
      minChecked from rfl, second]
    by_cases small : (sealedCount s).toNat < 17
    · simp [short, small, minChecked, adjusted, State.setPC, State.advancePC, State.setPState,
        State.writeReg64, State.writeReg, State.readReg64, State.readReg, Reg.x24, RegFile.read, RegFile.write]
    · rw [if_neg small]
      have notLate : minChecked.advancePC.pc ≠ s.pc + 108#64 := by rw [pc16]; bv_omega
      rw [if_neg notLate, setMaximum, maximum_effect, maximumCount, maximumReg]
      rw [show (withMaximum.setPState (compareFlags (sealedCount s) 1304#64)).advancePC =
        maxChecked from rfl, last]
      by_cases long : 1304 < (sealedCount s).toNat <;>
        simp only [short, small, long, false_or, if_pos, if_neg] <;>
        simp [maxChecked, withMaximum, minChecked, adjusted, State.setPC,
          State.advancePC, State.setPState, State.writeReg64, State.writeReg, State.readReg64,
          State.readReg, Reg.x24, Reg.x9, RegFile.read, RegFile.write]

end Discv5.MessageDecrypt.ARM64
