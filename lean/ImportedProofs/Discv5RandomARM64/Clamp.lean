import ImportedProofs.Discv5RandomARM64.Stages

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def selectInstruction : Instr := .condSelect .W64 .CSEL .x2 .x21 .x2 .CC

def chunk (count : Word) : Word := if count.ult 32#64 then count else 32#64

def compareFlags (count : Word) : PState := (AddWithCarry64 count (~~~32#64) true).2

theorem compare_carry (count : Word) : (compareFlags count).c = !count.ult 32#64 := by
  change (1#65 + ((~~~32#64).zeroExtend 65 + count.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide, BitVec.ult_eq_decide]
  have bound := count.isLt
  simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_ofNat]
  by_cases small : count.toNat < 32 <;> simp [small] <;> omega

def compared (s : State) : State :=
  (((s.writeReg64 .x2 32#64).setPState (compareFlags (s.readReg64 .x21))).advancePC).advancePC

def selected (s : State) : State := ((compared s).writeReg64 .x2 (chunk (s.readReg64 .x21))).advancePC

theorem compare_runs (s : State) (calls : BranchWords) :
    runWords (compareCount calls) s = some (compared s) := by
  rw [runWords_decode]
  change some (runDecoded [.moveWide .W64 .MOVZ .x2 32#16 0,
    .addSubShift .W64 .SUBS .xzr .x21 .x2 .LSL 0] s) = _
  simp (config := {decide := true}) [runDecoded, execInstWithSvc, execAddSubShift,
    evalAddSub, shiftVal, shift64, State.readReg, State.writeReg, compared, compareFlags,
    State.writeReg64, State.readReg64, RegFile.write, RegFile.read, State.advancePC,
    State.setPState]

theorem select_runs (s : State) :
    execInstWithSvc noSyscalls selectInstruction (compared s) = selected s := by
  have carry : (compared s).pstate.c = !(s.readReg64 .x21).ult 32#64 := compare_carry _
  have x2 : (compared s).readReg64 .x2 = 32#64 := by
    simp (config := {decide := true}) [compared, State.readReg64, State.writeReg64, RegFile.write,
      RegFile.read, State.setPState, State.advancePC]
  have x21 : (compared s).readReg64 .x21 = s.readReg64 .x21 := by
    simp (config := {decide := true}) [compared, State.readReg64, State.writeReg64, RegFile.write,
      RegFile.read, State.setPState, State.advancePC]
  simp only [selectInstruction, execInstWithSvc, execCondSelect, State.readReg, State.writeReg,
    selected, ConditionHolds, carry, Bool.not_not, x2, x21, chunk]

theorem compare_select_steps {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 116#64) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem) :
    Steps (program base calls) s (selected s) ∧ (selected s).pc = base + 128#64 := by
  obtain ⟨path,addr⟩ := sequential_steps base calls (compareCount calls) s (compared s) 29
    (compare_sequential calls) (show 29 + 2 ≤ 46 by decide) (segment_identity calls 29 2)
    pc loaded (compare_runs _ _) (show (compared s).status = .Running from running)
  have fetched : (program base calls).fetch (base + 124#64) = some selectInstruction :=
    (word_fetch base calls ⟨31,by decide⟩).trans (show decode 0x9a8232a2#32 = _ from by decide +kernel)
  change (compared s).pc = base + 124#64 at addr
  rw [← addr] at fetched
  have retire := Step.exec (show (compared s).status = .Running from running)
    (loaded_fetch_of_fetch (show (program base calls).CodeLoaded (compared s).mem from loaded) fetched)
  change Step (program base calls) (compared s) (execInstWithSvc noSyscalls selectInstruction (compared s)) at retire
  rw [select_runs] at retire
  refine ⟨Discv5.Reseed.ARM64.wrapper_steps_trans path (.step retire (.refl _)),?_⟩
  change (compared s).pc + 4#64 = _
  rw [addr,BitVec.add_assoc]
  rfl

end Discv5.Random.ARM64
