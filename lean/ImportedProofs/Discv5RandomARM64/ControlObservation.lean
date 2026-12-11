import ImportedProofs.Discv5RandomARM64.ExitObservation

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word observeDecoded observed_decoded linear observation linkState)

set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

theorem guard_observation {base : Word} {s : State} (pc : s.pc = base + 44#64) :
    instructionObservation (.cbz .W64 false .x21 108#64) s =
      observation (base + 44#64) (if s.readReg64 .x21 = 0#64 then base + 152#64 else base + 48#64)
        s.sp s.sp := by
  by_cases empty : s.readReg64 .x21 = 0#64 <;>
    simp [instructionObservation,dataAccesses,observation,execInstWithSvc,
      State.readReg,State.setPC,State.advancePC,pc,BitVec.add_assoc,empty]

theorem call_observation {base target : Word} {s : State} (pc : s.pc = base) :
    instructionObservation (.bl (target - base)) s = observation base target s.sp s.sp := by
  simp [instructionObservation,dataAccesses,observation,execInstWithSvc,State.setPC,pc]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

def copyArgObservations (base sp : Word) : List InstructionObservation :=
  [linear (base + 116#64) sp,linear (base + 120#64) sp,linear (base + 124#64) sp,
   linear (base + 128#64) sp,linear (base + 132#64) sp,linear (base + 136#64) sp]

private theorem compare_observed (calls : BranchWords) (s : State) :
    runWordsObserved (compareCount calls) s = some (compared s,[linear s.pc s.sp,linear (s.pc + 4#64) s.sp]) := by
  rw [observed_decoded _ [.moveWide .W64 .MOVZ .x2 32#16 0,
    .addSubShift .W64 .SUBS .xzr .x21 .x2 .LSL 0] _ rfl]
  have h := compare_runs s calls
  rw [runWords_decode] at h
  change some (runDecoded [.moveWide .W64 .MOVZ .x2 32#16 0,
    .addSubShift .W64 .SUBS .xzr .x21 .x2 .LSL 0] s) = _ at h
  rw [Option.some.inj h]
  simp (config := {decide := true}) [observeDecoded,instructionObservation,dataAccesses,linear,observation,
    execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,State.readReg,State.advancePC,
    State.writeReg,State.writeReg64,RegFile.write,State.setPState]

private theorem copy_arguments_observed (calls : BranchWords) (s : State) :
    runWordsObserved (copyArguments calls) s = some (copyArgs s,
      [linear s.pc s.sp,linear (s.pc + 4#64) s.sp,linear (s.pc + 8#64) s.sp]) := by
  rw [observed_decoded _ [.addSubShift .W64 .SUB .x21 .x21 .x2 .LSL 0,
    .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
    .addSubImm .W64 .ADD .x1 .sp 64#12 false] _ rfl]
  have h := copy_args_run calls s
  rw [runWords_decode] at h
  change some (runDecoded [.addSubShift .W64 .SUB .x21 .x21 .x2 .LSL 0,
    .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
    .addSubImm .W64 .ADD .x1 .sp 64#12 false] s) = _ at h
  rw [Option.some.inj h]
  simp (config := { decide := true }) [observeDecoded,instructionObservation,dataAccesses,linear,observation,
    execInstWithSvc,execAddSubShift,execLogicalShift,execAddSubImm,evalAddSub,evalLogical,
    shiftVal,shift64,State.readReg,State.advancePC,State.writeReg,State.writeReg64,
    RegFile.write,BitVec.add_assoc]

theorem copy_args_exact_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 116#64) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem) :
    Trace (program base calls) s (copyArgObservations base s.sp) (copyArgs (selected s)) := by
  have cmp := linear_trace base calls (compareCount calls) s (compared s) _ 29
    (compare_sequential calls) (show 29+2 ≤ 46 by decide) (segment_identity calls 29 2)
    pc loaded (compare_observed calls s) live
  have cmpPC : (compared s).pc = base + 124#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have f : (program base calls).fetch (compared s).pc = some selectInstruction := by
    rw [cmpPC]
    exact (word_fetch base calls ⟨31,by decide⟩).trans (show decode 0x9a8232a2#32 = _ from by decide +kernel)
  have csel : Trace (program base calls) (compared s) [instructionObservation selectInstruction (compared s)]
      (selected s) := by
    apply Trace.step (.inr rfl) (show (compared s).status = .Running from live)
      (loaded_fetch_of_fetch (show (program base calls).CodeLoaded (compared s).mem from loaded) f)
    rw [select_runs]
    exact .nil _ live
  have selectPC : (selected s).pc = base + 128#64 := (compare_select_steps pc live loaded).2
  have cselObs : instructionObservation selectInstruction (compared s) = linear (base + 124#64) s.sp := by
    unfold instructionObservation
    rw [select_runs,cmpPC]
    simp only [selectInstruction,dataAccesses,linear,observation,selectPC]
    rw [show (base + 124#64 + 4#64 : Word) = base + 128#64 by simp [BitVec.add_assoc]]
    rfl
  have args := linear_trace base calls (copyArguments calls) (selected s) (copyArgs (selected s)) _ 32
    (copy_args_sequential calls) (show 32+3 ≤ 46 by decide) (segment_identity calls 32 3)
    selectPC loaded (copy_arguments_observed calls (selected s)) live
  rw [pc] at cmp
  rw [cselObs] at csel
  rw [selectPC,show (selected s).sp = s.sp from rfl] at args
  simpa only [copyArgObservations,List.cons_append,List.nil_append,BitVec.add_assoc] using
    cmp.append (csel.append args)

def resumeObservations (base sp : Word) : List InstructionObservation :=
  [linear (base + 144#64) sp,observation (base + 148#64) (base + 44#64) sp sp]

theorem resume_exact_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 144#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Trace (program base calls) s (resumeObservations base s.sp) (resumeLoop base s) := by
  let move : Instr := .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0
  let mid := (s.writeReg64 .x20 (s.readReg64 .x0)).advancePC
  have f : (program base calls).fetch s.pc = some move := by
    rw [pc]
    exact (word_fetch base calls ⟨36,by decide⟩).trans (show decode 0xaa0003f4#32 = _ from by decide +kernel)
  have effect : execInstWithSvc noSyscalls move s = mid := by
    simp (config := {decide := true}) [move,mid,execInstWithSvc,execLogicalShift,evalLogical,
      shiftVal,shift64,State.readReg,State.writeReg]
  have resumePC : mid.pc = base + 148#64 := by
    change s.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have source : (program base calls).fetch mid.pc = some (.b (-104#64)) := by
    rw [resumePC]
    exact back_fetch base calls
  have tail := of_one_step (.inl (.inl rfl)) source
    (show (program base calls).CodeLoaded mid.mem from loaded)
    (show mid.status = .Running from live) (show (resumeLoop base s).status = .Running from live)
    (back_step resumePC live loaded)
  have head : Trace (program base calls) s
      [instructionObservation move s,instructionObservation (.b (-104#64)) mid] (resumeLoop base s) :=
    .step (.inl (.inl rfl)) live (loaded_fetch_of_fetch loaded f) (effect.symm ▸ tail)
  have stepObs : instructionObservation move s = linear (base + 144#64) s.sp := by
    simp [instructionObservation,dataAccesses,move,effect,mid,linear,observation,pc]
  have backObs : instructionObservation (.b (-104#64)) mid =
      observation (base + 148#64) (base + 44#64) s.sp s.sp := by
    simp [instructionObservation,dataAccesses,observation,execInstWithSvc,State.setPC,
      resumePC,BitVec.add_assoc]
    rfl
  simpa only [resumeObservations,stepObs,backObs] using head

end Discv5.Random.ARM64
