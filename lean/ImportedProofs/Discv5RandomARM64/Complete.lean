import ImportedProofs.Discv5RandomARM64.Public
import Requirements.Discv5ReseedARM64

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word evaluate)

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def shaSteps : Nat := (wholeCallCode 40#64).length

def copySteps (n : Nat) : Nat := 6 * (n / 8) + 5 * (n % 8) + 4

def loopSteps (n : Nat) : Nat :=
  if empty : n = 0 then 1
  else 27 + shaSteps + copySteps (min n 32) + loopSteps (n - min n 32)
termination_by n
decreasing_by omega

def stepsRequired (s : State) : Nat := 11 + loopSteps (s.readReg64 .x2).toNat + 8

def Completed (base _sha _copy : Word) (calls : BranchWords) (s out : State)
    (events : List InstructionObservation) : Prop :=
  evaluate (program base calls) (stepsRequired s) s = some (out,events)

theorem Trace.evaluated {base : Word} {calls : BranchWords} {s out : State}
    {events : List InstructionObservation} (run : Trace (program base calls) s events out) :
    evaluate (program base calls) events.length s = some (out,events) := by
  induction run with
  | nil s live => simp [evaluate,live]
  | @step s out op tail allowed live fetched _ ih =>
    have executes := Discv5.Random.ARM64.evaluated (base := base) (calls := calls) op s
    have observed : scheduledObservation (program base calls) op s = instructionObservation op s := by
      unfold scheduledObservation instructionObservation
      rw [executes]
    simp (config := {decide := true}) [evaluate,live,fetched,executes,ih,observed]

private theorem copy_observations_length (events : List Discv5.Copy.ARM64.Observation) (sp ret : Word) :
    (copyObservations sp ret events).length = events.length := by
  induction events with
  | nil => rfl
  | cons _ _ ih => simp only [copyObservations,List.length_cons,ih]

theorem iteration_length {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    {dig : List InstructionObservation} {bytes : List Discv5.Copy.ARM64.Observation}
    (run : Iteration base sha copy calls s out (message s) fpcr dig bytes)
    (body : BodyAuthority base sha copy calls s) :
    (iterationObservations base sha copy s dig bytes).length = 27 + shaSteps + copySteps (min (remaining s) 32) := by
  obtain ⟨digested,copied,shaRun,copyEntry,copyRun,_⟩ := run.child
  have ld := serial_observed_length _ _ _ _ shaRun.trace
  rw [message_size] at ld
  have lenSHA : dig.length = shaSteps := ld
  obtain ⟨standard,events,_,_,lenCopy,_,unique,_⟩ :=
    _root_.ARM64.discv5_copy.equal.termination (copyInput digested copy) copyEntry
  have lenC := (unique copied bytes copyRun).2
  rw [← lenC] at lenCopy
  have args := copy_input_registers digested copy
  have guardBody := body_after_guard body
  have digestRegs := sha_registers (body_key_access guardBody) shaRun
  have digestRemaining : remaining digested = remaining s := congrArg BitVec.toNat digestRegs.remaining
  rw [args.length,digestRemaining] at lenCopy
  have wrapperPrep : (prepareObservations (base+48#64) s.sp (s.readReg64 .x19)).length = 16 := rfl
  have wrapperCopy : (copyArgObservations base s.sp).length = 6 := rfl
  have wrapperResume : (resumeObservations base s.sp).length = 2 := rfl
  simp only [iterationObservations,List.length_append,List.length_singleton,wrapperPrep,wrapperCopy,
    copy_observations_length,wrapperResume,lenSHA,lenCopy,copySteps]
  omega

theorem ObservedLoop.length {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    {events : List InstructionObservation} (run : ObservedLoop base sha copy calls fpcr s events out)
    (body : BodyAuthority base sha copy calls s) : events.length = loopSteps (remaining s) := by
  induction run with
  | @zero s empty =>
    have nzero : remaining s = 0 := congrArg BitVec.toNat empty
    rw [nzero,loopSteps]
    rfl
  | @more s mid out digestTrace copyTrace tail nonempty first _ ih =>
    have effect := block_effect body first
    have head := iteration_length first body
    have rest := ih (next_body body effect)
    have npos : remaining s ≠ 0 := by
      intro h
      exact nonempty (BitVec.eq_of_toNat_eq h)
    rw [List.length_append,head,rest,effect.remaining]
    conv_rhs => rw [loopSteps]
    rw [dif_neg npos]

theorem Certified.length {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    {events : List InstructionObservation} (entry : Entry base sha copy calls s)
    (certified : Certified base sha copy calls s out events fpcr) : events.length = stepsRequired s := by
  obtain ⟨mid,obs,run,_,rfl⟩ := certified.observations
  have prefixLen : (entryObservations base s.sp).length = 11 := rfl
  have suffixLen : (Discv5.Reseed.ARM64.exitTrace (base+152#64) (s.sp-192#64) (s.readReg64 .lr)).length = 8 := rfl
  have len := run.length (loop_entry_authority entry)
  have count : remaining (loopStart s) = (s.readReg64 .x2).toNat := congrArg BitVec.toNat (loop_entry_registers s).length
  rw [count] at len
  simp only [List.length_append,prefixLen,suffixLen,len,stepsRequired]
  omega

theorem completed_exists {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) : ∃ out events,
      Completed base sha copy calls s out events ∧ Certified base sha copy calls s out events 0#32 := by
  obtain ⟨out,serial⟩ := return_serial 0#32 entry
  obtain ⟨events,certified⟩ := serial.bounded entry
  have evaluated := certified.bounded.run.evaluated
  rw [certified.length entry] at evaluated
  exact ⟨out,events,evaluated,certified⟩

theorem Completed.result {base sha copy : Word} {calls : BranchWords} {s out : State}
    {events : List InstructionObservation} (entry : Entry base sha copy calls s)
    (done : Completed base sha copy calls s out events) : Certified base sha copy calls s out events 0#32 := by
  obtain ⟨other,seen,ran,result⟩ := completed_exists entry
  obtain ⟨state,trace⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans done))
  subst other
  subst seen
  exact result

end Discv5.Random.ARM64
