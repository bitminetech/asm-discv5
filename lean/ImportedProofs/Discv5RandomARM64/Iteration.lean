import ImportedProofs.Discv5RandomARM64.PreparationPath
import ImportedProofs.Discv5RandomARM64.CopyPath
import ImportedProofs.Discv5ARM64SHA256Call

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState wrapper_steps_trans)
open Discv5.ARM64.SHA256 (LinkedCall modelAuthority)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000

theorem child_step {base : Word} {calls : BranchWords} {p : Program} {s t : State}
    (none : ∀ pc, p.externAt? pc = Option.none) (services : p.svc = noSyscalls)
    (run : Step p s t) : Step (program base calls) s t := by
  cases run with
  | @exec op live fetched =>
    have appeared : (program base calls).fetchMem s.mem s.pc = some op := by
      simpa only [Program.fetchMem, no_hooks, none] using fetched
    have eval : (program base calls).evalInst op s = p.evalInst op s := by
      simp only [Program.evalInst, services]
      rfl
    exact eval ▸ .exec live appeared
  | halt_unmapped live fetched _ =>
    exact .halt_unmapped live (by simpa only [Program.fetchMem, no_hooks, none] using fetched) (no_hooks _ _ _)
  | extern _ hooked => simp [none] at hooked
  | extern_fault _ hooked => simp [none] at hooked

theorem child_steps {base : Word} {calls : BranchWords} {p : Program} {s t : State}
    (none : ∀ pc, p.externAt? pc = Option.none) (services : p.svc = noSyscalls)
    (run : Steps p s t) : Steps (program base calls) s t := by
  induction run with
  | refl s => exact .refl s
  | step first _ ih => exact .step (child_step none services first) ih

theorem child_steps_until {base : Word} {calls : BranchWords} {p : Program} {s t : State}
    {stop : State → Prop} (none : ∀ pc, p.externAt? pc = Option.none) (services : p.svc = noSyscalls)
    (run : StepsUntil p stop s t) : Steps (program base calls) s t := by
  induction run <;> first | exact .refl _ | exact .step (child_step none services ‹Step p _ _›) ‹Steps _ _ _›

def shaInput (s : State) (target : Word) : State := linkState (prepared (afterGuard s)) target

def copyInput (s : State) (target : Word) : State := linkState (copyArgs (selected s)) target

structure Iteration (base sha copy : Word) (calls : BranchWords) (s out : State)
    (message : Crypto.Reference.ByteList) (fpcr : BitVec 32)
    (digestTrace : List InstructionObservation) (copyTrace : List Discv5.Copy.ARM64.Observation) : Prop where
  actual : Steps (program base calls) s out
  child : ∃ shaOut copyOut, LinkedCall sha (shaInput s sha) message 64 fpcr shaOut digestTrace ∧
    Discv5.Copy.ARM64.Entry (copyInput shaOut copy) ∧
    Discv5.Copy.ARM64.Completed (copyInput shaOut copy) copyOut copyTrace ∧ out = resumeLoop base copyOut

theorem run_iteration {base sha copy : Word} {calls : BranchWords} {s : State}
    {message : Crypto.Reference.ByteList} {fpcr : BitVec 32} (reloc : Relocations base sha copy calls)
    (pc : s.pc = base + 44#64) (running : s.status = .Running)
    (nonempty : s.readReg64 .x21 ≠ 0#64)
    (loaded : (program base calls).CodeLoaded s.mem) (key : KeyAccess (afterGuard s))
    (counter : CounterAccess (afterGuard s))
    (headerLoaded : (program base calls).CodeLoaded (withHeader (afterGuard s)).mem)
    (keyLoaded : (program base calls).CodeLoaded (withKey (afterGuard s)).mem)
    (counterLoaded : (program base calls).CodeLoaded (counterUpdate (withKey (afterGuard s))).mem)
    (entry : PermissionViewInputs sha (shaInput s sha) message 64 (modelAuthority (shaInput s sha).mem))
    (shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded (shaInput s sha).mem)
    (resumeLoaded : ∀ shaOut trace, LinkedCall sha (shaInput s sha) message 64 fpcr shaOut trace →
      (program base calls).CodeLoaded shaOut.mem)
    (copyEntry : ∀ shaOut trace, LinkedCall sha (shaInput s sha) message 64 fpcr shaOut trace →
      Discv5.Copy.ARM64.Entry (copyInput shaOut copy))
    (copyLoaded : ∀ shaOut trace copyOut events,
      LinkedCall sha (shaInput s sha) message 64 fpcr shaOut trace →
      Discv5.Copy.ARM64.Completed (copyInput shaOut copy) copyOut events →
      (program base calls).CodeLoaded copyOut.mem) :
    ∃ out digestTrace copyTrace, Iteration base sha copy calls s out message fpcr digestTrace copyTrace := by
  have atPrepare : (afterGuard s).pc = base + 48#64 := by
    change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
    rw [if_neg nonempty,pc,BitVec.add_assoc]
    rfl
  have guard := guard_step pc running loaded
  obtain ⟨prepare, atSha⟩ := prepare_steps atPrepare running key counter loaded headerLoaded keyLoaded counterLoaded
  have callSha := sha_step reloc atSha counterLoaded ((key_staged _ key).status.trans running)
  obtain ⟨shaOut, observations, calledSha⟩ := Discv5.ARM64.SHA256.sha_linked_call _ _ _ _ fpcr entry shaLoaded
  have actualSha : Steps (program base calls) (shaInput s sha) shaOut :=
    child_steps (program_no_hooks sha) rfl calledSha.actualSteps
  have resumePC : shaOut.pc = base + 116#64 := by
    rw [calledSha.returnAddress]
    change (prepared (afterGuard s)).pc + 4#64 = _
    rw [atSha,BitVec.add_assoc]
    rfl
  have afterSha := resumeLoaded _ _ calledSha
  obtain ⟨arguments, atCopy⟩ := copy_args_steps resumePC afterSha calledSha.running
  have callCopy := copy_step reloc atCopy afterSha calledSha.running
  have ready := copyEntry _ _ calledSha
  obtain ⟨copyOut, events, copied, path, _⟩ :=
    _root_.ARM64.discv5_copy.equal.termination (copyInput shaOut copy) ready
  have actualCopy : Steps (program base calls) (copyInput shaOut copy) copyOut :=
    child_steps_until (fun _ => rfl) rfl path
  have copyReturn : copyOut.pc = base + 144#64 := by
    rw [copied.2.1]
    change (copyArgs (selected shaOut)).pc + 4#64 = _
    rw [atCopy,BitVec.add_assoc]
    rfl
  have finish := after_copy copyReturn (copyLoaded _ _ _ _ calledSha copied) copied.2.2
  exact ⟨_, observations, events, ⟨.step guard (wrapper_steps_trans prepare (.step callSha
    (wrapper_steps_trans actualSha (wrapper_steps_trans arguments (.step callCopy
      (wrapper_steps_trans actualCopy finish)))))), _, _, calledSha, ready, copied, rfl⟩⟩

end Discv5.Random.ARM64
