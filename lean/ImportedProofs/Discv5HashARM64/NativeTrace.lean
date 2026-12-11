import ImportedProofs.Discv5HashARM64.KeccakSchedule

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (LinkedCall caller_from_view modelAuthority observed_exec_and_enabled)
open Crypto.Keccak256.ARM64 (Execution roundCode callCode)

set_option maxRecDepth 16384

theorem same_evaluation (instruction : Instr) (s : State) :
    execInstWithSvc (evalSvc noSyscalls) instruction s = execInstWithSvc noSyscalls instruction s := by
  have same : evalSvc noSyscalls = noSyscalls := by
    funext state
    simp [evalSvc, noSyscalls, State.setStatus]
  rw [same]

theorem observed_unique {p : Program} {s a b : State} {one two : List InstructionObservation}
    (first : ObservedSteps p s one a) (second : ObservedSteps p s two b)
    (len : one.length = two.length) : a = b ∧ one = two := by
  induction first generalizing b two with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | step => simp at len
  | step _ _ fetch _ ih =>
    cases second with
    | nil => simp at len
    | step _ _ fetchB tailB =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      cases Option.some.inj (fetch.symm.trans fetchB)
      obtain ⟨out, trace⟩ := ih tailB len
      exact ⟨out, congrArg (List.cons _) trace⟩

theorem keccak_observed {base keccak : Address} {calls : CallWords} {s out : State}
    {ops : List Instr} {events : List InstructionObservation}
    (run : Execution keccak s ops events out) (allowed : ops.all permittedInstruction = true) : ObservedSteps (program base calls) s events out := by
  induction run with
  | nil => exact .nil _
  | @step s out i ops events live fetched tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    have empty (p : Address) : (Crypto.Keccak256.ARM64.program keccak).externAt? p = none := rfl
    have own (p : Address) : (program base calls).externAt? p = none := wrapper_no_hooks base p calls
    have code : (program base calls).fetchMem s.mem s.pc = some i := by
      simpa only [Program.fetchMem, empty, own] using fetched
    have eval : (program base calls).evalInst i s = execInstWithSvc noSyscalls i s := same_evaluation i s
    exact .step (.permitted allowed.1) live code (eval.symm ▸ ih allowed.2)

private theorem sha_static_observed {base sha : Address} {calls : CallWords} {s out : State}
    {code : List (BitVec 32)} {events : List InstructionObservation}
    (permitted : PermittedWords code) (loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem)
    (path : StaticPath sha code s) (observed : runWordsObserved code s = some (out, events))
    (running : out.status = .Running) : ObservedSteps (program base calls) s events out := by
  induction code generalizing s events with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, rfl⟩ := observed
    exact .nil _
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some op =>
      obtain ⟨tail, tailTrace, rfl⟩ := labeled_observed_cons word rest s out events op decoded observed
      have pathParts := path
      simp only [StaticPath, decoded] at pathParts
      have ok := permitted word (by simp) op decoded
      have live := permitted_running_before op ok s
        (runWords_running_before rest _ out permitted.tail
          (observed_exec_and_enabled rest _ out tail tailTrace).1 running)
      have evaluated : (program base calls).evalInst op s = execInstWithSvc noSyscalls op s :=
        same_evaluation op s
      have imported := loaded_fetch_of_fetch loaded pathParts.1
      have other (p : Address) : (Crypto.ARM64.Imported.program sha).externAt? p = none := by
        simp [Crypto.ARM64.Imported.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
      have code : (program base calls).fetchMem s.mem s.pc = some op := by
        simpa only [Program.fetchMem, wrapper_no_hooks base _ calls, other] using imported
      exact .step (.permitted ok) live code
        (evaluated.symm ▸ ih permitted.tail (permitted_codeLoaded op ok s loaded) pathParts.2 tailTrace)

theorem observed_sha {base sha : Address} {calls : CallWords} {s out : State}
    {events : List InstructionObservation} {data : Crypto.Reference.ByteList} {extent : Nat} {fpcr : BitVec 32}
    (entry : PermissionViewInputs sha s data extent (modelAuthority s.mem))
    (loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem)
    (run : LinkedCall sha s data extent fpcr out events) :
    ObservedSteps (program base calls) s events out := by
  let code := wholeCallCode (BitVec.ofNat 64 data.bytes.size)
  have supplied := caller_from_view sha s data extent entry loaded
  have executed := (observed_exec_and_enabled code s out events run.trace).1
  have path := whole_call_staticPath sha s data.bytes (caller_entry_inputs sha s data extent supplied)
    out executed run.running
  exact sha_static_observed (whole_call_permitted _) loaded path run.trace run.running

end Discv5.Hash.ARM64
