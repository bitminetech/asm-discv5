import ImportedProofs.Discv5ReseedARM64.WrapperTrace
import ImportedProofs.Discv5ARM64SHA256Schedule

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported Discv5.ARM64.SHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Each recorded event is paired with the ISA's real memory fetch, decoder,
state update and precise data footprint. -/
inductive FetchedTrace (prog : Program) : State → List InstructionObservation → State → Prop where
  | done (s : State) (live : s.status = .Running) : FetchedTrace prog s [] s
  | step {s out : State} {op : Instr} {rest : List InstructionObservation}
      (scalar : permittedInstruction op = true ∨ ∃ d, op = .bl d)
      (live : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some op)
      (evaluation : prog.evalInst op s = execInstWithSvc noSyscalls op s)
      (tail : FetchedTrace prog (prog.evalInst op s) rest out) :
      FetchedTrace prog s (instructionObservation op s :: rest) out

theorem FetchedTrace.append {prog : Program} {s t u : State} {left right : List InstructionObservation}
    (first : FetchedTrace prog s left t) (second : FetchedTrace prog t right u) :
    FetchedTrace prog s (left ++ right) u := by
  induction first with
  | done => exact second
  | step scalar live fetch ran _ ih => exact .step scalar live fetch ran (ih second)

theorem FetchedTrace.translate {a b : Program} {s u : State} {trace : List InstructionObservation}
    (run : FetchedTrace a s trace u)
    (fetch : ∀ st : State, a.fetchMem st.mem st.pc = b.fetchMem st.mem st.pc)
    (eval : ∀ op st, a.evalInst op st = b.evalInst op st) : FetchedTrace b s trace u := by
  induction run with
  | done _ live => exact .done _ live
  | @step s out op rest scalar live code ran tail ih =>
    exact .step scalar live ((fetch s).symm.trans code) ((eval op s).symm.trans ran) (eval op s ▸ ih)

theorem static_trace {base : Word} {s out : State} {code : List (BitVec 32)}
    {trace : List InstructionObservation} (permitted : PermittedWords code)
    (loaded : (program base).CodeLoaded s.mem) (path : StaticPath base code s)
    (observed : runWordsObserved code s = some (out, trace)) (running : out.status = .Running) :
    FetchedTrace (program base) s trace out := by
  induction code generalizing s trace with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, rfl⟩ := observed
    exact .done _ running
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some op =>
      obtain ⟨tail, tailTrace, rfl⟩ := labeled_observed_cons word rest s out trace op decoded observed
      have pathParts := path
      simp only [StaticPath, decoded] at pathParts
      have ok := permitted word (by simp) op decoded
      have live := permitted_running_before op ok s
        (runWords_running_before rest _ out permitted.tail
          (observed_exec_and_enabled rest _ out tail tailTrace).1 running)
      have evaluated := evalInst_permitted base op ok s
      exact .step (Or.inl ok) live (loaded_fetch_of_fetch loaded pathParts.1) evaluated
        (evaluated.symm ▸ ih permitted.tail (permitted_codeLoaded op ok s loaded) pathParts.2 tailTrace)

theorem linked_sha_trace {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    FetchedTrace (wrapper base branch) (childState s target) observations after := by
  let t := childState s target
  let msg := message s
  let code := wholeCallCode (BitVec.ofNat 64 msg.bytes.size)
  have loaded := child_loaded entry
  have typed := caller_from_view target t msg 88 (child_permissions entry) loaded
  have executed := (observed_exec_and_enabled code t after observations called.trace).1
  have path := whole_call_staticPath target t msg.bytes (caller_entry_inputs target t msg 88 typed)
    after executed called.running
  exact (static_trace (whole_call_permitted _) loaded path called.trace called.running).translate
    (fun state => (wrapper_fetch_child base target branch state).symm) (fun _ _ => rfl)

theorem wrapper_linear_trace (base : Word) (branch : BitVec 32) (code : List (BitVec 32))
    (s out : State) (obs : List InstructionObservation) (offset : Nat)
    (sequential : SequentialWords code) (bound : offset + code.length ≤ 34)
    (identity : ∀ (i : Nat) (hi : i < code.length), code[i] = (words branch)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (wrapper base branch).CodeLoaded s.mem)
    (observed : runWordsObserved code s = some (out, obs)) (running : out.status = .Running) :
    FetchedTrace (wrapper base branch) s obs out := by
  induction code generalizing s offset obs with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, rfl⟩ := observed
    exact .done _ running
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some op =>
      obtain ⟨tail, tailTrace, rfl⟩ := labeled_observed_cons word rest s out obs op decoded observed
      let mid := execInstWithSvc noSyscalls op s
      have stepSequential := sequential word (by simp) op decoded
      have allowed := sequential_permitted op stepSequential
      have executed := (observed_exec_and_enabled rest mid out tail tailTrace).1
      have nextRunning := runWords_running_before rest mid out sequential.tail.permitted executed running
      have nowRunning := permitted_running_before op allowed s nextRunning
      have nextAddress : mid.pc = base + BitVec.ofNat 64 (4 * (offset + 1)) := by
        rw [sequential_pc op stepSequential s nextRunning, pc]
        simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      have tailIdentity (i : Nat) (hi : i < rest.length) : rest[i] = (words branch)[(offset + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : offset + (i + 1) = (offset + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      have tailRun := ih mid tail (offset + 1) sequential.tail
        (by simp only [List.length_cons] at bound; omega) tailIdentity nextAddress
        (permitted_codeLoaded op allowed s loaded) tailTrace
      have headWord : word = (words branch)[offset]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have fetched : (wrapper base branch).fetch s.pc = some op := by
        rw [pc, wrapper_fetch base branch ⟨offset, by simp only [List.length_cons] at bound; omega⟩, ← headWord, decoded]
      have evaluated : (wrapper base branch).evalInst op s = mid := by
        change execInstWithSvc (evalSvc noSyscalls) op s = _
        cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed <;> rfl
      exact .step (Or.inl allowed) nowRunning (loaded_fetch_of_fetch loaded fetched) evaluated (evaluated.symm ▸ tailRun)

end Discv5.Reseed.ARM64
