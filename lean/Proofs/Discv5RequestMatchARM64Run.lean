import Proofs.Discv5RequestMatchARM64Scan
import Proofs.Discv5RequestMatchARM64Restore
import Requirements.Discv5RequestMatchARM64

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def fullTrace (s : State) : List Access :=
  prepareTrace s ++ scanTrace s 0 slotCount ++ finishTrace s

private theorem guard_bound (s : State) (index : Nat) : (guardTrace s index).length ≤ 8 := by
  unfold guardTrace
  split
  · split <;> simp
  · simp

private theorem probe_bound (s : State) (i : Nat) : (probeTrace s i).length ≤ 477 := by
  unfold probeTrace
  have guards := guard_bound s i
  split
  · split
    · simp only [nodeTrace, endpointTrace, List.length_append, List.length_cons, List.length_nil, compareEvents_length]
      omega
    · simp only [nodeTrace, List.length_append, List.length_cons, List.length_nil, compareEvents_length]
      omega
  · simp only [List.append_nil]
    omega

private theorem scan_bound (s : State) (i n : Nat) : (scanTrace s i n).length ≤ 480 * n + 1 := by
  induction n generalizing i with
  | zero => simp [scanTrace]
  | succ n ih =>
    unfold scanTrace
    have probe := probe_bound s i
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have later := ih (i + 1)
      omega

theorem trace_bound (s : State) : (fullTrace s).length ≤ 15386 := by
  have prep : (prepareTrace s).length = 18 := rfl
  have tail : (finishTrace s).length = 7 := rfl
  have scan := scan_bound s 0 slotCount
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  change (scanTrace s 0 slotCount).length ≤ 15361 at scan
  omega

structure Verified (s t : State) : Prop where
  completed : Completed s t (fullTrace s)
  result : t.readReg64 .x0 = resultAddress s
  state : Restored s t

theorem verified {s : State} (callee : CheckedCompare) (entry : Entry s) : ∃ t, Verified s t := by
  obtain ⟨start, prefixRun, ready⟩ := prepare entry
  have ready32 : LoopState s start 18 0 (31 + 1) := ready
  obtain ⟨before, body, exit, value⟩ := scan callee entry 31 0 start (by decide) ready32
  obtain ⟨endState, suffix, restored, result⟩ := finish entry exit
  exact ⟨endState, ⟨(prefixRun.append body).append suffix, restored.returnPC, restored.live⟩,
    result.trans value, restored⟩

theorem Replay.prefix {base stop : Address} {s t u : State} {events head : List Access}
    (complete : Replay base stop s events t) (returned : t.pc = stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact (before returned).elim
  | next running inside op rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next running inside op rest⟩
    | next _ _ op' rest' =>
      cases Option.some.inj (op.symm.trans op')
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem Replay.unique {base stop : Address} {s t u : State} {events alternate : List Access}
    (a : Replay base stop s events t) (b : Replay base stop s alternate u)
    (left : t.pc = stop) (right : u.pc = stop) :
    t = u ∧ events = alternate := by
  obtain ⟨tail, traceEq, suffix⟩ := a.prefix left b
  cases suffix with
  | done => exact ⟨rfl, by simpa using traceEq⟩
  | next _ inside _ _ => exact (inside right).elim

theorem native_unique {base stop : Address} {s t u : State} {trace : List Access}
    (run : Replay base stop s trace t) (returned : t.pc = stop)
    (other : StepsUntil (program base) (fun st => st.pc = stop) s u) (atLink : u.pc = stop) :
    u = t := by
  induction run generalizing u with
  | done =>
    cases other with
    | refl => rfl
    | step before _ _ => exact (before returned).elim
  | @next current _ i _ running before fetched _ ih =>
    cases other with
    | refl => exact (before atLink).elim
    | step _ transition suffix =>
      have plain : (program base).externAt? current.pc = none := rfl
      cases transition with
      | exec _ fetched' =>
        cases Option.some.inj (fetched.symm.trans fetched')
        exact ih returned suffix atLink
      | halt_unmapped _ absent _ => simp [fetched] at absent
      | extern _ external _ _ => simp [plain] at external
      | extern_fault _ external _ => simp [plain] at external

theorem verified_completed {s t : State} {events : List Access} (callee : CheckedCompare) (entry : Entry s) (run : Completed s t events) :
    Verified s t ∧ events = fullTrace s := by
  obtain ⟨expected, witness⟩ := verified callee entry
  obtain ⟨rfl, traceEq⟩ := run.1.unique witness.completed.1 run.2.1 witness.completed.2.1
  exact ⟨witness, traceEq⟩

theorem Verified.abi {s t : State} (run : Verified s t) :
    t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
      ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  refine ⟨run.state.returnPC, run.state.stack, run.state.preserved.ambient, ?_⟩
  have allowed : ∀ i : Fin 32, preservedRegister ⟨i⟩ = true →
      clobbered ⟨i⟩ = false ∨ (19 ≤ i.val ∧ i.val ≤ 30) := by decide +kernel
  intro r included
  cases allowed r.toFin included with
  | inl never => exact run.state.preserved.registers r never
  | inr spilled => exact run.state.registers r spilled.1 spilled.2

end Discv5.RequestMatch.ARM64
