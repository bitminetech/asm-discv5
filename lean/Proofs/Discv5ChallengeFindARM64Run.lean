import Proofs.Discv5ChallengeFindARM64Scan
import Proofs.Discv5ChallengeFindARM64Restore
import Requirements.Discv5ChallengeFindARM64

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def fullTrace (s : State) : List Access :=
  prepareTrace s ++ scanTrace s slotCount 0 none ++ finishTrace s

private theorem round_bound (s : State) (i : Nat) (spare : Spare) : (roundTrace s i spare).length ≤ 481 := by
  have expire : (expiryTrace s i).length ≤ 7 := by
    unfold expiryTrace
    split
    · simp
    · split <;> simp
  have compare : (matchTrace s i).length ≤ 470 := by
    unfold matchTrace
    split
    · split <;> simp [idTrace, endpointTrace, compareEvents_length]
    · simp [idTrace, compareEvents_length]
  have occupied : (occupiedTrace s i spare).length ≤ 8 := by
    unfold occupiedTrace
    cases spare with
    | none => simp
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp only
      split
      · simp
      · unfold rankingTrace
        split <;> simp
  have free : (freeTrace s spare).length ≤ 4 := by
    unfold freeTrace
    cases spare with
    | none => simp
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp only
      split <;> simp
  unfold roundTrace
  split
  · next live =>
    have active : (slotData s i).sent ≠ 0#64 := by
      have used := (Bool.and_eq_true_iff.mp live).1
      exact fun h => by simp [h] at used
    have time : expired (clock s) (slotData s i) = false :=
      usable_not_expired live
    have expireShort : (expiryTrace s i).length = 5 := by simp [expiryTrace, active, time]
    split
    · simp only [List.length_append, List.length_nil, expireShort]
      omega
    · next no =>
      have compareShort : (matchTrace s i).length ≤ 468 := by
        unfold matchTrace
        cases h : fieldMatches s i false
        · simp [h, idTrace, compareEvents_length]
        · have ep : fieldMatches s i true = false := by
            simpa [matchBoth, h] using no
          simp [h, ep, idTrace, endpointTrace, compareEvents_length]
      simp only [List.length_append, expireShort]
      omega
  · simp only [List.length_append]
    omega

private theorem scan_bound (s : State) (n i : Nat) (spare : Spare) :
    (scanTrace s n i spare).length ≤ 484 * n + 3 := by
  induction n generalizing i spare with
  | zero =>
    unfold scanTrace choiceTrace
    split <;> simp
  | succ n ih =>
    unfold scanTrace
    have round := round_bound s i spare
    split
    · simp only [List.length_append, List.length_nil]
      omega
    · simp only [List.length_append, show (advanceTrace s).length = 3 from rfl]
      have tail := ih (i + 1) (remember spare i (currentSent s i))
      omega

theorem trace_bound (s : State) : (fullTrace s).length ≤ 15519 := by
  have prep : (prepareTrace s).length = 21 := rfl
  have tail : (finishTrace s).length = 7 := rfl
  have scan := scan_bound s slotCount 0 none
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  unfold slotCount at scan ⊢
  omega

structure Verified (s t : State) : Prop where
  completed : Completed s t (fullTrace s)
  result : t.readReg64 .x0 = resultAddress s
  state : Restored s t (clearedMemory s (reference (slotData s) (request s) (endpointBytes s) (clock s) (any s)).cleared)

theorem verified {s : State} (callee : CheckedCompare) (entry : Entry s) : ∃ t, Verified s t := by
  obtain ⟨start, prefixRun, ready, reg, mem⟩ := prepare entry
  have spare : SpareOK s start 0 none := ⟨reg, by simp, by simp⟩
  obtain ⟨before, body, exit, value, memory⟩ :=
    scan callee entry slotCount 0 start none [] (by decide) (by simp) mem spare ready
  obtain ⟨endState, suffix, restored, result⟩ := finish entry exit
  change before.mem = clearedMemory s (reference (slotData s) (request s) (endpointBytes s) (clock s) (any s)).cleared at memory
  exact ⟨endState, ⟨(prefixRun.append body).append suffix, restored.returnPC, restored.live⟩,
    result.trans value, memory ▸ restored⟩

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

end Discv5.ChallengeFind.ARM64
