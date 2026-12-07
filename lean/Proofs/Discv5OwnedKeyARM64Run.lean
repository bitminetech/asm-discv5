import Proofs.Discv5OwnedKeyARM64Grants

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace saved_length)
open Discv5.Copy.ARM64 (writeBytes_perm)

theorem Replay.first_unique {base stop : Address} {s a b : State} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.pc = stop) (rb : b.pc = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside ra)
  | next _ outside fetch _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other _ =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih ‹Replay _ _ _ _ _› ra rb
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem first_native_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      have agree {x y z : State} (lhs : Step (program base) x y) (rhs : Step (program base) x z) :
          y = z := by
        have noHooks (addr : Address) : (program base).externAt? addr = none := rfl
        cases lhs <;> cases rhs <;> simp_all [noHooks]
      cases agree first second
      exact ih rest ar br

def trace (s : State) : List Access := prepareTrace s ++ scanTrace s 0 6 ++ finishTrace s

private theorem probe_bound (s : State) (i : Candidate) : (probeTrace s i).length ≤ 78 := by
  unfold probeTrace compareEvents
  rw [List.length_append]
  split
  · have small : count i ≤ 9 := (by decide +kernel : ∀ j : Candidate, count j ≤ 9) i
    simp only [List.length_append, List.length_map, List.length_singleton,
      Discv5.Model.ByteEqual.ARM64.callTrace_length]
    change 3 + (6 + (7 * count i + 5) + 1) ≤ 78
    omega
  · change 3 ≤ 78; decide

private theorem scan_bound (s : State) (n index : Nat) : (scanTrace s index n).length ≤ 81 * n + 1 := by
  induction n generalizing index with
  | zero => simp [scanTrace]
  | succ n ih =>
    unfold scanTrace
    rw [List.length_append]
    have cap := probe_bound s (candidate index)
    split
    · simp; omega
    · rw [List.length_append]
      have tail := ih (index + 1)
      change (probeTrace s (candidate index)).length + (3 + (scanTrace s (index + 1) n).length) ≤ _
      omega

structure Execution (s t : State) (obs : List Access) : Prop where
  completed : Completed s t obs
  bound : obs.length ≤ 600
  restored : Restored s t
  result : t.readReg64 .x0 = ARM64.result s
  grants : ∀ e ∈ obs, Granted s e
  events : obs = trace s

theorem execute (callee : CheckedCompare) {s : State} (entry : Entry s) :
    ∃ t, Execution s t (trace s) := by
  obtain ⟨a, frontRun, init⟩ := prepare entry
  obtain ⟨b, search, atReturn, value⟩ := scan callee entry 5 0 a (by decide) init
  obtain ⟨t, tail, restored, final⟩ := finish entry atReturn
  have run : Replay s.pc (returnPC s) s (trace s) t := (frontRun.append search).append tail
  refine ⟨t, ⟨run, restored.returnPC, restored.live⟩, ?_, restored,
    final.trans (value.trans (result_scan s).symm), ?_, rfl⟩
  · simp only [trace, List.length_append]
    have head : (prepareTrace s).length = 11 := rfl
    have endSize : (finishTrace s).length = 7 := rfl
    have loop := scan_bound s 6 0
    rw [head, endSize]
    omega
  · intro ev member
    simp only [trace, List.mem_append] at member
    rcases member with (before | search) | after
    · exact prepare_granted entry ev before
    · exact scan_granted entry 6 0 search
    · exact finish_granted entry ev after

theorem execution_of_completed (callee : CheckedCompare) {s t : State} {obs : List Access}
    (entry : Entry s) (completed : Completed s t obs) : Execution s t obs := by
  obtain ⟨other, native⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact native

theorem outside_frame {s t : State} {obs : List Access} (entry : Entry s) (run : Execution s t obs)
    (a : Address) (outside : ¬(stack s).Contains a) : t.mem.cells a = s.mem.cells a := by
  rw [run.restored.memory]
  exact stack_prefix_outside entry (by rw [saved_length]; decide) outside

theorem effects_of_execution {s t : State} {obs : List Access} (run : Execution s t obs) :
    t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace ∧ t.mem.perm = s.mem.perm := by
  have oracle := congrArg State.oracleIdx run.restored.preserved.ambient
  have io := congrArg State.trace run.restored.preserved.ambient
  refine ⟨oracle, io, ?_⟩
  funext a
  rw [run.restored.memory, spilled, writeBytes_perm]

end Discv5.OwnedKey.ARM64
