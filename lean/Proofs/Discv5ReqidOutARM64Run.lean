import Proofs.Discv5ReqidOutARM64Grants

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace saved_length)
open Discv5.Copy.ARM64 (read_written writeBytes_perm)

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

structure Execution (s t : State) (trace : List Access) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 71 + 5 * (length s).toNat
  restored : Restored s t
  pointer : t.readReg64 .x0 = endPointer (destination s) (identifier s)
  grants : ∀ ev ∈ trace, Granted s ev
  childTrace : ∃ callStart childFinal childTrace,
    Cursor s 12 callStart ∧ ChildArgs s callStart ∧
    RLPBytes.ARM64.Entry (childState s callStart) ∧
    RLPBytes.ARM64.Completed (childState s callStart) childFinal childTrace ∧
    trace = prepareTrace s ++ ([callEvent s] ++ childTrace.map adapt) ++ finishTrace s

theorem execute (callee : RLPBytes.ARM64.EqualStatement) {s : State} (entry : Entry s) :
    ∃ t trace, Execution s t trace := by
  obtain ⟨callStart, before, cursor, rawArgs⟩ := prepare entry
  have args := child_args entry cursor rawArgs
  obtain ⟨after, childTrace, completed, middle, afterCursor, pointer, budget⟩ :=
    checked_call callee entry cursor args
  obtain ⟨t, tail, restored, result⟩ := finish entry afterCursor
  let trace := prepareTrace s ++ ([callEvent s] ++ childTrace.map adapt) ++ finishTrace s
  have run : Replay s.pc (returnPC s) s trace t := (before.append middle).append tail
  obtain ⟨grants, _⟩ := callee.memorySafety _ _ _ (childEntry entry cursor args) completed
  refine ⟨t, trace, ⟨run, restored.returnPC, restored.live⟩, ?_, restored,
    result.trans pointer, ?_, ⟨callStart, after, childTrace, cursor, args, childEntry entry cursor args, completed, rfl⟩⟩
  · simp only [trace, List.length_append, List.length_map, List.length_singleton]
    have front : (prepareTrace s).length = 12 := rfl
    have back : (finishTrace s).length = 7 := rfl
    rw [front, back]
    omega
  · intro ev hit
    simp only [trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (inBefore | atCall | inChild) | inTail
    · exact prepare_granted entry ev inBefore
    · subst ev
      exact plain_granted entry 12
    · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp inChild
      exact adapt_granted entry cursor args e (grants e listed)
    · exact finish_granted entry ev inTail

theorem execution_of_completed (callee : RLPBytes.ARM64.EqualStatement) {s t : State} {trace : List Access}
    (entry : Entry s) (completed : Completed s t trace) : Execution s t trace := by
  obtain ⟨other, events, native⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact native

theorem reference_result {s t : State} {trace : List Access} (entry : Entry s) (run : Execution s t trace) :
    t.readReg64 .x0 = endPointer (destination s) (identifier s) ∧
      RLPBytes.ARM64.readBytes t.mem (destination s) (encoded s).length = encoded s := by
  refine ⟨run.pointer, ?_⟩
  rw [run.restored.memory]
  exact read_written (spilled s) (destination s) (encoded s)
    (by have bound := output_nowrap entry; change (destination s).toNat + (encoded s).length < 2^64 at bound; omega)

theorem outside_frame {s t : State} {trace : List Access} (entry : Entry s) (run : Execution s t trace)
    (a : Address) (outsideOutput : ¬(output s).Contains a) (outsideStack : ¬(stack s).Contains a) :
    t.mem.cells a = s.mem.cells a := by
  rw [run.restored.memory, output_outside entry outsideOutput]
  exact stack_prefix_outside entry (by rw [saved_length]; decide) outsideStack

theorem effects_of_execution {s t : State} {trace : List Access} (run : Execution s t trace) :
    t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace ∧ t.mem.perm = s.mem.perm := by
  have oracle := congrArg State.oracleIdx run.restored.preserved.ambient
  have io := congrArg State.trace run.restored.preserved.ambient
  refine ⟨oracle, io, ?_⟩
  funext a
  rw [run.restored.memory, outputMemory, spilled, writeBytes_perm, writeBytes_perm]

end Discv5.ReqidOut.ARM64
