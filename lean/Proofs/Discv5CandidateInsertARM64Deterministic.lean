import Proofs.Discv5CandidateInsertARM64Run

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem Replay.trace_prefix {base stop : Address} {s t u : State} {canonical actual : List Access}
    (complete : Replay base stop s canonical t) (returned : t.pc = stop)
    (other : Replay base stop s actual u) :
    ∃ suffix, canonical = actual ++ suffix ∧ Replay base stop u suffix t := by
  induction other generalizing canonical with
  | done => exact ⟨canonical, rfl, complete⟩
  | @next before endState instruction tail _ notDone fetched rest ih =>
    cases complete with
    | done => exact False.elim (notDone returned)
    | next _ _ expected remaining =>
      have same := Option.some.inj (fetched.symm.trans expected)
      cases same
      obtain ⟨suffix, shape, run⟩ := ih remaining
      exact ⟨suffix, congrArg (List.cons _) shape, run⟩

theorem Replay.unique_completed {base stop : Address} {s t u : State} {canonical actual : List Access}
    (complete : Replay base stop s canonical t) (hComplete : t.pc = stop)
    (other : Replay base stop s actual u) (hOther : u.pc = stop) : t = u ∧ canonical = actual := by
  obtain ⟨suffix, trace, rest⟩ := complete.trace_prefix hComplete other
  cases rest with
  | done => exact ⟨rfl, by simpa using trace⟩
  | next _ inside _ _ => exact False.elim (inside hOther)

theorem Execution.completed {s t : State} {trace : List Access} (run : Execution s t trace) : Completed s t trace :=
  ⟨run.native, run.abi.1, run.abi.2.2.1⟩

theorem Execution.outside {s t : State} {trace : List Access} (run : Execution s t trace) : OutsideWrites s t := by
  intro p unchanged
  exact run.frame.outside p (fun hit => unchanged (Or.inl hit)) (fun hit => unchanged (Or.inr hit))

theorem checked_execution {initial t : State} {trace : List Access}
    (equal : Discv5.Requirements.ByteEqual.ARM64.Expected) (find : CheckedFind)
    (closer : Discv5.Requirements.Closer.ARM64.Expected) (copy : CheckedCopy)
    (entry : Entry initial) (actual : Completed initial t trace) : Execution initial t trace := by
  obtain ⟨u, canonical, run⟩ := execute equal find closer copy entry
  obtain ⟨rfl, rfl⟩ := run.native.unique_completed run.abi.1 actual.1 actual.2.1
  exact run

theorem verified_termination {initial : State}
    (equal : Discv5.Requirements.ByteEqual.ARM64.Expected) (find : CheckedFind)
    (closer : Discv5.Requirements.Closer.ARM64.Expected) (copy : CheckedCopy) (entry : Entry initial) :
    ∃ t trace, Completed initial t trace ∧ trace.length ≤ retirementBudget ∧
      StepsUntil (program initial.pc) (fun current => current.pc = returnPC initial) initial t ∧
      (∀ u path, Replay initial.pc (returnPC initial) initial path u → path.length ≤ trace.length) ∧
      (∀ u events, Completed initial u events → u = t ∧ events = trace) := by
  obtain ⟨t, trace, run⟩ := execute equal find closer copy entry
  refine ⟨t, trace, run.completed, run.bound, run.native.native, ?_, ?_⟩
  · intro u path walked
    obtain ⟨tail, shape, _⟩ := run.native.trace_prefix run.abi.1 walked
    rw [shape, List.length_append]
    omega
  · intro u events walked
    exact walked.1.unique_completed walked.2.1 run.native run.abi.1

end Discv5.CandidateInsert.ARM64
