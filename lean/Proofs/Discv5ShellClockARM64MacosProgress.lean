import Proofs.Discv5ShellClockARM64MacosUnique

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem child_extend {base api stop : Address} {clock : Discv5.ShellNow.ARM64.System.Completion}
    {s reached terminal : State} {events full : List Discv5.ShellNow.ARM64.System.Observation}
    (segment : ClockPrefix base api stop clock s events reached)
    (complete : Discv5.ShellNow.ARM64.System.Returned .macos base api stop clock s full terminal) :
    ∃ rest, full = events ++ rest ∧ Discv5.ShellNow.ARM64.System.Returned .macos base api stop clock reached rest terminal := by
  induction segment generalizing terminal full with
  | empty => exact ⟨_, rfl, complete⟩
  | instruction live inside normal inCode fetch tail ih =>
    cases complete with
    | done atStop => exact False.elim (inside atStop)
    | instruction _ _ _ _ fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      obtain ⟨rest, eq, result⟩ := ih tail'
      exact ⟨rest, by simp only [List.cons_append]; rw [eq], result⟩
    | boundary _ _ atAPI _ _ _ => exact False.elim (normal atAPI)
  | boundary live inside atAPI args link tail ih =>
    cases complete with
    | done atStop => exact False.elim (inside atStop)
    | instruction _ _ normal _ _ _ => exact False.elim (normal atAPI)
    | boundary _ _ _ _ _ tail' =>
      obtain ⟨rest, eq, result⟩ := ih tail'
      exact ⟨rest, by simp only [List.cons_append]; rw [eq], result⟩

theorem before_extend {clockAPI rngAPI : Address} {s reached : State} (entry : Entry clockAPI rngAPI s)
    (reply : RandomCompletion) {events : List Observation}
    (segment : Replay s.pc (continuation s) rngAPI (destination s) reply s events reached) :
    events.length ≤ 8 ∧ ∃ rest, Replay s.pc (continuation s) rngAPI (destination s) reply reached rest (childEntry s) := by
  have canonical := prepare entry reply
  rcases segment.compare entry canonical with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
  · have length := congrArg List.length eq
    simp [setupTrace, saveTrace] at length
    exact ⟨by omega, rest, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry (child_pc s)
    have bound : events.length ≤ 8 := by
      simp [setupTrace, saveTrace] at eq
      rw [eq]
      simp
    exact ⟨bound, [], .done _⟩

theorem after_extend (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s child reached : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {clockEvents : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) clockEvents child) {events : List Observation}
    (segment : Replay s.pc (continuation s) rngAPI (destination s) random child events reached) :
    events.length ≤ 19 ∧ ∃ terminal rest, Replay s.pc (continuation s) rngAPI (destination s) random reached rest terminal ∧ terminal.pc = continuation s := by
  have existsRun : ∃ terminal trace, Completed s clockAPI rngAPI clock random terminal trace ∧ trace.after.length ≤ 19 := by
    by_cases zero : Discv5.ShellNow.ARM64.System.result .macos clock.value = 0#64
    · obtain ⟨child, events, trace, called, abi, result, complete, status, pc, sp, restored, before, clockTrace, after, bound⟩ := clock_zero_run callee entry clock random zero
      refine ⟨_, trace, complete, ?_⟩
      rw [after]
      simp [zeroTrace]
    · obtain ⟨child, events, trace, called, abi, result, complete, status, pc, sp, restored, bound, afterBound, before, clockTrace, after⟩ := positive_run callee entry clock random zero
      exact ⟨_, trace, complete, afterBound⟩
  obtain ⟨actual, trace, complete, afterBound⟩ := existsRun
  cases complete with
  | returned before childPC called' after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry random) childPC (child_pc s)
    obtain ⟨rfl, _⟩ := called'.unique done
    simp only at afterBound
    rcases segment.compare entry after with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
    · have length := congrArg List.length eq
      simp only [List.length_append] at length
      exact ⟨by omega, _, rest, tail, endPC⟩
    · obtain ⟨rfl, rfl⟩ := tail.at_stop endPC
      have equalEvents := eq
      simp only [List.append_nil] at equalEvents
      rw [equalEvents]
      exact ⟨afterBound, _, [], .done _, endPC⟩
theorem child_progress (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s reached : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (segment : ClockPrefix (childBase s.pc) clockAPI (sitePC s.pc 8) clock (childEntry s) events reached) :
    events.length ≤ 19 ∧ ∃ terminal rest,
      Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock reached rest terminal := by
  obtain ⟨terminal, full, done, bound, _, _, _, _⟩ := checked_child_run callee entry clock
  obtain ⟨rest, equal, tail⟩ := child_extend segment done
  have length := congrArg List.length equal
  simp only [List.length_append] at length
  exact ⟨by omega, terminal, rest, tail⟩
end Discv5.ShellClock.ARM64.Macos
