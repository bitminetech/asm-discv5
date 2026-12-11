import Proofs.Discv5ShellClockX86_64WindowsUnique
import Proofs.Discv5ShellNowX86_64WindowsDecode

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem child_extend {api stop : Val} {clock : Completion} {s reached terminal : Cpu}
    {events full : List Discv5.ShellNow.X86_64.Windows.Observation}
    (segment : Discv5.ShellNow.X86_64.Windows.Replay api stop clock s events reached)
    (complete : Discv5.ShellNow.X86_64.Windows.Replay api stop clock s full terminal)
    (atStop : terminal.rip = stop) :
    ∃ rest, full = events ++ rest ∧ Discv5.ShellNow.X86_64.Windows.Replay api stop clock reached rest terminal := by
  induction segment generalizing terminal full with
  | done => exact ⟨_, rfl, complete⟩
  | instruction i live running outside fetched retired tail ih =>
    cases complete with
    | done => exact False.elim (running atStop)
    | instruction j _ _ _ fetched' retired' tail' =>
      have same := Discv5.ShellNow.X86_64.Windows.fetch_decode_unique _ _ _ fetched fetched'
      subst j
      have eq := retired.symm.trans retired'
      cases eq
      obtain ⟨rest, eq, result⟩ := ih tail' atStop
      exact ⟨rest, by simp only [List.cons_append]; rw [eq], result⟩
    | clock _ atAPI _ _ _ => exact False.elim (outside atAPI)
  | clock live atAPI running outputPtr tail ih =>
    cases complete with
    | done => exact False.elim (running atStop)
    | instruction _ _ _ outside _ _ _ => exact False.elim (outside atAPI)
    | clock _ _ _ _ tail' =>
      obtain ⟨rest, eq, result⟩ := ih tail' atStop
      exact ⟨rest, by simp only [List.cons_append]; rw [eq], result⟩

theorem before_extend {g : Grants} {clockAPI rngAPI : Val} {s reached : Cpu} (entry : Entry g clockAPI rngAPI s)
    (r : RandomCompletion) {events : List Observation}
    (segment : Replay r rngAPI s.rip (childBase s.rip) (output s) s events reached) :
    events.length ≤ 10 ∧ ∃ rest, Replay r rngAPI s.rip (childBase s.rip) (output s) reached rest (childEntry s) := by
  have canonical := prepare entry r
  rcases segment.compare entry canonical with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
  · have length := congrArg List.length eq
    simp [prologueTrace, List.length_append] at length
    exact ⟨by omega, rest, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop (child_pc s)
    simp [prologueTrace] at eq
    rw [eq]
    exact ⟨by simp, [], .done _⟩

theorem after_extend {g : Grants} {clockAPI rngAPI : Val} {s child reached : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {clockEvents : List Discv5.ShellNow.X86_64.Windows.Observation}
    (done : Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock (childEntry s) child clockEvents)
    {events : List Observation} (segment : Replay r rngAPI s.rip (continuation s) (output s) child events reached) :
    events.length ≤ 25 ∧ ∃ terminal rest, Replay r rngAPI s.rip (continuation s) (output s) reached rest terminal ∧
      terminal.rip = continuation s := by
  obtain ⟨terminal, trace, complete, _, _, _, _, _, _, afterBound, _⟩ := completed_exists entry clock r checked
  cases complete with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    obtain ⟨canonical, canonicalEvents, _, _, unique, _⟩ := child_checked entry clock checked
    obtain ⟨eq1, _⟩ := unique _ _ called
    obtain ⟨eq2, _⟩ := unique _ _ done
    have equal := eq1.trans eq2.symm
    subst equal
    rcases segment.compare entry after with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
    · have length := congrArg List.length eq
      simp only [List.length_append] at length
      exact ⟨by simp only at afterBound; omega, terminal, rest, tail, endPC⟩
    · obtain ⟨rfl, rfl⟩ := tail.at_stop endPC
      simp only [List.append_nil] at eq
      rw [eq]
      exact ⟨afterBound, _, [], .done _, endPC⟩

theorem child_progress {g : Grants} {clockAPI rngAPI : Val} {s reached : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {events : List Discv5.ShellNow.X86_64.Windows.Observation}
    (segment : Discv5.ShellNow.X86_64.Windows.Replay clockAPI
      (Discv5.ShellNow.X86_64.Windows.continuation (childEntry s)) clock (childEntry s) events reached) :
    events.length ≤ 11 ∧ ∃ terminal rest, Discv5.ShellNow.X86_64.Windows.Replay clockAPI
      (Discv5.ShellNow.X86_64.Windows.continuation (childEntry s)) clock reached rest terminal ∧
      terminal.rip = Discv5.ShellNow.X86_64.Windows.continuation (childEntry s) := by
  obtain ⟨terminal, full, done, bound, _, _⟩ := child_checked entry clock checked
  obtain ⟨rest, equal, tail⟩ := child_extend segment done.1 done.2
  have length := congrArg List.length equal
  simp only [List.length_append] at length
  exact ⟨by omega, terminal, rest, tail, done.2⟩

theorem completed_properties {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) :
    Result s t clock r ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) ∧
      (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(childFrame s.regs.rsp).Contains a →
        ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 46 ∧ trace.after.length ≤ 25 := by
  obtain ⟨terminal, actual, done, result, pc, sp, saved, memory, bound, afterBound, _⟩ := completed_exists entry clock r checked
  obtain ⟨rfl, rfl⟩ := run.unique entry checked done
  exact ⟨result, pc, sp, saved, memory, bound, afterBound⟩

theorem random_events {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) :
    (trace.before ++ trace.after).filterMap Observation.random = [expectedRandom s r] := by
  obtain ⟨terminal, actual, done, _, _, _, _, _, _, _, events⟩ := completed_exists entry clock r checked
  obtain ⟨_, rfl⟩ := run.unique entry checked done
  exact events

theorem termination {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements) :
    ∃ t trace, Completed s clockAPI rngAPI clock r t trace ∧ trace.length ≤ 46 ∧
    (∀ u other, Completed s clockAPI rngAPI clock r u other → t = u ∧ trace = other) ∧
    (∀ mid front, Replay r rngAPI s.rip (childBase s.rip) (output s) s front mid → front.length ≤ 10 ∧
      ∃ a rest, Replay r rngAPI s.rip (childBase s.rip) (output s) mid rest a ∧ a.rip = childBase s.rip) ∧
    (∀ a pre, Replay r rngAPI s.rip (childBase s.rip) (output s) s pre a → a.rip = childBase s.rip →
      (∀ mid front, Discv5.ShellNow.X86_64.Windows.Replay clockAPI
        (Discv5.ShellNow.X86_64.Windows.continuation a) clock a front mid → front.length ≤ 11 ∧
        ∃ last rest, Discv5.ShellNow.X86_64.Windows.Replay clockAPI
          (Discv5.ShellNow.X86_64.Windows.continuation a) clock mid rest last ∧
          last.rip = Discv5.ShellNow.X86_64.Windows.continuation a) ∧
      (∀ child events, Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock a child events →
        ∀ mid front, Replay r rngAPI s.rip (continuation s) (output s) child front mid → front.length ≤ 25 ∧
        ∃ last rest, Replay r rngAPI s.rip (continuation s) (output s) mid rest last ∧ last.rip = continuation s)) := by
  obtain ⟨t, trace, done, _, _, _, _, _, bound, _, _⟩ := completed_exists entry clock r checked
  refine ⟨t, trace, done, bound, ?_, ?_, ?_⟩
  · intro u other run
    exact done.unique entry checked run
  · intro mid front run
    obtain ⟨bound, rest, tail⟩ := before_extend entry r run
    exact ⟨bound, childEntry s, rest, tail, child_pc s⟩
  · intro a pre before pc
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    exact ⟨fun _ _ segment => child_progress entry clock checked segment,
      fun _ _ done _ _ segment => after_extend entry clock r checked done segment⟩

end Discv5.ShellClock.X86_64.Windows
