import Proofs.Discv5ShellClockARM64LinuxEffects

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem before_extend {s reached : State} (entry : Entry s) (reply : RandomReply)
    {events : List Observation} (segment : Replay s.pc (continuation s) reply s events reached) :
    ∃ rest, Replay s.pc (continuation s) reply reached rest (childEntry s) := by
  have canonical := prepare entry reply
  rcases segment.compare canonical with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
  · exact ⟨rest, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry (child_pc s)
    exact ⟨[], .done _⟩

theorem child_extend {base stop : Address} {clock : Discv5.ShellNow.ARM64.Linux.Completion}
    {s reached terminal : State} {events full : List Discv5.ShellNow.ARM64.Linux.Observation}
    (segment : Discv5.ShellNow.ARM64.Linux.Prefix base stop clock s events reached)
    (complete : Discv5.ShellNow.ARM64.Linux.Returned base stop clock s full terminal) :
    ∃ rest, full = events ++ rest ∧ Discv5.ShellNow.ARM64.Linux.Returned base stop clock reached rest terminal := by
  induction segment generalizing terminal full with
  | empty => exact ⟨_, rfl, complete⟩
  | next live inside fetch tail ih =>
    cases complete with
    | done atStop => exact False.elim (inside atStop)
    | next live' inside' fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      obtain ⟨rest, eq, result⟩ := ih tail'
      exact ⟨rest, by simp only [List.cons_append]; rw [eq], result⟩

theorem after_extend (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s child reached : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {clockEvents : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) clockEvents child) {events : List Observation}
    (segment : Replay s.pc (continuation s) random child events reached) :
    ∃ terminal rest, Replay s.pc (continuation s) random reached rest terminal ∧ terminal.pc = continuation s := by
  obtain ⟨terminal, trace, complete, bound, unique⟩ := termination callee entry clock random
  cases complete with
  | returned before pc link called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry random) pc (child_pc s)
    obtain ⟨rfl, _⟩ := called.unique done
    rcases segment.compare after with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
    · exact ⟨terminal, rest, tail, endPC⟩
    · obtain ⟨rfl, rfl⟩ := tail.at_stop endPC
      exact ⟨_, [], .done _, endPC⟩

end Discv5.ShellClock.ARM64.Linux
