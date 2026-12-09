import Proofs.Discv5ShellClockARM64LinuxABI

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem before_prefix_bound {s t : State} (entry : Entry s) (reply : RandomReply)
    {events : List Observation} (run : Replay s.pc (continuation s) reply s events t) : events.length ≤ 8 := by
  have canonical := prepare entry reply
  rcases run.compare canonical with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · have length := congrArg List.length equal
    simp [setupTrace, saveTrace] at length
    omega
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry (child_pc s)
    simp [setupTrace, saveTrace] at equal
    rw [equal]
    simp

theorem exact_random_events (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (reply : RandomReply) {trace : Transcript} (run : Completed s clock reply t trace) :
    (trace.before ++ trace.after).filterMap Observation.random =
      if Discv5.ShellNow.reference clock.reply = 0#64 then [] else [expectedRandom s reply] := by
  rw [trace_all callee entry clock reply run]
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · simp [canonicalTrace, zero, prefixTrace, setupTrace, saveTrace, exitTrace]
  · by_cases full : reply.full <;>
      simp [canonicalTrace, zero, prefixTrace, setupTrace, saveTrace, randomTrace, statusTrace,
        returnTrace, expectedRandom, full]

end Discv5.ShellClock.ARM64.Linux
