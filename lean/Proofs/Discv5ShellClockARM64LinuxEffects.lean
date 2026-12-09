import Proofs.Discv5ShellClockARM64LinuxPeer

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem return_ambient (s : State) : ambient (returnState s) = ambient s := by rfl

theorem exit_ambient (s child : State) (random : RandomReply) :
    ambient (exitStart s child random) = ambient child := by
  by_cases full : random.full <;> simp only [exitStart, full, ite_true, ite_false] <;> rfl

theorem child_ambient (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) : ambient child = ambient s := by
  have actual := done
  rw [← child_pc s, ← child_link s] at actual
  have effect := (callee.effects clock (childEntry s) child events (checked_child_entry entry) actual).1
  have eq := congrArg ambient effect
  exact eq

theorem universal_ambient (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) :
    ambient t = ambient s := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, before, after, bound⟩ :=
      clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_ambient]
    change ambient child = ambient s
    exact child_ambient callee entry clock done
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, before, childTrace, after⟩ :=
      positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_ambient, exit_ambient]
    exact child_ambient callee entry clock done

end Discv5.ShellClock.ARM64.Linux
