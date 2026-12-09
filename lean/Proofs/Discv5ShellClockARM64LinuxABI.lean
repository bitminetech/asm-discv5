import Proofs.Discv5ShellClockARM64LinuxFrame

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem universal_restored (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) :
    t.pc = continuation s ∧ t.sp = s.sp ∧ Restored s t := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, before, after, bound⟩ :=
      clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    exact ⟨pc, sp, restored⟩
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, before, childTrace, after⟩ :=
      positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    exact ⟨pc, sp, restored⟩

theorem exit_vregs (s child : State) (random : RandomReply) :
    (exitStart s child random).vregs = child.vregs := by
  by_cases full : random.full <;> simp only [exitStart, full, ite_true, ite_false] <;> rfl

theorem child_vregs (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) : child.vregs = s.vregs := by
  have actual : Discv5.ShellNow.ARM64.Linux.Returned (childEntry s).pc
      (Discv5.ShellNow.ARM64.Linux.continuation (childEntry s)) clock (childEntry s) events child := by
    simpa only [child_pc, Discv5.ShellNow.ARM64.Linux.continuation, child_link] using done
  have effect := (callee.effects clock (childEntry s) child events (checked_child_entry entry) actual).1
  have equality := congrArg State.vregs effect
  exact equality

theorem universal_vregs (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) :
    t.vregs = s.vregs := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, before, after, bound⟩ :=
      clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_vregs]
    change child.vregs = s.vregs
    exact child_vregs callee entry clock done
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, before, childTrace, after⟩ :=
      positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_vregs, exit_vregs]
    exact child_vregs callee entry clock done

theorem extra_child {s child : State} (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    ExtraSaved s child := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    first | exact (abi.2.2.2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rfl)

theorem extra_return (current : State) : ExtraSaved current (returnState current) := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact return_other_register current _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extra_exit (s child : State) (random : RandomReply) : ExtraSaved child (exitStart s child random) := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    by_cases full : random.full <;> simp only [exitStart, full, ite_true, ite_false] <;> rfl

theorem universal_extra (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) : ExtraSaved s t := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, before, after, bound⟩ :=
      clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    intro r hr
    have h := extra_return (child.setPC (sitePC s.pc 18)) r hr
    change (returnState (child.setPC (sitePC s.pc 18))).regs.read r = child.regs.read r at h
    exact h.trans (extra_child abi r hr)
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, before, childTrace, after⟩ :=
      positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    intro r hr
    exact (extra_return _ r hr).trans ((extra_exit s child random r hr).trans (extra_child abi r hr))

end Discv5.ShellClock.ARM64.Linux
