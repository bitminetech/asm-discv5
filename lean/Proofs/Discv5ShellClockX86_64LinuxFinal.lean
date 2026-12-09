import Requirements.Discv5ShellClockX86_64Linux
import Proofs.Discv5ShellClockX86_64LinuxGrants

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem result_proof {g : Grants} {s t : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s c r t trace) : Result s t c.reply r := by
  have status := (completed_status entry c r run).1
  by_cases zero : Discv5.ShellNow.reference c.reply = 0#64
  · simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero] using status
  · by_cases full : r.reply.full
    · have out := completed_output entry c r run zero
      simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] using And.intro (by simpa [zero, full] using status) out
    · simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] using status

theorem saved_proof {g : Grants} {s t : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s c r t trace) : Saved s t := by
  have save := completed_saved entry c r run
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h <;> subst reg
  · exact save 0 (by decide)
  · exact save 1 (by decide)
  · exact save 2 (by decide)
  · exact save 3 (by decide)
  · exact save 4 (by decide)
  · exact save 5 (by decide)

theorem after_prefix_bound {g : Grants} {s child mid : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (r : RandomCompletion) {events : List Discv5.ShellNow.X86_64.Linux.Observation}
    (childDone : Discv5.ShellNow.X86_64.Linux.Finished c (childEntry s) child events)
    {front : List Observation} (segment : Replay r s.rip (continuation s) (output s) child front mid) :
    front.length ≤ 47 := by
  obtain ⟨t, trace, run⟩ := completed_exists entry c r
  have bound := completed_bound entry c r run
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    obtain ⟨same, _⟩ := called.1.unique childDone.1 called.2 childDone.2
    subst child
    rcases segment.compare after with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
    · have size := congrArg List.length eq
      simp only [List.length_append] at size
      simp only [Transcript.length] at bound
      omega
    · obtain ⟨rfl, _⟩ := tail.at_stop endPC
      simp only [List.append_nil] at eq
      rw [eq]
      simp only [Transcript.length] at bound
      omega

theorem public_status {g h : Grants} {s u t v : Cpu} {c d : ClockCompletion}
    {r q : RandomCompletion} {trace other : Transcript} (leftEntry : Entry g s) (rightEntry : Entry h u)
    (same : PublicEq s u c d r q) (left : Completed s c r t trace) (right : Completed u d q v other) :
    t.regs.rax = v.regs.rax := by
  obtain ⟨_, _, _, rfl, _, success⟩ := same
  have x := (completed_status leftEntry c r left).1
  have y := (completed_status rightEntry c q right).1
  by_cases full : r.reply.full
  · have other := success.mp full
    simp [full, other] at x y
    exact x.trans y.symm
  · have other : ¬q.reply.full := fun h => full (success.mpr h)
    simp [full, other] at x y
    exact x.trans y.symm

end Discv5.ShellClock.X86_64.Linux
