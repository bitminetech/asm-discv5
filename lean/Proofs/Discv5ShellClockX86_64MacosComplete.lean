import Proofs.Discv5ShellClockX86_64MacosUnique
import Proofs.Discv5ShellClockX86_64MacosZero
namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants Completion)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem completed_exists {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (clock : Completion) (r : RandomCompletion)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements) :
    ∃ t trace, Completed s clockAPI rngAPI clock r t trace ∧ Result s t clock r ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) ∧
      (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(childFrame s.regs.rsp).Contains a →
        ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 45 ∧ trace.after.length ≤ 26 ∧
      (trace.before ++ trace.after).filterMap Observation.random = (if clockResult clock = 0 then [] else [expectedRandom s r]) := by
  by_cases zero : clockResult clock = 0#64
  · obtain ⟨t, trace, done, status, sp, saved, mem, bound, after, events⟩ := zero_result entry clock r checked zero
    refine ⟨t, trace, done, ?_, (by cases done with | returned _ _ _ _ pc => exact pc), sp, saved, ?_, bound, after, ?_⟩
    · constructor
      · simpa [zero] using status
      · intro nz; exact (nz zero).elim
    · intro a hf hc _; exact mem a hc hf
    · simpa [zero] using events
  · obtain ⟨t, trace, done, result, pc, sp, saved, mem, bound, after, events⟩ := positive_exists entry clock r checked zero
    exact ⟨t, trace, done, result, pc, sp, saved, mem, bound, after, by simpa [zero] using events⟩
end Discv5.ShellClock.X86_64.Macos
