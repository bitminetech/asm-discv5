import Proofs.Discv5ShellClockRISCV64LinuxCompose
import Proofs.Discv5ShellClockRISCV64LinuxDeterminism
import Equal.Discv5ShellNowLinuxRISCV64

namespace Discv5.ShellClock.RISCV64.Linux

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

theorem native_correct {p : Placement} {s : Machine} (e : Entry p s)
    (clock : ClockCompletion) (random : RandomReply) :
    ∃ t trace, Finished p clock random s t trace ∧ trace.length ≤ 49 ∧
      (∀ u other, Finished p clock random s u other → t = u ∧ trace = other) ∧
      Kept s t ∧ Restored s t ∧ FramePreserved p s s t ∧
      (match reference clock.reply random with
      | .ok tick => t.regs.get? .x10 = some 0#64 ∧ outputRead p t (destination s) tick
      | .error status => t.regs.get? .x10 = some status) := by
  obtain ⟨t, trace, finished, bounded, _, kept, restored, frameSame, _, output, status⟩ :=
    run_composed RISCV64.Linux.discv5_shell_now.equal e clock random
  refine ⟨t, trace, finished, bounded, fun _ _ run => finished_unique finished run,
    kept, restored, frameSame, ?_⟩
  cases spec : reference clock.reply random with
  | ok tick =>
    refine ⟨?_, output tick spec⟩
    rw [status]
    unfold reference at spec
    dsimp only at spec
    split at spec
    · contradiction
    · rename_i time
      split at spec
      · rename_i full
        exact congrArg some (if_pos ⟨time, full⟩)
      · contradiction
  | error errorStatus =>
    rw [status]
    unfold reference at spec
    dsimp only at spec
    split at spec
    · rename_i sentinel
      cases spec
      apply congrArg some
      exact if_neg (fun h => h.1 sentinel)
    · split at spec
      · contradiction
      · rename_i short
        cases spec
        apply congrArg some
        exact if_neg (fun h => short h.2)

end Discv5.ShellClock.RISCV64.Linux
