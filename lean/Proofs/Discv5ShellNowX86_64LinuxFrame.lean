import Proofs.Discv5ShellNowX86_64LinuxDeterminism

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

theorem clock_frame {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Frame s (clocked c s) := by
  intro a outside
  have arguments := ready_arguments s entry.live
  have memory := (preparation_state s entry.live).2.2.2.2.2.2.2.2.2
  change (c.writeMemory (ready s).regs.rsi (ready s).mem).read a = s.mem.read a
  rw [arguments.2.2, memory]
  exact writeClockFrame entry s.mem c a outside

theorem final_frame {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Frame s (finalState c s) := by
  cases c with
  | sample sample saved =>
    intro a outside
    change (successReturned sample saved s).mem.read a = _
    rw [(success_returned entry sample saved).2.2.2.2]
    exact clock_frame entry _ a outside
  | error errno positive bounded writes saved =>
    intro a outside
    change (returned (.error errno positive bounded writes saved) s).mem.read a = _
    rw [(error_returned entry (.error errno positive bounded writes saved)
      (errorNonzero errno positive bounded)).2.2.2.2]
    exact clock_frame entry _ a outside

end Discv5.ShellNow.X86_64.Linux
