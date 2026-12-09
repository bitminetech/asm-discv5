import Requirements.Discv5ShellClockARM64Windows
import Proofs.Discv5ShellClockARM64Windows
import Equal.Discv5ShellNowARM64Windows

namespace ARM64.Windows.discv5_shell_clock
open Discv5.Baseline Discv5.ShellClock.ARM64.Windows

theorem equal : Equal requirements := prove ARM64.Windows.discv5_shell_now.equal
end ARM64.Windows.discv5_shell_clock
