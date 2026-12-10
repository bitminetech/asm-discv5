import Proofs.Discv5ShellClockX86_64Windows
import Equal.Discv5ShellNowX86_64Windows

namespace X86_64.Windows.discv5_shell_clock
open Discv5.Baseline Discv5.ShellClock.X86_64.Windows

theorem equal : Equal requirements := prove X86_64.Windows.discv5_shell_now.equal
end X86_64.Windows.discv5_shell_clock
