import Requirements.Discv5ShellClockX86_64Macos
import Proofs.Discv5ShellClockX86_64Macos
import Equal.Discv5ShellNowX86_64MacOS

namespace X86_64.MacOS.discv5_shell_clock
open Discv5.Baseline Discv5.ShellClock.X86_64.Macos

theorem equal : Equal requirements := prove X86_64.MacOS.discv5_shell_now.equal
end X86_64.MacOS.discv5_shell_clock
