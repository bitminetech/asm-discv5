import Requirements.Discv5ShellClockARM64Macos
import Proofs.Discv5ShellClockARM64Macos
import Equal.Discv5ShellNowARM64MacOS

namespace ARM64.MacOS.discv5_shell_clock
open Discv5.Baseline Discv5.ShellClock.ARM64.Macos

theorem equal : Equal requirements := prove ARM64.MacOS.discv5_shell_now.equal
end ARM64.MacOS.discv5_shell_clock
