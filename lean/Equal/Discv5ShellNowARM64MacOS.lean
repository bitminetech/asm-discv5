import Requirements.Discv5ShellNowARM64MacOS
import Proofs.Discv5ShellNowARM64System

theorem ARM64.MacOS.discv5_shell_now.equal :
    Discv5.Baseline.Equal Discv5.ShellNow.ARM64.MacOS.requirements :=
  Discv5.ShellNow.ARM64.System.prove .macos
