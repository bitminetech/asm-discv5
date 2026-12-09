import Requirements.Discv5ShellNowARM64Windows
import Proofs.Discv5ShellNowARM64System

theorem ARM64.Windows.discv5_shell_now.equal :
    Discv5.Baseline.Equal Discv5.ShellNow.ARM64.Windows.requirements :=
  Discv5.ShellNow.ARM64.System.prove .windows
