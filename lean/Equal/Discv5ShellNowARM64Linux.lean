import Proofs.Discv5ShellNowARM64Linux

theorem ARM64.Linux.discv5_shell_now.equal :
    Discv5.Baseline.Equal Discv5.ShellNow.ARM64.Linux.requirements :=
  Discv5.ShellNow.ARM64.Linux.prove
