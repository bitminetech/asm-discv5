import Proofs.Discv5ShellCloseARM64Linux

theorem ARM64.Linux.discv5_shell_close.equal :
    Discv5.Baseline.Equal Discv5.ShellClose.ARM64.Linux.requirements :=
  Discv5.ShellClose.ARM64.Linux.prove
