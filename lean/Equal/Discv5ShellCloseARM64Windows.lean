import Proofs.Discv5ShellCloseARM64Windows

theorem ARM64.Windows.discv5_shell_close.equal :
    Discv5.Baseline.Equal Discv5.ShellClose.ARM64.Windows.requirements :=
  Discv5.ShellClose.ARM64.Windows.prove
