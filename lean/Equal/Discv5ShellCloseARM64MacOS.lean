import Proofs.Discv5ShellCloseARM64MacOS

theorem ARM64.MacOS.discv5_shell_close.equal :
    Discv5.Baseline.Equal Discv5.ShellClose.ARM64.MacOS.requirements :=
  Discv5.ShellClose.ARM64.MacOS.prove
