import Proofs.Discv5ShellReceiveARM64Windows

theorem ARM64.Windows.discv5_shell_receive.equal :
    Discv5.Baseline.Equal Discv5.ShellReceive.ARM64.Windows.requirements :=
  Discv5.ShellReceive.ARM64.Windows.equal
