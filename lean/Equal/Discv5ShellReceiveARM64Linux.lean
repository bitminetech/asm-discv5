import Proofs.Discv5ShellReceiveARM64Linux

theorem ARM64.Linux.discv5_shell_receive.equal :
    Discv5.Baseline.Equal Discv5.ShellReceive.ARM64.Linux.requirements :=
  Discv5.ShellReceive.ARM64.Linux.equal
