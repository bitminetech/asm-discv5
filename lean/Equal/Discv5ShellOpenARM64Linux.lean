import Proofs.Discv5ShellOpenARM64Linux

theorem ARM64.Linux.discv5_shell_open.equal :
    Discv5.Baseline.Equal Discv5.ShellOpen.ARM64.Linux.requirements :=
  Discv5.ShellOpen.ARM64.Linux.equal
