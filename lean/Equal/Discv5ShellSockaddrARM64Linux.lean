import Proofs.Discv5ShellSockaddrARM64Authority

theorem ARM64.Linux.discv5_shell_sockaddr.equal :
    Discv5.Baseline.Equal Discv5.ShellSockaddr.ARM64.Linux.requirements :=
  Discv5.ShellSockaddr.ARM64.Linux.prove
