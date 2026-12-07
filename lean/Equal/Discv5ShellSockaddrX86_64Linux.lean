import Proofs.Discv5ShellSockaddrX86_64Authority
import Requirements.Discv5ShellSockaddrX86_64Linux

theorem X86_64.Linux.discv5_shell_sockaddr.equal :
    Discv5.Baseline.Equal Discv5.ShellSockaddr.X86_64.Linux.requirements :=
  Discv5.ShellSockaddr.X86_64.prove .linux
