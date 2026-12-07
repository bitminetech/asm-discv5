import Proofs.Discv5ShellSockaddrX86_64Authority
import Requirements.Discv5ShellSockaddrX86_64Windows

theorem X86_64.Windows.discv5_shell_sockaddr.equal :
    Discv5.Baseline.Equal Discv5.ShellSockaddr.X86_64.Windows.requirements :=
  Discv5.ShellSockaddr.X86_64.prove .windows
