import Proofs.Discv5ShellEndpointX86_64Authority
import Requirements.Discv5ShellEndpointX86_64Linux

theorem X86_64.Linux.discv5_shell_endpoint.equal :
    Discv5.Baseline.Equal Discv5.ShellEndpoint.X86_64.Linux.requirements :=
  Discv5.ShellEndpoint.X86_64.prove .linux
