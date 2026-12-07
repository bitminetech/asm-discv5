import Requirements.Discv5ShellEndpointARM64Linux
import Proofs.Discv5ShellEndpointARM64

theorem ARM64.Linux.discv5_shell_endpoint.equal :
    Discv5.Baseline.Equal Discv5.ShellEndpoint.ARM64.Linux.requirements :=
  Discv5.ShellEndpoint.ARM64.prove .linux
