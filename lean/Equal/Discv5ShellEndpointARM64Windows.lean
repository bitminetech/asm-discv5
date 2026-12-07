import Requirements.Discv5ShellEndpointARM64Windows
import Proofs.Discv5ShellEndpointARM64

theorem ARM64.Windows.discv5_shell_endpoint.equal :
    Discv5.Baseline.Equal Discv5.ShellEndpoint.ARM64.Windows.requirements :=
  Discv5.ShellEndpoint.ARM64.prove .windows
