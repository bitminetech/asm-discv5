import Requirements.Discv5ShellEndpointARM64MacOS
import Proofs.Discv5ShellEndpointARM64

theorem ARM64.MacOS.discv5_shell_endpoint.equal :
    Discv5.Baseline.Equal Discv5.ShellEndpoint.ARM64.MacOS.requirements :=
  Discv5.ShellEndpoint.ARM64.prove .macos
