import Proofs.Discv5ShellEndpointX86_64Authority
import Requirements.Discv5ShellEndpointX86_64MacOS

theorem X86_64.MacOS.discv5_shell_endpoint.equal :
    Discv5.Baseline.Equal Discv5.ShellEndpoint.X86_64.MacOS.requirements :=
  Discv5.ShellEndpoint.X86_64.prove .macos
