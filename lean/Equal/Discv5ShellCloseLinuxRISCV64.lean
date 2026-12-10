import Proofs.Discv5ShellCloseLinuxRISCV64

theorem RISCV64.Linux.discv5_shell_close.equal :
    Discv5.Baseline.Equal Discv5.ShellClose.LinuxRISCV64.requirements :=
  Discv5.ShellClose.LinuxRISCV64.prove
