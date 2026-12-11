import Proofs.Discv5ShellReceiveRISCV64Linux

theorem RISCV64.Linux.discv5_shell_receive.equal :
    Discv5.Baseline.Equal Discv5.ShellReceive.RISCV64.Linux.requirements :=
  Discv5.ShellReceive.RISCV64.Linux.equal
