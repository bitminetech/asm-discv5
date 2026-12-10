import Proofs.Discv5ShellSendX86_64Linux

theorem X86_64.Linux.discv5_shell_send.equal :
    Discv5.Baseline.Equal Discv5.ShellSend.X86_64.Linux.requirements :=
  Discv5.ShellSend.X86_64.Linux.prove
