import Proofs.Discv5ShellNowX86_64LinuxConcurrency

open Discv5.ShellNow.X86_64.Linux

theorem X86_64.Linux.discv5_shell_now.equal :
    Discv5.Baseline.Equal Discv5.ShellNow.X86_64.Linux.requirements :=
  ⟨reference_proof, abi_proof, memory_proof, termination_proof, concurrency_proof,
    publicTrace_proof, disclosure_proof, timing_proof, effects_proof⟩
