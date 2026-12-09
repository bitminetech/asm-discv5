import Proofs.Discv5ShellNowX86_64MacOS

open Discv5.ShellNow.X86_64.MacOS

theorem X86_64.MacOS.discv5_shell_now.equal :
    Discv5.Baseline.Equal Discv5.ShellNow.X86_64.MacOS.requirements :=
  ⟨reference_proof, abi_proof, memory_proof, termination_proof, concurrency_proof,
    publicTrace_proof, disclosure_proof, timing_proof, effects_proof⟩
