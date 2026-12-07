# Byte helpers

These models describe the loops, instruction encodings, and machine-state transitions used by the byte helpers.

## Source

- The comparison models its result and ordered reads using a byte-addressed memory. [Comparison loop](../../lean/Models/Discv5ByteEqual.lean)
- The load model accumulates bytes in a 64-bit register. [Big-endian load loop](../../lean/Models/Discv5LoadBE.lean)
- The ARM64 models use the pinned decoder and instruction semantics. [ARM64 model at `b0f729a`](https://github.com/google-deepmind/code-verification/blob/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA/Semantics.lean)
- The x86-64 models use the pinned instruction definitions and semantics. [x86lean at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917)
- The RISC-V load model uses Sail's pinned decoder and scalar instruction definitions. [Sail RISC-V at `51c635c`](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f), [Lean Sail at `0794631`](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9)
- The scalar Sail platform adapter comes from the pinned asm-crypto revision. [Platform adapter at `805362c`](https://github.com/bitminetech/asm-crypto/blob/805362cc169adc1630fd5b50b15c78855c2fe3c5/lean/Models/SailPlatform/LeanRV64D/RiscvExtras.lean)
- The RISC-V image data records the exact encodings after linking. [Compare](../../lean/Models/Discv5ByteEqualImage.lean), [load](../../lean/Models/Discv5LoadBEImage.lean), [store](../../lean/Models/Discv5StoreBEImage.lean)

## Assumptions

- The caller provides the accessible extents and concurrency guarantees stated for the helpers. [Function requirements](../reference/enr.md#function-discv5_equal)
- The pinned ISA semantics describe the instructions available to the target CPU. The Lean kernel checks the supporting theorems.
- The x86-64 replay assumes that the linked bytes are resident and that the branch and return addresses are canonical. Its memory model is total.
- The RISC-V decoder checks the sequential machine-mode profile with compressed instructions enabled and landing-pad checks disabled.
- The image check trusts LLVM's archive, symbol, section, and relocation extraction. It compares the modeled byte ranges in the library archive, vector runner, and conformance node for each target and records their SHA-256 hashes. RISC-V archive comparisons apply the local branch relocations.

CI tests the Lean references, audits the supporting theorems, and replays them in a fresh kernel. The table's `equal` column requires a complete baseline proof and a pinned expected statement.
