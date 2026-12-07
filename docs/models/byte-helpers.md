# Byte helpers

These models describe the loops, instruction encodings, and machine-state transitions used by the byte helpers.

## Source

- The comparison models its result and ordered reads using a byte-addressed memory. [Comparison loop](../../lean/Models/Discv5ByteEqual.lean)
- The load model accumulates bytes in a 64-bit register. [Big-endian load loop](../../lean/Models/Discv5LoadBE.lean)
- The ARM64 models use the pinned decoder and instruction semantics. [ARM64 model at `b0f729a`](https://github.com/google-deepmind/code-verification/blob/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA/Semantics.lean)
- The x86-64 comparison and store models use the pinned instruction definitions and semantics. [x86lean at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917)
- The RISC-V image data records the exact encodings after linking. [Compare](../../lean/Models/Discv5ByteEqualImage.lean), [load](../../lean/Models/Discv5LoadBEImage.lean), [store](../../lean/Models/Discv5StoreBEImage.lean)

## Assumptions

- The caller provides the accessible extents and concurrency guarantees stated for the helpers. [Function requirements](../reference/enr.md#function-discv5_equal)
- The pinned ISA semantics describe the instructions available to the target CPU. The Lean kernel checks the supporting theorems.
- The linked-image check trusts LLVM's symbol and section extraction. It compares the modeled byte ranges in the vector runner and the conformance node for each target and records the binary SHA-256.

CI tests the Lean references, audits the supporting theorems, and replays them in a fresh kernel. The table's `equal` column requires a complete baseline proof and a pinned expected statement.
