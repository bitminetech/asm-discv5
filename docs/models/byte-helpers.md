# Byte helpers

These models describe the loops, instruction encodings, and machine-state transitions used by the byte helpers.

## Source

- The comparison models its result and ordered reads using a byte-addressed memory. [Comparison loop](../../lean/Models/Discv5ByteEqual.lean)
- The load model accumulates bytes in a 64-bit register. [Big-endian load loop](../../lean/Models/Discv5LoadBE.lean)
- The ARM64 models use the pinned decoder and instruction semantics. [ARM64 model at `b0f729a`](https://github.com/google-deepmind/code-verification/blob/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA/Semantics.lean)
- The x86-64 models use the pinned instruction definitions and semantics. [x86lean at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917)
- The RISC-V proofs use Sail's pinned U-mode fetch, decoder, instruction handlers, address translation, and ordinary memory accesses. [Sail RISC-V at `51c635c`](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f), [Lean Sail at `0794631`](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9)
- The scalar Sail platform adapter comes from the pinned asm-crypto revision. [Platform adapter at `805362c`](https://github.com/bitminetech/asm-crypto/blob/805362cc169adc1630fd5b50b15c78855c2fe3c5/lean/Models/SailPlatform/LeanRV64D/RiscvExtras.lean)
- The RISC-V image data records the exact encodings after linking. [Compare](../../lean/Models/Discv5ByteEqualImage.lean), [load](../../lean/Models/Discv5LoadBEImage.lean), [store](../../lean/Models/Discv5StoreBEImage.lean)

## Assumptions

- The caller provides the accessible extents and concurrency guarantees stated for the helpers. [Function requirements](../reference/enr.md#function-discv5_equal)
- The pinned ISA semantics describe the instructions available to the target CPU. The Lean kernel checks the supporting theorems.
- Linux, Windows, and macOS use the local AAPCS64 core entry on ARM64. The caller establishes the stack alignment, executable continuation, access grants, and stable borrowed input or exclusive output until return. The caller prepares its arguments and schedules invocation from public information.
- The executable loader maps each checked ARM64 instruction at its linked symbol address plus the image slide and its byte offset. CI checks that load fixups leave the verified instruction ranges intact. The deployment keeps the mapped code executable and immutable while calls are in flight.
- The ARM64 timing claims use architectural instruction and data-address traces. Hardware, memory, and scheduling must conform to the specified public cost model for any deployment that relies on physical timing. The deployment owns this assumption for its CPU and memory profile.
- Linux, Windows, and macOS use the local SysV AMD64 core entry on x86-64, with the clear direction flag and canonical 48-bit address profile of the pinned model. The caller provides a readable, stable eight-byte return slot. For a write helper the output extent is separate from the slot and the instruction image.
- The x86-64 model has total byte-addressed memory. The loader and caller establish executable mappings, data and stack permissions, and their lifetime. The x86-64 timing claims use public instruction and data-address traces under the deployment's public cost model.
- Linux uses the local RISC-V core entry in U-mode with compressed instructions enabled, a four-byte-aligned symbol, and no pointer masking or landing-pad checks. The OS maintains ordinary RAM grants, stable page translations and applicable physical memory permissions throughout the call. The copy and store proofs show that their writes and permitted peer writes leave page-table metadata unchanged and bind each access to its granted physical address. The comparison's final fetch needs 36 executable bytes from entry. Its 34-byte image fixes every instruction and Lean proves that the last two fetch bytes have no effect on the return. The deployment must substantiate its public cost model for any physical timing claim. [Linux RAM model](../../lean/Models/RISCV64LinuxRAM.lean) · [Mapping metadata frame](../../lean/Models/RISCV64RAMFrame.lean)
- The image check trusts LLVM's archive, symbol, section, and relocation extraction. It compares the modeled byte ranges in the library archive, vector runner, and conformance node for each target and records their SHA-256 hashes. The x86-64 call-site check also trusts LLVM's instruction boundaries and rejects indirect branch targets.
- The receipt records the native text symbol. Exported Mach-O entries use their registered underscore-prefixed spelling in the archive and both linked binaries.
- The direct-call check ties the call site to the verified callee symbol in the same archive, vector runner, and conformance node. It applies the supported ARM64 COFF and x86-64 COFF and Mach-O call relocations. RISC-V branch relocations and supported link relaxation from an archive AUIPC/JALR pair to a JAL are checked against the declared symbol and both linked images.
- For registered read-only data in the text section, the image check decodes the ARM64 ADR, x86-64 RIP-relative LEA, or RISC-V AUIPC/ADDI that addresses the slice. It checks applicable archive relocations, compares the bytes exported by the pinned Lean requirements, and verifies that linked load fixups leave the slice intact. The deployment keeps these bytes readable and stable throughout each call. [Artifact checker](../../tests/runner/check_byte_helper_images.py)

CI tests the Lean references and checks registered `equal` proofs against the expected revision selected through `DISCV5_EXPECTED_COMMIT`. It checks the theorem type, audits the axioms, replays the proof in a fresh kernel, and binds the pinned image to the archive and both linked binaries on every supported OS. [Claim registry](../../lean/equal-claims.json)
