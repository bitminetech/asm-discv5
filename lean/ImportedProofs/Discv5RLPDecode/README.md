# DiscV5 imported RLP decoder

The claim covers the internal callable `rlp_decode` reached by `discv5_enr_decode` and `discv5_handle_message`. Both calls branch directly to the first checked byte. The decoder is a leaf and has no native adapter, allocation, callback, system call, pending work or dispatch decision.

## Contract

Caller must:

- Provide separated code, stack and argument loans with independently valid extents and the target's alignment, return linkage and register assignments. The caller sets the output capacity word to the accessible extent.
- Provide a valid ByteList descriptor. ENR passes a nonempty byte slice of at most 300 bytes at its original admissible offset and a 9624-byte output region. The message handler copies the nonempty plaintext after the type byte to offset 24 of a 1304-byte region and passes a 40984-byte output region. Its input length is at most 1279. The proofs permit arbitrary values in the supplied slice and arbitrary unused bytes of both allocations.
- Keep the input, output and instruction loans alive through the return. Other execution may change bytes outside those loans, under the stated target memory and translation profile. On Linux RV64 the task runs in Sail User mode, uses ordinary backed RAM, and requires immutable translation metadata and exclusive writable backing for observed output bytes.

Function does:

- Return the reference status. On success, publish a well-formed preorder Items table, including the canonical indices and offsets, and an item matching the pinned EthLib decoder. The site capacities rule out BUFFER_TOO_SMALL.
- Preserve code and input, and return with the target's required ABI state. Bound retirement count by `2048 * (1 + bytes.size)`. ARM64 and RV64 use zero stack bytes. x86-64 uses the 8-byte caller link and 48 bytes of callee stack space.
- Expose a trace determined by the invocation's public inputs, including the complete supplied RLP byte slice, its lengths and addresses, and the placement. RV64 reconstructs actual Sail fetch spans from the linked instruction bytes and exposed stack pointer. The x86-64 theorem includes the segment bases, SIMD and MMX state and MXCSR. ARM64 includes the platform register x18 and all vector registers. RV64 preserves gp, tp, the integer callee-save set, link and system registers, including non-integer ABI state outside the integer register file.

Function never:

- Read uninitialized output records, input padding or caller scratch. The output capacity word is readable at entry. Records are read only after their bytes were written during this invocation.
- Publish a successful output on error. A failed call can leave temporary records in its output loan and the caller discards the table. It preserves the output size word and underlying caller state. No effects survive beyond the synchronous return.

The caller must establish the premises and treat the RLP byte slice as public at this boundary. The caller proofs own the full operations and application-level confidentiality obligations.

## Claim registration

| Targets | Proof ID | Theorem and checked expected statement |
| --- | --- | --- |
| Linux, Windows and macOS ARM64 | equal | `Discv5.RLPDecode.arm64Supplier`, [shared baseline](Expected.lean) instantiated at `Rlp.ARM64.target` |
| Linux, Windows and macOS x86-64 | equal | `Discv5.RLPDecode.X86.equal`, [ABI target](X86Expected.lean) and [shared baseline](Expected.lean) |
| Linux RV64 | equal | `Discv5.RLPDecode.RISCV64User.rlp_decode_equal`, [User callable baseline](RISCV64Expected.lean) |

The Windows internal x86-64 call uses the two-argument scalar core ABI (RDI and RSI). The call sites are local assembly transfers. The proofs require the native model's entry alignment, linkage and executable bytes.

## Inputs and checks

- Supplier `asm-rlp` commit `9ce1f14875ff9ec3f92aac6b10294ab85a12ef33`. Its native assembly and Lean decoder source closure are unchanged in `1f32548ed90869803b49f495be5be0d67908f397`. The imported named proofs are `Rlp.ARM64.rlp_decode.equal`, `Rlp.X86_64.rlp_decode.equal` and `Rlp.RISCV64.rlp_decode.equal`. The latter is an independently checked Machine-mode supplier proof. The Linux bridge reuses its decoder body, result, resource loans, history and bounds with a per-site User decode certificate and the pinned Sail execution path.
- Shared Arm64 semantics `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, x86lean `2a32a6ec0b5ddfe625f3720ac647082830390917`, Sail RISC-V `51c635c460125ac87955d061fcd902ce03b8011f` and lean-sail `079463134b9c50450b8393e1566a09fc492a34d9`. Supplier projection helper revision `c277755ea9445bffc28aa2494736050e716c651a`.
- Supplier EthLib RLP pin `784bccaf1632af158cbe8fd7c056137cfd6c47b8` and consumer pin `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` share the exact Decode and Encode sources. The consumer Item source adds the scalar-too-long error used by scalar helpers. Re-elaborate the original named canonical-decoder proofs against the checksum-verified consumer sources and replay the resulting bridge in the fresh kernel.
- [Published artifacts](validation/artifacts-6968.txt) are from DiscV5 `6968d3777d79da9a9cb11defc7d83dcb95d3065f`. [Staged artifacts](validation/artifacts-f036.txt) are from `f036e6ffd869a7c23c5a3fc59d39775316763f2b`. The checks compare the complete imported RLP image bytes and both direct call targets in every node and test runner. The RV64 inter-routine padding consists of two linked `01 00` encodings. The loader must map the checked spans at a common image slide and preserve all file-backed executable bytes. The check audits relocation addresses and the ELF text-relocation flag, PE base relocations, and Mach-O rebasing and binding. It rejects Mach-O chained fixups. The trusted extraction tools are the ELF/PE/Mach-O mapper, Python and llvm-nm, llvm-readobj and llvm-objdump from the CI image digest `sha256:6eacdcda2e1a8cb942f497875bb66ed39ab7c41276a46bb781fa9a04afdb01d9`.
- Native vector records from [supplier CI](validation/jobs-47172504946.json), including the Lean reference vectors, and from the [published DiscV5](validation/jobs-49069766103.json) and [staged DiscV5](validation/jobs-49069540671.json) jobs. The supplier run tested the native and reference decoder across the required builds.
- [Source object and content identities](validation/provenance.txt) record the checked assembly, Lean model and proof trees, caller source and EthLib sources.
- [Type validation](validation/ExpectedTypes.lean), [semantic dependency traversal](validation/StatementClosure.lean) and [fresh kernel replay](validation/ReplayKernel.lean) use Lean 4.29.1. Type validation compares the theorem types and their semantic closure in separately loaded pinned and candidate environments. Replay recursively installs checked declarations into a fresh kernel and rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.
