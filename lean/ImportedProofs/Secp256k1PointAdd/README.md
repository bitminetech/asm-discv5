# Imported secp256k1 point addition

The local entry `crypto_secp256k1_point_add(point, first, second)` writes three reduced
Montgomery coordinates to `point` and returns without a status. Callers supply two
valid projective points in readable 96-byte buffers, a writable 96-byte result,
and the private stack and image mappings in the target's `Invocation`. The
buffers are 8-byte aligned. The result may coincide with either input or both.
The input regions may overlap each other. The wrapper captures both inputs
before the first result store.

[Projective.lean](Projective.lean) proves that the 33-stage program in
[Plan.lean](Plan.lean) implements the secant-and-tangent group law on
secp256k1, including infinity, inverse points, equal points and arbitrary
valid projective scaling. Each target's `Output.adds` connects its stored
Montgomery coordinates to that group law.

| Core theorem | Targets | Instructions to first return | Private stack including field calls |
| --- | --- | ---: | ---: |
| [`ARM64.crypto_secp256k1_point_add.equal`](ARM64/Equal.lean) | Linux, Windows, macOS | 3,722 | 544 bytes |
| [`X86_64.crypto_secp256k1_point_add.equal`](X86_64/Equal.lean) | Linux, Windows, macOS | 4,814 | 560 bytes below the shared 8-byte caller return slot |
| [`RISCV64.crypto_secp256k1_point_add.equal`](RISCV64/Equal.lean) | Linux | 6,976 | 592 bytes |

The ARM64 entry uses AAPCS64 and preserves FPSR and the thread pointer.
[`framed_equal`](ARM64/FPCR.lean) proves scalar FPCR preservation over the
same linked schedule. The x86-64 entry uses System V AMD64 on each OS.
The Linux RV64 entry uses LP64D and proves retirement in the pinned User-mode
Sail machine, with the translated physical RAM effects, system registers and
memory permissions related to the logical execution. The target contracts
cover the first return to the caller, ABI register and stack preservation,
borrowed access and the frame outside the private stack and output. The public
trace includes instruction fetches, branch targets and data accesses through
all 33 field calls. The entry, stack, buffer and continuation addresses are
public. Coordinate values and temporary stack contents can differ between the
compared calls. The timing bound is stated in architectural instructions.
The caller controls preparation, invocation timing and disclosure of the
output. The execution performs no OS operation.

## Linked images

The deployed asm-crypto pin is `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The checked field proof provider is `0e78dcddb1b557574bd8c871eae3ee90ba2c0b91`
with tree `8dd41717ac4de8af28667fba1a5f8359ddaeb91b`. The secp256k1 assembly
source blobs match at both pins for each ISA. The bridge uses the byte-level
arithmetic, frame and access theorems for the linked field add, subtract and
Montgomery multiply symbols.

[The binding check](check_native.py) reads the wrapper bytes, field bytes and
targets, and modulus and `3b` data from both the node and the runner on every
supported target. For RV64 it checks that two extra image bytes at each final
compressed return are backed by executable text for Sail's four-byte fetch.
It checks the executable text mapping and the loader fixup tables for the
ELF, PE and Mach-O artifacts. The model uses the linked entry address plus a
common runtime image slide for the wrapper, constants and all three children.
It requires the corresponding code and immutable constants to remain loaded
during the call and the caller to supply valid memory permissions. The checker
trusts the pinned LLVM 23.1.5 extraction and disassembly tools, Python and the
GitHub artifact digests. The proof trusts Lean 4.29.1 and the pinned ISA models
and their correspondence with the hardware and loaders in this scope.

[Hosted run 48973818903](https://github.com/bitminetech/asm-discv5/actions/runs/48973818903)
at commit `5ac77294da2b18089bca72ae50143009a68ce891` supplies the 14 images.
The build and the seven target vector and conformance jobs passed. The run's
separate Lean jobs failed. The proofs here use a separate offline audit.
