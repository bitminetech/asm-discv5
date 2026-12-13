# secp256k1 public key

The requirements cover the core ABI for `crypto_secp256k1_public_key`. The
function reads a 32-byte big-endian private scalar. A scalar in `[1, n)`
returns success and publishes the 33-byte compressed SEC1 encoding of
`dG`. Zero and scalars at least `n` return status 4 and leave the output
buffer unchanged. The trace may disclose the validity decision. Successful
output declassifies the encoded public point. The linked multiplication and
affine-coordinate replay theorems supply the group and field arithmetic.

## Native source and artifacts

The asm-crypto native pin is `6df4597fa0c3584d5eef4f89cbc647797316853d`. The
supplier proof pin `0e78dcddb1b557574bd8c871eae3ee90ba2c0b91` has the same
secp256k1 assembly. The pinned public-key implementation reaches the common
rejection status through different control flow for zero and an out-of-range
scalar. The local replacement computes both bounds before one validity
branch. The platform build scripts pass the pinned source and the local
replacement to `platform/secp256k1-public-key.awk`, which substitutes the body
of this one function. The replacements live in
`asm/core/{arm64,x86_64,riscv64}/secp256k1_public_key.s`.

The native-only patch is `5dffdf5f797bea21b61084ef8e012c2818b19514`. The
same patch was staged at `f036e6ffd869a7c23c5a3fc59d39775316763f2b` and built
by run `49069540671`. The audit maps the requirements and equal theorem to
each target and records the executable manifest digest. `check_native.py`
checks the wrapper bytes, its constants, the transitive callee bytes, and
the linked branch targets in the node and runner on every target. The
independent source archives and fresh kernel receipts are identified in
`Audit/`.

## Entry and environment

The external core caller establishes the two pointer extents, separation of
the writable output and stack from inputs, instructions and constants, and
the entry stack and return-address conditions in the ISA requirements.
The modeled private workspace below entry SP is 1,312 bytes on ARM64,
1,264 bytes on x86-64, and 1,392 bytes on RV64. The x86-64 total including
the caller's eight-byte return slot is 1,272 bytes. The output extent is
33 bytes. The requirements admit arbitrary bytes in the scalar, output and
workspace subject to these access conditions. The loader establishes the
exact code and constant placement and the declared fetch permissions.
Artifact checks establish the linked byte and target identity.

ARM64 uses the scalar native profile with the FPCR and platform-register
conditions in its requirements. The x86-64 core uses the System V register
and stack convention on all targets. OS adapters establish the applicable
core ABI before entry. RV64 Linux uses scalar Sail User-mode execution and
a translated RAM view. The platform establishes the modeled system
register and RAM metadata conditions. The RV64 peer schedule admits
arbitrary permitted physical writes outside the complete observed
borrow, at each retirement. The other two ISA requirements use their
borrowed-memory environment laws. Concurrent callers supply disjoint
writable regions, and the read-only code and constants may be shared. The
core uses no OS operations and retains no argument bytes or access rights
after return.

The model comparisons include first return, the accessed regions,
public instruction and memory observations, and the instruction count.
The constant and callee placements in the proofs describe the build
identified by the audit maps. Changes to a code extent, relocation, or
callee binding require artifact checks again.

## Vector evidence

The release run `49069540671` passed the ordinary integration and vector
jobs on all seven profiles. Its RV64 Linux job used QEMU. A separate
targeted emulation run executed the exact linked public-key bytes in the
node and runner from every profile against 210 valid and four rejected
cases. It checked status, output, input preservation, the stack memory
footprint and matching rejected traces.

Hosted run `49104180489` executed the same 214 public-key cases on both
checked binaries on native Linux, macOS and Windows for ARM64 and x86-64.
The harness checks each full binary digest before mapping its verified
text. It exercises the core ABI directly through a Windows x86-64 adapter
where needed. Each successful case checks the exact 33-byte output. Each
rejected case checks that the output is untouched. All cases check
input preservation and the output guard bytes. The corpus includes the complete 213
generated supplier public-key cases and the devp2p ENR public-key case.
The RV64 direct corpus evidence comes from execution of its exact linked
bytes in the targeted emulator. The hosted QEMU job supplies the
integration and release-vector evidence on that profile.
