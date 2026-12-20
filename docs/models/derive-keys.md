# Session key derivation

[`discv5_derive_keys`](../reference/handshake.md#function-discv5_derive_keys) uses the core ABI on x86-64 and ARM64 Linux, Windows and macOS, and on RISC-V Linux. The [reference](../../lean/Reference/Discv5DeriveKeys.lean) uses the [pinned EthLib Identity tree](../../lean/Imports/ethlib-identity.lock.json) at `83312b82c61142a352f4d29a936ed34a136d7c4d`. The [arithmetic proof](../../lean/Proofs/Discv5DeriveKeysArithmetic.lean) connects the native curve operations to the compressed shared point. The [HKDF proof](../../lean/Proofs/Discv5DeriveKeysHKDF.lean) connects extraction and expansion to the 32 session key bytes.

## Build and loader

- The build and imported proofs use asm-crypto at `8d5954e13d12a42427acdfe4004679ca1c569168`. The build assembles the supplier’s complete secp256k1 source, including ECDH and public-key derivation.
- The [artifact checker](../../tests/runner/check_derive_keys.py) uses LLVM 23.1.5 to read archive members, symbols, text and relocations. The check covers each archive, node and runner. It distinguishes settled calls from relocation placeholders and accounts for RISC-V call relaxation. The [curve checker](../../lean/ImportedProofs/Secp256k1ECDH/check_native.py) checks the linked ECDH body and its children. The [HKDF checker](../../lean/ImportedProofs/Discv5HKDFExtract/check-linked.py) checks the hash closure, literal, three Copy calls and three crypto calls against the [linked layouts](../../lean/Models/Discv5DeriveKeysNativeImage.lean).
- The loader must preserve these relative locations under one executable slide, supply the verified executable mappings and keep text, constants, fetch padding and the key agreement label immutable. The ISA and extraction assumptions are shared with the [byte helpers](byte-helpers.md).

## Execution and disclosure

The caller supplies valid, aligned ordinary memory and the core ABI continuation. It lends stable inputs and exclusive output and stack access through first return. The platform supplies the machine state and mappings in the entry conditions. Peer writes stay outside the borrowed storage, including physical aliases on RISC-V. See the [ARM64 scope](../../lean/Proofs/Discv5DeriveKeysARM64Scope.lean), [x86-64 scope](../../lean/Proofs/Discv5DeriveKeysX86_64Scope.lean) and [RISC-V invocation](../../lean/Proofs/Discv5DeriveKeysRISCV64Invocation.lean).

The [disclosure relation](../../lean/Proofs/Discv5DeriveKeysDisclosure.lean) fixes the peer key and the status. A valid peer reveals whether the scalar was accepted. An invalid peer gives the same rejection regardless of the scalar. The paired executions fix public addresses and control context and allow different challenge and ID bytes. The cost model covers the recorded instruction and memory observations. It assumes no further operand-dependent latency. The caller protects the returned session keys and residual secrets in the stack and controls subsequent disclosures.
