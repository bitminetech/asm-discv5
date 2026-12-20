# Handshake

Session keys and the ID proof.

## Contents

### Functions

- [`discv5_derive_keys`](#function-discv5_derive_keys): derives the session keys of a handshake.
- [`discv5_id_sign`](#function-discv5_id_sign): signs the ID proof.
- [`discv5_id_verify`](#function-discv5_id_verify): checks the ID proof.

### Types

- [`Challenge`](#type-challenge): the challenge data of a handshake.
- [`SessionKeys`](#type-sessionkeys): the two keys of a session.

### Constants

- `DISCV5_INVALID_KEY`: status 2.

## Spec

- Document: [discv5-theory.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-theory.md), devp2p at commit 88f1c80.
- Section: Handshake Steps, Identity-Specific Cryptography in the Handshake.

## Function `discv5_derive_keys`

Derives the two session keys of a handshake from an ECDH secret and the challenge.

### Signature

```
discv5_derive_keys(private_key, public_key, challenge, ids, keys) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `private_key` | input | 32 bytes |
| `public_key` | input | 33 bytes, compressed |
| `challenge` | input | `Challenge` |
| `ids` | input | 64 bytes: the initiator node ID, then the recipient node ID |
| `keys` | output | `SessionKeys` |

### Returns

- `DISCV5_OK`: `keys` holds the keys.
- `DISCV5_INVALID_KEY`: A key is not valid. Nothing is written.

### Caller must

- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.
- Keep the inputs readable and stable, and give the call exclusive access to the output and its ABI stack. Keep the continuation outside the borrowed regions.
- Protect the private key, derived keys and spent stack. Treat the peer public key, buffer addresses, control layout and returned status as public. The caller controls invocation timing and any later release of secrets.

### Function does

- Computes the secret with `crypto_secp256k1_ecdh`: the compressed shared point, 33 bytes.
- Computes prk = HKDF-Extract(challenge, secret) with `crypto_hkdf_extract`.
- Computes 32 bytes of HKDF-Expand(prk, "discovery v5 key agreement" || ids) with `crypto_hkdf_expand`.

### Function never

- Writes more than `keys` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Its stack holds the secret after it returns.

### Limits

- Stack: 2088 bytes on x86-64 (return address included), 2160 bytes on ARM64, 2256 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_derive_keys` (`_discv5_derive_keys` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `private_key`, `public_key`, `challenge`, `ids`, `keys`.

### Proofs

The [Lean reference](../../lean/Reference/Discv5DeriveKeys.lean) decodes the compressed peer, checks the scalar and uses the pinned EthLib `ecdh` and `deriveKeys`. The proofs cover rejection without changing the output, successful publication in initiator then recipient order, and first return through all six call sites under permitted peer activity.

- [x86-64 statement](../../lean/Requirements/Discv5DeriveKeysX86_64.lean) · [ARM64 statement](../../lean/Requirements/Discv5DeriveKeysARM64.lean) · [RISC-V statement](../../lean/Requirements/Discv5DeriveKeysRISCV64.lean)
- [Native images, execution assumptions and disclosure](../models/derive-keys.md)

## Function `discv5_id_sign`

Signs the ID proof of a handshake.

### Signature

```
discv5_id_sign(private_key, challenge, ephemeral_key, dest_id, signature) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `private_key` | input | 32 bytes |
| `challenge` | input | `Challenge` |
| `ephemeral_key` | input | 33 bytes |
| `dest_id` | input | `NodeId` |
| `signature` | output | 64 bytes |

### Returns

- `DISCV5_OK`: `signature` holds r then s.
- `DISCV5_INVALID_KEY` (2) means the private key is zero or at least the group order.
- `DISCV5_NO_NONCE` (22) means all 16 nonce candidates were rejected.
- `DISCV5_UNRECOVERABLE_NONCE` (23) means the selected point has an x coordinate at least the group order.

### Caller must

- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.
- Protect the private key and stack. Keep addresses and invocation timing independent of secrets. The challenge, ephemeral public key, destination, key validity, status and successful signature may be public.

### Function does

- Evaluates the 16 RFC 6979 rounds for a valid key, uses the first accepted candidate and normalizes s to the low half of the group order.
- Leaves all 64 signature bytes unchanged on failure.
- Signs SHA-256("discovery v5 identity proof" || challenge || ephemeral_key || dest_id) with `crypto_secp256k1_sign`.

### Function never

- Writes more than `signature` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2248 bytes on x86-64 (return address included), 2320 bytes on ARM64, 2416 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_id_sign` (`_discv5_id_sign` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `private_key`, `challenge`, `ephemeral_key`, `dest_id`, `signature`.

### Proofs

The [Lean reference](../../lean/Reference/Discv5IDSign.lean) checks the private scalar and calls the [pinned EthLib identity signer](https://github.com/ethereum/EthLib/blob/83312b82c61142a352f4d29a936ed34a136d7c4d/EthLib/Networking/Discv5/Identity.lean). The [signer bridge](../../lean/ImportedProofs/Secp256k1Sign/SupplierResult.lean) relates its result to the linked [bounded RFC 6979 signer](https://github.com/bitminetech/asm-crypto/blob/8d5954e13d12a42427acdfe4004679ca1c569168/docs/reference/secp256k1.md#function-crypto_secp256k1_sign).

The `equal` statements cover first return, the status, all 64 output bytes, and preservation of the caller's protected memory. They compare two executions with the same public addresses and released status under independent permitted peer activity. Timing uses costs determined by retired instructions and observed addresses under a fixed public machine context. The loader supplies executable mappings, linked images and constant pools. The caller supplies aligned buffers, exclusive writable space and a return address outside the callee code.

- [x86-64 statement](../../lean/Requirements/Discv5IDSignX86_64.lean) · [ARM64 statement](../../lean/Requirements/Discv5IDSignARM64.lean) · [Linux RISC-V statement](../../lean/Requirements/Discv5IDSignRISCV64.lean)
- [Linked images and relocations](../../tests/runner/check_signing_images.py) · [Reference vectors](../../tests/runner/lean/IDVerifyVectors.lean)

## Function `discv5_id_verify`

Checks the ID proof in a handshake header.

### Signature

```
discv5_id_verify(public_key, challenge, header, dest_id, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `public_key` | input | 33 bytes |
| `challenge` | input | `Challenge` |
| `header` | input | [`Header`](wire.md#type-header) |
| `dest_id` | input | `NodeId` |
| `valid` | output | u64 |

### Returns

- `DISCV5_OK`: `valid` holds 1 for a good signature with a low S scalar, else 0.
- `DISCV5_INVALID_KEY`: The compressed static public key fails decoding. The function leaves `valid` unchanged, regardless of the signature.

### Caller must

- Pass the five argument pointers at 8-byte alignment. Provide the full input and output extents and the stack space listed below in ordinary RAM.
- Keep the output and borrowed stack disjoint from the inputs, each other, and the linked code and tables.
- Use an executable ABI continuation in the caller's code, outside the wrapper, linked callees, tables, inputs, output, and borrowed stack. The direct call in `discv5_on_handshake` continues at its own status check with the data arguments in caller-owned buffers. [ARM64 caller](../../asm/core/arm64/discv5.s#L4008)
- Keep the linked code, tables, and inputs readable and unchanged throughout the call. Give the function exclusive access to its output and borrowed stack until it returns.

### Function does

- Computes SHA-256 over the identity proof domain, the 63 challenge bytes, the header's 33 ephemeral key bytes, and the 32 destination ID bytes, in that order.
- Passes the compressed static public key, digest, and 64 header signature bytes to `crypto_secp256k1_verify`. The signature authenticates the ephemeral key bytes. Point validation of the ephemeral key is outside this function's scope.

### Function never

- Writes more than `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2072 bytes on x86-64 (return address included), 2144 bytes on ARM64, 2240 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_id_verify` (`_discv5_id_verify` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `public_key`, `challenge`, `header`, `dest_id`, `valid`.

### Reference

- The Lean reference uses pinned EthLib for static public-key decoding and identity signature verification. It reports a decoding error first and applies the linked verifier's low-S rule after a key decodes. For a decoded key and low S, the Boolean result is exactly EthLib's. [Local definition](../../lean/Reference/Discv5IDVerify.lean) · [EthLib Identity at `83312b82`](https://github.com/ethereum/EthLib/blob/83312b82c61142a352f4d29a936ed34a136d7c4d/EthLib/Networking/Discv5/Identity.lean) · [Linked verifier contract at `8d5954e1`](https://github.com/bitminetech/asm-crypto/blob/8d5954e13d12a42427acdfe4004679ca1c569168/docs/reference/secp256k1.md#function-crypto_secp256k1_verify)
- The build checks each upstream file against its source hash before moving the closure to the separate `EthLibIdentity` namespace. Upstream sources stay intact. The import relies on the renaming script preserving source meaning when it rewrites module and namespace identifiers. Lean checks that the renamed SHA-256 specification agrees for every byte array with the SHA-256 specification used by the checked native Hash callee. [Source lock](../../lean/Imports/ethlib-identity.lock.json) · [Namespace builder](../../tests/runner/build_ethlib_identity_provider.py) · [SHA-256 correspondence](../../lean/Proofs/Discv5IDVerifySHA256.lean)

### Proofs

- The `equal` proofs cover x86-64 and ARM64 on Linux, Windows, and macOS and RISC-V on Linux. They verify first return, the calling convention, access rights, and the public trace under permitted peer activity. [x86-64 statement](../../lean/Requirements/Discv5IDVerifyX86_64.lean) · [ARM64 statement](../../lean/Requirements/Discv5IDVerifyARM64.lean) · [RISC-V statement](../../lean/Requirements/Discv5IDVerifyRISCV64.lean) · [Image model and loader assumptions](../models/id-verify.md)

## Type `Challenge`

The unmasked WHOAREYOU packet: its IV, static header and authdata.

### Rules

- Size: 63 bytes (`DISCV5_CHALLENGE_SIZE`).

## Type `SessionKeys`

The keys HKDF-Expand gives.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `initiator_key` | 16 bytes | The initiator writes with it |
| 16 | `recipient_key` | 16 bytes | The recipient writes with it |

## Test vectors

- devp2p discv5 wire test vectors
  - File: [discv5-wire-test-vectors.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire-test-vectors.md), SHA-256 dbcb81f70bc963cad2d5b28fd7ef99e0c4b4ce4d03497f7c75d63ef752115170
- devp2p node record examples
  - File: [enr.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), SHA-256 29260bceb96e289140dc08c1336e1f26e070613664a7ec6db72fffbfb85cc58d
- go-ethereum v1.17.10 (commit 1df30b18): records, packets, handshakes and keys built with its `enr`, `enode` and `v5wire` packages
  - Files: written by [tests/generator/](../../tests/generator/) and run by [tests/runner/](../../tests/runner/)

- ID verification uses the `handshake.bin` kind-6 cases. The generator checks the public devp2p identity fixture and uses pinned go-ethereum for the other expected results. The same binary cases are read by the native and Lean runners. [Generator and pins](../../tests/generator/README.md) · [Lean vector runner](../../tests/runner/lean/IDVerifyVectors.lean)

## Results

<!-- CI generates the tick table for each function here. -->

### `discv5_derive_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_id_sign`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_id_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
