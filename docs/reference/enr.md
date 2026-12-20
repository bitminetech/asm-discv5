# Node records

Read, write and sign node records.

## Contents

### Functions

- [`discv5_enr_decode`](#function-discv5_enr_decode): checks a node record and writes its fields.
- [`discv5_enr_text_decode`](#function-discv5_enr_text_decode): decodes the text form of a node record.
- [`discv5_local_record`](#function-discv5_local_record): copies the local node record.
- [`discv5_copy`](#function-discv5_copy): copies bytes.
- [`discv5_zero`](#function-discv5_zero): writes zero bytes.
- [`discv5_equal`](#function-discv5_equal): compares bytes.
- [`discv5_load_be`](#function-discv5_load_be): reads a big-endian number.
- [`discv5_store_be`](#function-discv5_store_be): writes a big-endian number.
- [`discv5_rlp_header`](#function-discv5_rlp_header): writes an RLP header.
- [`discv5_rlp_bytes`](#function-discv5_rlp_bytes): writes an RLP byte string.
- [`discv5_rlp_uint`](#function-discv5_rlp_uint): writes an RLP number.
- [`discv5_hash`](#function-discv5_hash): hashes bytes with SHA-256 or Keccak-256.
- [`discv5_entry_set`](#function-discv5_entry_set): sets one entry of the local record.
- [`discv5_record_build`](#function-discv5_record_build): signs the local record.
- [`discv5_set_endpoint`](#function-discv5_set_endpoint): sets the address and port entries.
- [`discv5_owned_key`](#function-discv5_owned_key): tells whether the core owns a record key.

### Types

- [`ByteList`](#type-bytelist): a byte string with its buffer size.
- [`Enr`](#type-enr): the fields of a checked node record.
- [`EnrPair`](#type-enrpair): one key/value pair of a record.
- [`EnrScratch`](#type-enrscratch): the workspace of the record decoder.
- [`LocalEntry`](#type-localentry): one entry of the local record.

### Constants

- `DISCV5_MAX_RECORD`: the largest record, 300 bytes.
- `DISCV5_ENR_SCRATCH`: the scratch `discv5_enr_decode` needs.
- `DISCV5_INVALID_RECORD`: status 4.
- `DISCV5_INVALID_TEXT`: status 5.

## Spec

- Document: [enr.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), the EIP-778 text in devp2p at commit 88f1c80.
- Section: Record structure, RLP encoding, the "v4" identity scheme.

## Function `discv5_enr_decode`

Checks a node record under EIP-778 and the v4 identity scheme, and writes its fields.

### Signature

```
discv5_enr_decode(record, scratch, enr) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `record` | input | [`ByteList`](enr.md#type-bytelist) |
| `scratch` | scratch | `EnrScratch` |
| `enr` | output | `Enr` |

### Returns

- `DISCV5_OK`: `enr` holds the fields of a valid record.
- `DISCV5_BUFFER_TOO_SMALL`: `scratch` is smaller than `DISCV5_ENR_SCRATCH`. Nothing is written.
- `DISCV5_INVALID_RECORD`: The record breaks a rule below. `enr` may be partly written.

### Caller must

- Pass a valid `ByteList` in `record`.
- Set the `size` field of `scratch`.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Zeroes `enr`.
- Takes a record of 1 to 300 bytes.
- Decodes it with `rlp_decode`: one list, canonical encodings, no bytes after it.
- Takes the signature (a 64-byte string), then the sequence number (a canonical number of at most 8 bytes), then key/value pairs.
- Takes keys that are byte strings, sorted and unique, and at most 128 pairs. A value is a byte string or a list.
- Takes "id" = "v4" and a 33-byte "secp256k1" key.
- Keeps "ip" (4 bytes), "udp" (a canonical number of at most 2 bytes), "ip6" (16 bytes) and "udp6" in fixed fields, and marks each in `has`. A value of another size is left out of the fixed fields.
- Writes the node ID: Keccak-256 of the decompressed public key, x then y.
- Checks the signature with `crypto_secp256k1_verify` over Keccak-256 of the list [seq, k, v, ...]. That check rejects a high S.

### Function never

- Writes more than `scratch`, `enr` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 1928 bytes on x86-64 (return address included), 1968 bytes on ARM64, 2064 bytes on RISC-V, callees included.
- Record bytes: 300.
- Pairs: 128.

### ABI

- Role: L2.
- Symbol: `discv5_enr_decode` (`_discv5_enr_decode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `record`, `scratch`, `enr`.

### Reference

The Lean reference uses EthLib's ENR parser and address and port decoders. The adapter applies the documented v4 key and signature checks, derives the node ID, and serializes the output fields and pair spans. [Pinned ENR parser](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Enr/Record.lean) · [Pinned address and port decoders](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Enr/Address.lean) · [ABI reference](../../lean/Reference/Discv5ENRDecodeEthLib.lean) · [v4 cryptographic adapter](../../lean/ImportedProofs/Discv5ENRDecode/Reference.lean)

### Proofs

The ARM64 [requirements](../../lean/Requirements/Discv5ENRDecodeARM64.lean) and [equality](../../lean/Equal/Discv5ENRDecodeARM64.lean) use the pinned EthLib parser and the v4 checks above. The loader supplies the checked AArch64 instructions, thirteen direct calls, key literals, crypto tables and aligned executable return address. The caller establishes independent allocation extents, valid headers, exclusive writable buffers and a private 1,968-byte stack. The record bytes may be malformed. An undersized scratch allocation needs only its valid size header and is left unchanged along with the output.

The x86-64 [requirements](../../lean/Requirements/Discv5ENRDecodeX86_64.lean) and [equality](../../lean/Equal/Discv5ENRDecodeX86_64.lean) use the same pinned EthLib reference. The caller grants disjoint input, scratch and output regions, a private 1,920-byte stack below the entry stack pointer and a readable eight-byte return slot. The loader establishes the code, key literals and supplier tables with a common executable slide. The [x86-64 image checker](../../tests/runner/check_enr_decode_x86_image.py) checks the ELF, Mach-O and COFF archive relocations, all thirteen linked calls and the RLP and crypto images in each node and runner. The loader and caller fix the access permissions for both executions.

The Linux RISC-V [requirements](../../lean/Requirements/Discv5ENRDecodeRISCV64.lean) and [equality](../../lean/Equal/Discv5ENRDecodeRISCV64.lean) use the pinned EthLib parser and the same v4 checks. The caller provides a private 2,064-byte stack and disjoint input, scratch and output. The [image checker](../../tests/runner/check_enr_decode_riscv64_image.py) binds the archive relocations, all fifteen calls after linker relaxation, the key table and the imported decoders and cryptographic routines in the node and runner. The proof accounts for interleaved peer writes and preserves the global and thread pointers.

For the architectural trace claim, the external caller provides a public ENR input allocation including any unused room, public addresses, the scratch size and a fixed public CPU context. The old output, scratch payload, stack and unrelated memory may vary independently. Only the status and, on success, the full 3,208-byte result may be published. Keep partial results, temporary storage and volatile registers within the trusted caller. Invocation timing, preparation of public bytes and later use of results remain caller obligations.

The trusted extraction tools are LLVM archive, object, symbol and relocation readers, the [ENR image checker](../../tests/runner/check_enr_decode_arm64_image.py), the [loader checks](../../lean/ImportedProofs/Discv5RLPDecode/validation/loader.py) and the [native crypto checks](../../tests/runner/check_secp256k1_verify_native.py). The Lean checker verifies branch encodings, decoded destinations, RLP words and key literals from the staged executables.

All three proofs cover permitted peer steps before each instruction. The ARM64 proof bounds every execution prefix through first return by the cardinality of the running scalar machine snapshots. This conservative finite bound follows from determinism and first return. The x86-64 proof adds the instruction bounds for parsing, scanning at most 300 rows, authentication and the return path. The timing claim assumes instruction costs determined by the architectural control and address observations on the selected machine.

## Function `discv5_enr_text_decode`

Decodes "enr:" and URL-safe base64 with no padding into record bytes.

### Signature

```
discv5_enr_text_decode(text, record) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | [`ByteList`](enr.md#type-bytelist) |
| `record` | output | [`ByteList`](enr.md#type-bytelist) |

### Returns

- `DISCV5_OK`: `record` holds the bytes.
- `DISCV5_BUFFER_TOO_SMALL`: The room of `record` is below 3 / 4 of the characters after "enr:". Nothing is written.
- `DISCV5_INVALID_TEXT`: The text lacks `enr:`, contains a character outside A–Z, a–z, 0–9, `-` and `_`, has one character over a multiple of four, or has nonzero unused bits in its final Base64URL character.

### Caller must

- Pass a valid `ByteList` in `text`.
- Set the `size` field of `record`.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Checks the entire alphabet and the unused bits of the final character before it checks the room of `record`.
- Writes `record` with `offset` 24.
- Leaves the record unchecked: `discv5_enr_decode` checks it.

### Function never

- Writes more than `record` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 64 bytes on x86-64, including the eight-byte return slot, 0 bytes on ARM64, and 112 bytes on RISC-V.

### ABI

- Role: L2.
- Symbol: `discv5_enr_text_decode` (`_discv5_enr_text_decode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `text`, `record`.

### Proofs

- The three `equal` statements use EthLib's unpadded Base64URL decoder as their byte reference. The composition theorem identifies the resulting bytes with the input to EthLib's ENR record parser. [Pinned EthLib decoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/Base64.lean) · [ENR text composition theorem](../../lean/Proofs/Discv5ENRTextToRecord.lean)
- `equal` covers the ARM64 entry on Linux, Windows, and macOS. It verifies that the decoder checks the complete input alphabet before deciding capacity and leaves the output unchanged on error. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ENRTextDecodeARM64.lean)
- `equal` covers the x86-64 entry on Linux, Windows, and macOS. It checks the emitted Base64URL bytes, the capacity check and published output metadata, preservation of the output on error, and the private stack and return slot. [Expected Lean statement](../../lean/Requirements/Discv5ENRTextDecodeX86_64.lean)
- `equal` covers the RISC-V entry on Linux. It checks native first return, the bytes and output metadata, read and write grants across validation and decoding, and the saved registers and private stack under stable ordinary RAM mappings. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ENRTextDecodeRISCV64.lean)

## Function `discv5_local_record`

Copies the local node record from the state.

### Signature

```
discv5_local_record(state, record) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | [`State`](node.md#type-state) |
| `record` | output | [`ByteList`](enr.md#type-bytelist) |

### Returns

- `DISCV5_OK`: `record` holds the local record.
- `DISCV5_BUFFER_TOO_SMALL`: The buffer cannot hold the 24-byte header and complete record. The output buffer stays unchanged.

### Caller must

- Pass a state from `discv5_init`.
- Set the `size` field of `record` to the writable buffer size in bytes. The capacity and cached record length are public for the ARM64 and x86-64 trace claims.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Writes `record` with `offset` 24 and the record bytes.

### Function never

- Writes more than `record` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 72 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V, callees included.
- Record bytes: 300.

### ABI

- Role: L2.
- Symbol: `discv5_local_record` (`_discv5_local_record` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `record`.

### Proofs

- `equal` covers x86-64 on Linux, Windows, and macOS. It verifies the header, exact cached EthLib encoding, the unchanged output on insufficient capacity, and the linked copy call. [Expected Lean statement](../../lean/Requirements/Discv5LocalRecordX86_64.lean)
- `equal` covers ARM64 on Linux, Windows, and macOS. It verifies the header, exact cached bytes, the insufficient-capacity return, and the linked copy call. When the cache contains the pinned EthLib ENR encoding, the returned bytes equal that encoding. [Expected Lean statement](../../lean/Requirements/Discv5LocalRecordARM64.lean)
- `equal` covers RISC-V on Linux. It verifies the header and cached EthLib ENR encoding, the unchanged output on insufficient capacity, and the linked copy call. The first return occurs within 2,150 modeled instructions. [Expected Lean statement](../../lean/Requirements/Discv5LocalRecordRISCV64.lean)

## Function `discv5_copy`

Copies n bytes.

### Signature

```
discv5_copy(dst, src, n) -> dst + n
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | n bytes |
| `src` | input | n bytes |
| `n` | input | u64 in a register |

### Caller must

- Keep the readable source and exclusive writable destination extents disjoint until return. Keep the source stable throughout the call. Zero bytes requires no source or destination access.
- Treat the addresses and length as public. The destination receives the source bytes. The caller controls access to both extents and any disclosure of the bytes.

### Function does

- Copies the bytes in order.

### Function never

- Writes more than `dst`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_copy`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns `dst` + `n`, not a status.
- Argument order: `dst`, `src`, `n`.

### Reference

[`Discv5.Copy.reference`](../../lean/Reference/Discv5Copy.lean) specifies the bytes written to the destination.

### Proofs

- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. The deployment attests that REP MOVSB and ordinary RAM satisfy the target's public cost model. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CopyX86_64.lean)
- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including its eight-byte and single-byte copy loops. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CopyARM64.lean)
- `equal` covers the local RISC-V entry on Linux. The OS keeps the destination's physical backing separate from the source and the code throughout the call. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CopyRISCV64.lean)

## Function `discv5_zero`

Writes n zero bytes.

### Signature

```
discv5_zero(dst, n) -> dst + n
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | n bytes |
| `n` | input | u64 in a register |

### Caller must

- Provide an exclusive writable extent of `n` bytes at `dst` through return. A zero-length call requires no writable byte.
- Treat the destination address and length as public. Keep unused volatile register contents within the trusted caller.

### Function does

- Writes zero to each byte in the extent and returns the address just past it, computed as `dst + n` in the 64-bit address type.

### Function never

- Writes more than `dst`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_zero`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns `dst` + `n`, not a status.
- Argument order: `dst`, `n`.

### Reference

[`Discv5.Zero.reference`](../../lean/Reference/Discv5Zero.lean) specifies the byte values after the call.

### Proofs

- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ZeroX86_64.lean)
- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including its eight-byte and single-byte stores. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ZeroARM64.lean)
- `equal` covers the local RISC-V entry on Linux. The 14-byte image requires a 16-byte executable extent for the final instruction fetch. The deployment keeps ordinary writable RAM separate from the code and mapping metadata. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ZeroRISCV64.lean)

## Function `discv5_equal`

Compares n bytes.

### Signature

```
discv5_equal(a, b, n) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | n bytes |
| `b` | input | n bytes |
| `n` | input | u64 in a register |

### Caller must

- Provide readable extents of `n` bytes at `a` and `b`. The extents may overlap.
- Keep those extents valid and free of concurrent writes throughout the call.
- Treat the extent addresses and `n` as public. The bytes may be secret, and the result discloses whether the extents are equal.
- Keep secret-dependent contents of volatile registers and flags within the trusted caller. Use the declared result when publishing the comparison.

### Function does

- Returns 1 when the bytes are equal, else 0.
- Reads all n bytes of both, whatever they hold.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_equal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `a`, `b`, `n`.

### Reference

[`Discv5.Reference.byteEqual`](../../lean/Reference/Discv5ByteEqual.lean) compares exactly the requested prefix of each input.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ByteEqualARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ByteEqualX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ByteEqualRISCV64.lean)

## Function `discv5_load_be`

Reads n bytes as a big-endian number.

### Signature

```
discv5_load_be(p, n) -> number
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | n bytes |
| `n` | input | u64 in a register, at most 8 |

### Caller must

- Provide a readable extent of `n` bytes at `p` and keep it valid and free of concurrent writes throughout the call.
- Treat `p` and `n` as public. The return value discloses the bytes in that extent.
- Keep volatile register contents within the trusted caller and control any publication of the returned value.

### Function does

- Reads the bytes in order and returns their unsigned big-endian value. An empty input returns zero.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_load_be`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the number, not a status.
- Argument order: `p`, `n`.

### Reference

The Lean reference reads the input bytes using EthLib’s unsigned big-endian decoder. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) · [ABI adapter](../../lean/Reference/Discv5LoadBE.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LoadBEARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LoadBEX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LoadBERISCV64.lean)

## Function `discv5_store_be`

Writes the low n bytes of a number, big endian.

### Signature

```
discv5_store_be(p, v, n) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | output | n bytes |
| `v` | input | u64 in a register |
| `n` | input | u64 in a register, at most 8 |

### Caller must

- Provide a writable extent of `n` bytes at `p` and keep it valid and under exclusive access throughout the call.
- Treat `p` and `n` as public. The bytes written to `p` disclose the low `8 * n` bits of `v`.
- Keep volatile register contents within the trusted caller. Publish only the bytes permitted by the output contract.

### Function does

- Writes the low `n` bytes of `v` in big-endian order, starting at `p`. It accesses no output bytes when `n` is zero.

### Function never

- Writes more than `p`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_store_be`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `p`, `v`, `n`.

### Reference

The Lean reference uses EthLib’s `ByteOrder.toBE` for the requested byte width. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) · [ABI adapter](../../lean/Reference/Discv5StoreBE.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5StoreBEARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5StoreBEX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5StoreBERISCV64.lean)

## Function `discv5_rlp_header`

Writes the RLP header of a byte string or list of a given payload length.

### Signature

```
discv5_rlp_header(out, length, base) -> out after the header
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | 1 to 9 bytes |
| `length` | input | u64 in a register |
| `base` | input | 0x80 for a byte string, 0xC0 for a list |

### Caller must

- Provide exclusive writable space for one byte when the length is at most 55. For larger lengths, provide one byte plus the number of bytes needed to encode the length.
- Pass a base of `0x80` or `0xC0` and treat the output address, length and base as public.

### Function does

- Writes base + length for a length of at most 55, else base + 55 + the length bytes, then the length big endian.

### Function never

- Writes more than the header.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_rlp_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the position after the header, not a status.
- Argument order: `out`, `length`, `base`.

### Reference

The Lean reference maps the two permitted bases to EthLib’s byte-string and list kinds and uses `Rlp.lengthPrefix`. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Rlp/Encode.lean) · [ABI adapter](../../lean/Reference/Discv5RLPHeaderEthLib.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including both short and long headers. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPHeaderARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return-slot read. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPHeaderX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. The 66-byte image requires a 68-byte executable extent for the final instruction fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPHeaderRISCV64.lean)

## Function `discv5_rlp_bytes`

Writes a byte string in RLP.

### Signature

```
discv5_rlp_bytes(out, data, len) -> out after the string
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | up to 9 + len bytes |
| `data` | input | len bytes |
| `len` | input | u64 in a register |

### Caller must

- Keep the source bytes readable and stable through return. Supply a separate writable output span sized for the encoding.
- Treat the byte string and length as public because the encoding reveals both, including the one-byte literal decision.

### Function does

- Writes a single byte below 0x80 as itself, else a header and the bytes.

### Function never

- Writes more than the encoding.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_rlp_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the position after the string, not a status.
- Argument order: `out`, `data`, `len`.

### Reference

The Lean reference encodes the caller’s byte string using EthLib’s `Rlp.encodeBytes`. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Rlp/Encode.lean) · [ABI adapter](../../lean/Reference/Discv5RLPBytes.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including both the one-byte literal and length-prefixed encodings. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPBytesARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the repeated byte copy and eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPBytesX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. The 110-byte image requires a 112-byte executable extent for the final fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPBytesRISCV64.lean)

## Function `discv5_rlp_uint`

Writes a number as an RLP byte string, big endian with no leading zero.

### Signature

```
discv5_rlp_uint(out, value) -> out after the string
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | up to 9 bytes |
| `value` | input | u64 in a register |

### Caller must

- Supply a writable span for the exact 1–9 byte encoding. Treat the unsigned value as public because the output reveals it and its encoded length.

### Function does

- Writes 0x80 for 0, the byte itself below 0x80, else a header and the bytes.

### Function never

- Writes more than the encoding.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_rlp_uint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the position after the string, not a status.
- Argument order: `out`, `value`.

### Reference

The Lean reference encodes the caller’s unsigned integer as an RLP scalar using EthLib’s `Rlp.encode`. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Rlp/Encode.lean) · [ABI adapter](../../lean/Reference/Discv5RLPUIntEthLib.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPUIntARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPUIntX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including the final compressed return fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RLPUIntRISCV64.lean)

## Function `discv5_hash`

Hashes up to 304 bytes with SHA-256 or Keccak-256.

### Signature

```
discv5_hash(data, len, digest, keccak) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | len bytes |
| `len` | input | u64 in a register, at most 304 |
| `digest` | output | 32 bytes |
| `keccak` | input | u64 in a register: 0 SHA-256, nonzero Keccak-256 |

### Caller must

- Keep the writable digest region disjoint from the readable input, the native images, and the active stack.
- On ARM64, supply an 8-byte-aligned digest buffer and a 16-byte-aligned stack with 848 accessible bytes below the entry stack pointer. Keep the input and native images stable during the call, and lend the digest and stack exclusively.
- Keep the ARM64 SHA-256 and Keccak-256 images mapped as prescribed by their checked native entry contracts. The ARM64 proof also covers a restricted permission view for nonzero selectors. That view may omit SHA-256 execution grants because the wrapper calls Keccak-256. Both branch relocations remain checked.
- On RISC-V, keep platform metadata outside ordinary RAM. Supply Copy and Keccak-256 loans for projected callee entries that retain the Hash entry system registers and agree on physical bytes outside ordinary RAM.

- On x86-64, use the internal SysV AMD64 stack alignment and provide a readable return address. Reserve 904 bytes below the entering stack pointer for the wrapper, nested return slot, and SHA-256 frame. Keep the input and linked images stable and lend the digest and stack exclusively. The digest buffer may be unaligned.

### Function does

- Copies the bytes into a `ByteList` on its stack, then calls `crypto_sha256` or `crypto_keccak256`.

### Function never

- Writes more than `digest` and its own stack.
- Makes an OS call or changes memory permissions.

### Limits

- Stack of its own: 400 bytes on x86-64 (return address included), 432 bytes on ARM64, 448 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `data`, `len`, `digest`, `keccak`.

### Proofs

- [ARM64 requirements](../../lean/Requirements/Discv5HashARM64.lean) and [ARM64 equality](../../lean/Equal/Discv5HashARM64.lean) cover the whole wrapper on Linux, Windows, and macOS.
- The ARM64 proof uses the registered `discv5_copy` proof and the independently checked SHA-256 and Keccak-256 proofs. The artifact check binds each call to its native image, including Keccak-256 round constants.
- The ARM64 contract covers lengths 0–304 and every selector value. The proof covers a permitted peer schedule before each fetched instruction. It preserves the public control and address trace, the returned CPU state, and the digest.
- [x86-64 requirements](../../lean/Requirements/Discv5HashX86_64.lean) and [x86-64 equality](../../lean/Equal/Discv5HashX86_64.lean) cover the 99-byte wrapper on Linux, Windows, and macOS. The proof checks both fetched digest calls and binds their exact native code and constants.
- The x86-64 proof covers lengths 0–304 and every selector value. It allows permitted peer activity before every fetched instruction and checks the digest, ABI, memory frame, and independence of the public control, address, and modeled cost observations from the input bytes.

- [RISC-V requirements](../../lean/Requirements/Discv5HashRISCV64.lean) and [RISC-V equality](../../lean/Equal/Discv5HashRISCV64.lean) cover the Linux LP64D wrapper in Sail User mode, including lengths 0–304, unaligned input, and every selector value. The proof checks all three linked calls and both digest images, including the Keccak-256 round constants. The linked wrapper owns 102 bytes and requires a 104-byte executable extent for its final compressed return fetch.
- The RISC-V contract requires a 16-byte-aligned stack and an 8-byte-aligned digest. It accounts for the 448-byte wrapper frame and up to 928 total private stack bytes for SHA-256 or 880 for Keccak-256. It checks ABI restoration, the memory frame, the returned digest, and public control, address, and modeled cost observations under permitted peer activity before each fetched instruction.

## Function `discv5_entry_set`

Sets one key/value entry of the local record, keeping the keys sorted.

### Signature

```
discv5_entry_set(state, key, key_len, value, value_len) -> 0 or 1
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [`State`](node.md#type-state) |
| `key` | input | key_len bytes |
| `key_len` | input | u64 in a register, 1 to 16 |
| `value` | input | value_len bytes |
| `value_len` | input | u64 in a register, 0 to 64 |

### Caller must

- Supply an 8-byte aligned state with at most 16 active entries, each with a valid key and value length. The active keys must be in strictly increasing EthLib byte order.
- Lend the entry slots and count exclusively. Keep the input key, input value, stack, and linked code in stable ordinary RAM, with the writable table and private stack disjoint from the inputs and code.
- Treat the input key, active keys, occupancy, and loan geometry as public. Entry value bytes may be private.

### Function does

- Replaces the value of an entry with the same key.
- Inserts a new key in byte order: a key that is a prefix of another comes first.
- Returns 1 and changes nothing when a new key finds all 16 entries in use, else 0.

### Function never

- Writes outside the entry slots, active count, and its private stack.
- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_entry_set`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 0 or 1, not a status.
- Argument order: `state`, `key`, `key_len`, `value`, `value_len`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It verifies insertion and replacement using the EthLib ENR key order, full-table rejection, exact slot updates, and the three linked copy calls. [Expected Lean statement](../../lean/Requirements/Discv5EntrySetARM64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS with the SysV core calling convention. It verifies the same behavior, rollback and observed writes, native execution progress, and the linked copy calls. [Expected Lean statement](../../lean/Requirements/Discv5EntrySetX86_64.lean)
- `equal` covers Linux RISC-V. It verifies the EthLib key order, every slot byte and the count, rollback with stack-only writes on rejection, and trace equality for the same public inputs. It binds the three linked copy calls and bounds native retirement by 14,504 instructions. [Expected Lean statement](../../lean/Requirements/Discv5EntrySetRISCV64.lean)

## Function `discv5_record_build`

Signs the entries at the sequence number and writes the local record.

### Signature

```
discv5_record_build(state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [`State`](node.md#type-state) |

### Returns

- `DISCV5_OK` (0) publishes the signed record.
- `DISCV5_INVALID_RECORD` (4) rejects a payload over 233 bytes before signing or a completed record over 300 bytes.
- `DISCV5_INVALID_KEY` (2) rejects a zero or out-of-range private key.
- `DISCV5_NO_NONCE` (22) reports rejection of all 16 candidates.
- `DISCV5_UNRECOVERABLE_NONCE` (23) reports a selected x coordinate at least the group order.

### Caller must

- Provide exclusive, eight-byte-aligned access to the first 2096 bytes of State, with a well-formed sorted local entry table. The private key may be any 32 bytes.
- Protect the private key and stack. Keep addresses and invocation timing independent of secrets. The sequence, entries, key validity, status and published record may be public.

### Function does

- Builds [seq, k, v, ...] from the sorted entries.
- Signs Keccak-256 of that list with `crypto_secp256k1_sign` (RFC 6979 nonces, low S).
- Writes the record [signature, seq, k, v, ...] into the state.
- Leaves every state byte unchanged on failure. For payloads of 232 or 233 bytes a signing error takes precedence over the final size check.

### Function never

- Writes more than the record fields of `state` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 2176 bytes on x86-64 (return address included), 2208 bytes on ARM64, 2224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_record_build`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`.

### Proofs

The `equal` statements connect the [Lean record reference](../../lean/Reference/Discv5RecordBuild.lean) to the [pinned signer](../../lean/ImportedProofs/Secp256k1Sign/RecordSigner.lean). On success the length and encoded bytes match the signed EthLib record. Every failure preserves all 2096 state bytes, including any previous record. The size check after signing can discard a signature without publishing it.

The two executions share the public addresses, entry table, sequence, status and published record. They can differ in the key, unused bytes, stack contents and permitted peer activity. The timing model assigns costs to architectural observations. The caller protects temporary data and controls invocation timing and release of results. The loader provides the executable images, relocations and constant pools at the proved addresses, with the continuation outside the callee's borrowed regions.

- [x86-64 statement](../../lean/Requirements/Discv5RecordBuildX86_64.lean) · [ARM64 statement](../../lean/Requirements/Discv5RecordBuildARM64.lean) · [Linux RISC-V statement](../../lean/Requirements/Discv5RecordBuildRISCV64.lean)
- [Linked images and relocations](../../tests/runner/check_signing_images.py) · [Initial and updated record vectors](../../tests/runner/lean/IDVerifyVectors.lean)

## Function `discv5_set_endpoint`

Sets "ip" and "udp", or "ip6" and "udp6", from an endpoint.

### Signature

```
discv5_set_endpoint(state, endpoint) -> 0 or 1
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | [`State`](node.md#type-state) |
| `endpoint` | input | [`Endpoint`](node.md#type-endpoint) |

### Caller must

- Supply a readable endpoint and a writable, initialized table of up to 16 valid entries in ENR key order.
- Keep the endpoint, table, and private stack disjoint. Serialize access to the shared table.
- On ARM64, supply a 16-byte-aligned stack pointer with 208 private bytes for this function and its callees. The loader must keep the checked linked code and ENR key literals stable throughout the call.
- On x86-64, meet System V entry alignment and provide a readable return address and 160 private bytes below the entry stack pointer. Keep the checked linked code and ENR key literals stable throughout the call.
- On RISC-V, supply a 16-byte-aligned stack pointer with 240 private bytes for this function and its callees. Keep the checked linked code and ENR key literals stable throughout the call.

### Function does

- Sets "ip" (4 bytes) and "udp" for family 4, or "ip6" (16 bytes) and "udp6" for family 6.
- Sets no port entry for port 0, and no entry at all for another family.
- Writes a port below 256 as 1 byte, else 2 bytes.
- For a port of at least 65536, the two bytes are the low 16 bits, in big-endian order.
- Retains a successful entry update if another entry does not fit.
- Returns 1 when an entry did not fit, else 0. `discv5_record_change` restores its snapshot on failure.

### Function never

- Writes more than the entries of `state` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_set_endpoint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 0 or 1, not a status.
- Argument order: `state`, `endpoint`.

### Proofs

- ARM64 Linux, Windows, and macOS. The `equal` proof covers every table byte, partial updates, and the full `u64` port input. It checks four linked call sites and four ENR key literals, with a bound of 13,200 retired instructions and a 208-byte stack loan. Every native execution prefix preserves `x18`, including while executing linked callees. [ARM64 requirements](../../lean/Requirements/Discv5SetEndpointARM64.lean)
- x86-64 Linux, Windows, and macOS. The `equal` proof checks every table byte, partial updates, the four linked call sites and ENR key literals, and the required machine state. Every execution retires at most 13,200 instructions and uses at most 160 bytes below its entry stack pointer. [x86-64 requirements](../../lean/Requirements/Discv5SetEndpointX86_64.lean)
- RISC-V Linux. The `equal` proof checks every table byte, partial updates, the full `u64` port input, the four linked call sites and ENR key literals, and the public address trace. It proves that permitted concurrent writes preserve the execution and bounds all native execution prefixes by 29,089 retired instructions and 240 private stack bytes. [RISC-V requirements](../../lean/Requirements/Discv5SetEndpointRISCV64.lean)

## Function `discv5_owned_key`

Tells whether a key is one the core sets itself.

### Signature

```
discv5_owned_key(key, length) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | length bytes |
| `length` | input | u64 in a register |

### Caller must

- Supply readable, stable key bytes and the private stack space required by the core ABI. The linked key names and their metadata must remain readable and stable until return.

### Function does

- Returns 1 for "id", "secp256k1", "ip", "udp", "ip6" and "udp6", else 0.

### Function never

- Writes outside its private stack.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_owned_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `key`, `length`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the six owned keys, the linked byte-comparison call, the exact name and metadata tables, and the private stack frame. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5OwnedKeyARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the same key and metadata bytes, including the Mach-O archive's relocation to the names table. [Expected Lean statement](../../lean/Requirements/Discv5OwnedKeyX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It checks the linked comparator, the exact tables, and the restored private stack. The last compressed return fetch includes the first two bytes of the metadata table. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5OwnedKeyRISCV64.lean)

## Type `ByteList`

A byte string in a buffer that also states its size.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the bytes start, from the buffer start |
| 16 | `count` | u64 | Bytes in use |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and `offset` + `count` is at most `size`.
- Functions write an output `ByteList` with `offset` 24.

## Type `Enr`

The fields of a checked node record, as `discv5_enr_decode` writes them.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `node_id` | 32 bytes | Keccak-256 of the public key, x then y |
| 32 | `pubkey` | 33 bytes | The "secp256k1" value |
| 72 | `seq` | u64 | The sequence number |
| 80 | `ip4` | 4 bytes | The "ip" value |
| 88 | `udp4` | u64 | The "udp" value |
| 96 | `ip6` | 16 bytes | The "ip6" value |
| 112 | `udp6` | u64 | The "udp6" value |
| 120 | `has` | u64 | Bit 0 "ip", bit 1 "udp", bit 2 "ip6", bit 3 "udp6" |
| 128 | `count` | u64 | Key/value pairs |
| 136 | `pairs` | `EnrPair` [128] | Every pair, in record order |

### Rules

- Size: 3208 bytes (`DISCV5_ENR_SIZE`).
- A field whose bit in `has` is 0 holds zeros.

## Type `EnrPair`

Where one key and its value sit in the record bytes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key_offset` | u32 | The key bytes, from the record start |
| 4 | `key_len` | u32 | Key length |
| 8 | `value_offset` | u32 | The value bytes, or the whole encoded list |
| 12 | `value_len` | u32 | Value length |
| 16 | `value_kind` | u32 | 1 byte string, 2 list |

### Rules

- Size: 24 bytes; the last 4 are zero.

## Type `EnrScratch`

The workspace of `discv5_enr_decode`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `sig` | 64 bytes | The signature |
| 72 | `content` | 304 bytes | The signed list |
| 376 | `point` | 64 bytes | The public key, x then y |
| 440 | `hash` | 32 bytes | The hash of the signed list |
| 472 | `valid` | u64 | The signature check |
| 480 | `items` | asm-rlp `Items` | The decoded record |

### Rules

- `size` is at least `DISCV5_ENR_SCRATCH` (10240).

## Type `LocalEntry`

One key/value entry of the local record, in the state.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key_len` | u8 | 1 to 16 |
| 1 | `value_len` | u8 | 0 to 64 |
| 8 | `key` | 16 bytes | The key |
| 24 | `value` | 64 bytes | The value |

### Rules

- Size: 96 bytes.
- The state holds up to 16, sorted by key.

## Test vectors

- devp2p discv5 wire test vectors
  - File: [discv5-wire-test-vectors.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire-test-vectors.md), SHA-256 dbcb81f70bc963cad2d5b28fd7ef99e0c4b4ce4d03497f7c75d63ef752115170
- devp2p node record examples
  - File: [enr.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), SHA-256 29260bceb96e289140dc08c1336e1f26e070613664a7ec6db72fffbfb85cc58d
- go-ethereum v1.17.10 (commit 1df30b18): records, packets, handshakes and keys built with its `enr`, `enode` and `v5wire` packages
  - Files: written by [tests/generator/](../../tests/generator/) and run by [tests/runner/](../../tests/runner/)

## Results

<!-- CI generates the tick table for each function here. -->

### `discv5_enr_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_enr_text_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_local_record`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_zero`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_equal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_load_be`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_store_be`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_rlp_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_rlp_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_rlp_uint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_entry_set`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_record_build`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_set_endpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_owned_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
