# Wire protocol

Packets: mask, encrypt and decode.

## Contents

### Functions

- [`discv5_packet_decode`](#function-discv5_packet_decode): unmasks a packet and reads its header.
- [`discv5_message_decrypt`](#function-discv5_message_decrypt): opens the message of a packet.
- [`discv5_packet_encode`](#function-discv5_packet_encode): builds and masks a packet.

### Types

- [`Header`](#type-header): a packet header.
- [`NodeId`](#type-nodeid): a node ID.

### Constants

- `DISCV5_MAX_PACKET`: 1280 bytes.
- `DISCV5_MIN_PACKET`: 63 bytes.
- `DISCV5_INVALID_PACKET`: status 6.
- `DISCV5_DECRYPT_FAIL`: status 7.

## Spec

- Document: [discv5-wire.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire.md), devp2p at commit 88f1c80.
- Section: Packet Encoding, Protocol Messages.

## Function `discv5_packet_decode`

Unmasks a packet with the local node ID and reads its header.

### Signature

```
discv5_packet_decode(packet, local_id, header) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | input | [`ByteList`](enr.md#type-bytelist) |
| `local_id` | input | `NodeId` |
| `header` | output | `Header` |

### Returns

- `DISCV5_OK`: `header` holds the header.
- `DISCV5_INVALID_PACKET`: The packet breaks a rule below. `header` may be partly written.

### Caller must

- Pass a valid `ByteList` in `packet`.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Takes 63 to 1280 bytes.
- Unmasks up to 496 bytes after the IV with `crypto_aes128_ctr`: the first 16 bytes of `local_id` as key, the IV as counter.
- Takes "discv5", a version of at least 1, and an authdata size that fits the packet and 473 bytes.
- Takes at least 48 bytes after the static header for flags 0 and 2.
- Flag 0: takes 32 bytes of authdata, the source ID.
- Flag 1: takes 24 bytes of authdata, the ID nonce and the record sequence number.
- Flag 2: takes the source ID, a signature size of 64, a key size of 33, the signature, the ephemeral key, and a record of at most 300 bytes.
- Writes the unmasked IV, static header and authdata into the `header` field of `header`.
- Leaves the message sealed and the record unchecked.

### Function never

- Writes more than `header` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2552 bytes on x86-64 (return address included), 2560 bytes on ARM64, 2640 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_packet_decode` (`_discv5_packet_decode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `packet`, `local_id`, `header`.

### Reference semantics

The header decoder's Lean reference applies the pinned EthLib masking and authdata codecs under the rules above. It returns the IV, nonce, parsed authdata, and the IV followed by the unmasked static header and declared authdata. The CTR prefix theorem shows that processing the first 496 bytes after the IV gives those same header bytes as processing the full suffix. [EthLib Networking at the dependency pin](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Discv5/Packet.lean)

`Discv5.PacketDecode.reference_matches_packet` proves correspondence with the pinned `Packet.decode` under its stated common envelope policy and projects away the sealed message. The following cases illustrate the differences. Lengths refer to the packet including its IV, and all other fields are well formed.

| Packet | Header ABI | Pinned `Packet.decode` |
|---|---|---|
| Version 2, flag 0, 87 bytes, 32 bytes of authdata | Accepts | Rejects |
| Flag 1, 64 bytes, 24 bytes of authdata and one trailing byte | Accepts | Rejects |
| Flag 0, 71 bytes, 32 bytes of authdata and an empty sealed suffix | Rejects | Accepts |
| Flag 2, 63-byte signature, 33-byte key, empty record | Rejects | Accepts |
| Flag 2, 64-byte signature, 32-byte key, empty record | Rejects | Accepts |
| Flag 2, 64-byte signature, 33-byte key, 301-byte record | Rejects | Accepts |
| Flag 2, 64-byte signature, 33-byte key, 343-byte record (474 bytes of authdata) | Rejects | Accepts |

### Proofs

- ARM64 Linux, Windows, and macOS share the native AAPCS64 proof. [Requirements](../../lean/Requirements/Discv5PacketDecodeARM64.lean)
- x86-64 Linux, Windows, and macOS share the native System V AMD64 proof. [Requirements](../../lean/Requirements/Discv5PacketDecodeX86_64.lean)
- Linux RV64GC uses the LP64D ABI. The [requirements](../../lean/Requirements/Discv5PacketDecodeRISCV64.lean) cover both linked executables, all 13 calls, and the six-byte protocol literal. The [proof](../../lean/Equal/Discv5PacketDecodeRISCV64.lean) includes bounded Sail execution and the public trace under peer writes outside the borrowed ranges.

## Function `discv5_message_decrypt`

Opens the AES-128-GCM message after the header of a packet.

### Signature

```
discv5_message_decrypt(header, key, packet, message) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | input | `Header` |
| `key` | input | 16 bytes |
| `packet` | input | [`ByteList`](enr.md#type-bytelist) |
| `message` | output | [`ByteList`](enr.md#type-bytelist) |

### Returns

- `DISCV5_OK`: `message` holds the plaintext.
- `DISCV5_BUFFER_TOO_SMALL`: The room of `message` is below the plaintext.
- `DISCV5_DECRYPT_FAIL`: The sealed bytes are fewer than 17 or more than 1304, or the tag does not match.

### Caller must

- Pass the `header` that `discv5_packet_decode` wrote for `packet`.
- Set the `size` field of `message`.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Opens the bytes after the header with `crypto_aes128_gcm_ad`: the header nonce, and the unmasked header as associated data.

### Function never

- Writes more than `message` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 2920 bytes on x86-64 (return address included), 2944 bytes on ARM64, 3024 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_message_decrypt` (`_discv5_message_decrypt` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `header`, `key`, `packet`, `message`.

### Proofs

- The [x86-64 requirements](../../lean/Requirements/Discv5MessageDecryptX86_64.lean) and
  [ARM64 requirements](../../lean/Requirements/Discv5MessageDecryptARM64.lean) cover
  Linux, Windows, and macOS. They bind the exact Copy and AES-128-GCM OPEN proofs
  and use the pinned EthLib message codec.
- The [RISC-V requirements](../../lean/Requirements/Discv5MessageDecryptRISCV64.lean)
  cover Linux LP64D. They check the linked wrapper, Copy, and transitive AES OPEN
  routines under Sail Linux User-mode execution.
- `discv5_on_datagram` establishes the matching header and packet by successful
  packet decode before dispatch to `discv5_on_message_packet` or
  `discv5_on_handshake`. The [decoded call adapter](../../lean/ImportedProofs/Discv5MessageDecrypt/DecodedCall.lean)
  derives the framing bounds from successful matching decode. Within those
  bounds, the wrapper can reject a short sealed message, reject authentication,
  report insufficient output space, or publish authenticated plaintext. The
  overlong guard is unreachable for this caller contract. Output bytes remain
  unchanged on failure.
- The timing statement permits the caller's addresses and lengths and the
  public success decision. It checks identical instruction and access traces
  when those public values agree, with independently compatible peer schedules.

## Function `discv5_packet_encode`

Builds a packet from a header, seals its message, and masks the header.

### Signature

```
discv5_packet_encode(header, dest_id, key, message, packet) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | state | `Header`: the function writes its `header` field |
| `dest_id` | input | `NodeId` |
| `key` | input | 16 bytes |
| `message` | input | [`ByteList`](enr.md#type-bytelist) |
| `packet` | output | [`ByteList`](enr.md#type-bytelist) |

### Returns

- `DISCV5_OK`: `packet` holds the packet.
- `DISCV5_BUFFER_TOO_SMALL`: The room of `packet` is below the packet.
- `DISCV5_INVALID_PACKET`: The flag is above 2, the record passes 300 bytes, or the packet would pass 1280 bytes.

### Caller must

- Set the IV, nonce, flag and the authdata fields of the flag in `header`.
- Provide the actual accessible sizes of the buffers. Set the packet size word to its extent, with at least eight bytes for that word. A 1304-byte packet buffer suffices for any valid packet.
- Use the declared ByteList offset and count for the message and any handshake record. The embedded record has a 324-byte extent. A handshake count over 300 is rejected before its offset or payload is used.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.
- Keep the inputs, code, dispatch targets and constants stable. Give the invocation exclusive access to the header, packet and private stack until it returns. Concurrent callers may share read-only inputs and code.
- Provide ordinary memory and a valid ABI return path. Establish the target-specific execution and timing assumptions in the linked requirements, including the imported AES routines. On Linux RISC-V the mappings and permissions must cover the selected relaxed image in user mode.
- Treat the flag, lengths, offsets, capacity, addresses and linked layout as public. Keep secret data out of preparation and invocation timing. Disclose only the returned status and defined result fields. Keep the key, plaintext, unused room, temporary stack contents and volatile registers private.

### Function does

- Makes every check before its first write, so a failure leaves `header` unchanged.
- Writes the unmasked header (IV, "discv5", version 1, flag, nonce, authdata size, authdata) into the `header` field of `header`.
- Seals `message` with `crypto_aes128_gcm_ae` under `key`, the nonce, and the unmasked header as associated data, except for flag 1.
- Masks the header after the IV with `crypto_aes128_ctr`: the first 16 bytes of `dest_id` as key, the IV as counter.

### Function never

- Writes more than `packet`, the `header` field of `header` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 3976 bytes on x86-64 (return address included), 3984 bytes on ARM64, 4064 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_packet_encode` (`_discv5_packet_encode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `header`, `dest_id`, `key`, `message`, `packet`.

### Proofs

The [reference](../../lean/ImportedProofs/Discv5PacketEncodeReference.lean) uses the pinned EthLib packet encoder. Each statement includes the two byte helpers, AES-CTR header masking, AES-GCM sealing and the public instruction and memory trace. The timing guarantee is relative to the stated instruction cost model.

- [ARM64 requirements](../../lean/Requirements/Discv5PacketEncodeARM64.lean) cover the AAPCS64 core on Linux, Windows and macOS.
- [x86-64 requirements](../../lean/Requirements/Discv5PacketEncodeX86_64.lean) cover the System V AMD64 core on Linux, Windows and macOS.
- [RISC-V requirements](../../lean/Requirements/Discv5PacketEncodeRISCV64.lean) cover both relaxed Linux RV64GC executables under LP64D.

## Type `Header`

A packet header, as `discv5_packet_decode` writes it and `discv5_packet_encode` reads it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `iv` | 16 bytes | The masking IV |
| 16 | `nonce` | 12 bytes | The message nonce |
| 32 | `flag` | u64 | 0 message, 1 WHOAREYOU, 2 handshake |
| 40 | `src_id` | 32 bytes | Flags 0 and 2 |
| 72 | `id_nonce` | 16 bytes | Flag 1 |
| 88 | `enr_seq` | u64 | Flag 1 |
| 96 | `signature` | 64 bytes | Flag 2 |
| 160 | `eph_key` | 33 bytes | Flag 2 |
| 200 | `record` | `ByteList` of 324 bytes | Flag 2; `count` 0 for none |
| 528 | `header` | `ByteList` of 536 bytes | The unmasked IV, static header and authdata |

### Rules

- Size: 1064 bytes (`DISCV5_HDR_SIZE`).

## Type `NodeId`

A node ID: 32 bytes, Keccak-256 of the public key.

### Rules

- Its first 16 bytes are the masking key of packets to the node.

## Test vectors

- devp2p discv5 wire test vectors
  - File: [discv5-wire-test-vectors.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire-test-vectors.md), SHA-256 dbcb81f70bc963cad2d5b28fd7ef99e0c4b4ce4d03497f7c75d63ef752115170
- devp2p node record examples
  - File: [enr.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), SHA-256 29260bceb96e289140dc08c1336e1f26e070613664a7ec6db72fffbfb85cc58d
- go-ethereum v1.17.10 (commit 1df30b18): records, packets, handshakes and keys built with its `enr`, `enode` and `v5wire` packages
  - Files: written by [tests/generator/](../../tests/generator/) and run by [tests/runner/](../../tests/runner/)

## Results

<!-- CI generates the tick table for each function here. -->

### `discv5_packet_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `discv5_message_decrypt`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `discv5_packet_encode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
