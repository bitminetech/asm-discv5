# ARM64 identity verification

This model describes the identity verification wrapper and its linked callees on Linux, Windows, and macOS.

## Source

- The Lean model specifies the linked instruction words for each supported layout, the domain address, and the four Copy, one Hash, and one secp256k1 verifier destinations. The wrapper executes in the pinned ARM64 ISA model. [Image model](../../lean/Models/Discv5IDVerifyARM64.lean) · [Shared ISA model and artifact assumptions](byte-helpers.md)
- The entry requires the linked bytes and ordinary RAM permissions. The proof follows the linked calls through their checked native bodies and returns to the first arrival at the ABI continuation. [Entry and borrow scope](../../lean/Proofs/Discv5IDVerifyARM64Frame.lean) · [Expected claim](../../lean/Requirements/Discv5IDVerifyARM64.lean)
- Used by [`discv5_id_verify`](../reference/handshake.md#function-discv5_id_verify).

## Assumptions

- The deployed loader maps the verified layout at its linked addresses plus the same image slide. It keeps the wrapper and callee code executable and immutable, and keeps the domain and required tables readable and immutable. The checker trusts LLVM's extraction of symbol addresses, bytes, and fixups and checks the supported relocations and load mappings for both linked binaries on each OS. [ARM64 image checker](../../tests/runner/check_id_verify_arm64.py)
- The caller provides the core ABI arguments and a 16-byte-aligned stack at entry. The inputs and linked images are shared read-only. Only the output word and borrowed stack can be written by the call. Permitted peer writes are to ordinary RAM outside the borrow scope. [Caller contract](../reference/handshake.md#function-discv5_id_verify)
- The executable continuation belongs to the caller and lies outside the call's code, data, and stack extents. This lets the first-return proof distinguish the continuation from internal return sites reached while executing the wrapper or a callee. The assembly handshake handler uses a separate caller instruction immediately after its direct call. [First-return proof](../../lean/Proofs/Discv5IDVerifyARM64Complete.lean) · [ARM64 caller](../../asm/core/arm64/discv5.s#L4008)
- A physical timing claim relies on the deployment's public cost model for the pinned ISA's instruction and data observations. [Shared timing assumptions](byte-helpers.md#assumptions)
