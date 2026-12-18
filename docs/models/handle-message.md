# Message dispatcher proof boundary

The [reference](../../lean/Reference/Discv5HandleMessage.lean) uses the pinned EthLib Discovery v5 message type, request ID limit and RLP decoder. The common envelope check precedes the message-specific checks. A valid envelope does not establish that the remaining fields form a valid message.

The external caller establishes the ABI, initial buffer extents, transport data and ownership described in the [function requirements](../reference/node.md#function-discv5_handle_message). It supplies a loaded program, stable code mappings, platform features, disjoint private data and valid machine access grants through each call and return. The dispatcher proofs establish the copies, decoder input, decoded table, request ID, handler selection, callee entries, return paths and bounds. Handler proofs account for effects on state and the action queue. No new OS primitive is assumed.

The architecture-level timing model charges the public instruction and address observations of the wrapper and its children. The RISC-V decoder uses its user-mode projection from Sail, including modeled peer writes. The Nodes handler uses its nested timing relation. The external application protects secret data and temporary storage and controls invocation timing and release of permitted results. The claims exclude speculation and hardware timing outside the declared models.

## Trusted artifact checks

- The [dispatcher checker](../../tests/runner/check_handle_message_images.py) trusts LLVM archive, symbol, section, disassembly, relocation and loader metadata extraction, Python's byte handling and SHA-256 implementation, and the pinned ISA and assembler models. The [shared checker](../../tests/runner/check_byte_helper_images.py) checks executable mappings and excludes load fixups over the caller and decoder.
- The checker compares the archive member and each linked runner and node with the exported Lean image. It checks the eight local calls, the separate decoder relocation, and the pinned decoder bytes. RISC-V archive verification accounts for the nine relaxed calls and the resulting branch displacements. Linked call and decoder image obligations are checked in Lean.
- The deployed loader must preserve the checked relative layout and code bytes under a common slide. Runtime rebinding, trampolines and executable text modification are outside this contract.
