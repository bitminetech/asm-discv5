# Receiving a Discovery v5 handshake

The [reference](../../lean/Reference/Discv5OnHandshake.lean) combines challenge selection, record and identity checks, key derivation, authenticated decryption and message handling. It uses the pinned EthLib identity and packet definitions through the same checked providers as those services. The [function contract](../reference/node.md#function-discv5_on_handshake) assigns the external caller its entry obligations.

## Entry and return

The caller establishes the scratch and state layouts, pointer validity, ownership, stack space, code mappings, CPU profile, packet decoding witness and coherent table views. The handler directory must remain valid across the routing changes allowed by the reference. The host supplies platform and permission facts at reached instructions. The wrapper proofs establish the actual arguments, bounds and memory loans to the eleven callees at twelve sites. Two calls copy the sender and recipient IDs.

The synchronous call returns no status. A failed handshake can still clear expired timestamps. The [pending state](../../lean/ImportedProofs/Discv5OnHandshake/Pending.lean) records the resulting timestamps and preservation of the rest of the state and action queue. Successful authentication installs the responder session before challenge consumption. A supplied record goes through node admission before dispatch. The selected handler accounts for any queue effects. The queue owner retains delivery obligations after return.

The [call plan](../../lean/ImportedProofs/Discv5OnHandshake/Plan.lean) has at most 37 segments and 11 child invocations on one path. The local bounds are 101 ARM64, 92 x86-64 and 132 RISC-V instructions. Each child has its own budget in the sum. The wrapper uses 96, 64 and 112 bytes of stack respectively, including the incoming x86-64 return address.

## Confidentiality

The [public inputs](../../lean/ImportedProofs/Discv5OnHandshake/Visible.lean) include packet length, associated header, recipient, selected challenge and peer lookup, reached challenge bytes and peer key. The comparisons also fix public code and buffer addresses, the parser CPU context and public transport allocation, search and replacement tests, and the reached handler's public inputs. The caller prepares the entire ENR transport allocation as public data, including unused room. The key validity and authentication decisions are permitted disclosures. Accepted plaintext enters the trusted handler policy. Derived keys remain private in the [decision projection](../../lean/ImportedProofs/Discv5OnHandshake/PublicDecision.lean).

The proof pairs actual executions and charges their public architectural observations. Auxiliary reports for x86-64 and RISC-V record parsing describe the same physical returns and instruction counts. The RISC-V signature comparison supplies a common access report for the same two physical runs and logical results. Costs use the certified reports. The caller protects scratch, registers, rejected outputs and stack and controls invocation timing and publication. The model assumes the target timing profile and does not cover speculation or other physical side channels.

## Deployment and trusted tools

The [image checker](../../tests/runner/check_equal_images.py) and [archive checker](../../tests/runner/check_byte_helper_images.py) use LLVM symbol, archive, section, disassembly, relocation and loader metadata, Python byte processing and SHA-256. The loader preserves the checked code and relative call destinations without interposition. RISC-V uses the fixed runner and node addresses and accounts for all twelve call relaxations. Its 414-byte body needs 416 readable instruction bytes, including the trailing alignment instruction. The joint proof environment includes the pinned record, identity and packet providers. The [overlay checker](../../tests/runner/lean/CheckImportedOverlay.lean) checks imported AES-GCM declarations against the supplier.
