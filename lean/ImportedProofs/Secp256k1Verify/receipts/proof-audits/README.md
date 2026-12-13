# Verification theorem audits

The candidate builds used Lean 4.29.1 with warnings treated as errors. The three candidate source manifests identify the exact verifier inputs. Each source delta lists every changed or additional candidate module relative to its independent requirements closure. The x86-64 and RV64 changes add replay witnesses and public trace proofs. Each callable statement and its transitive semantic dependencies are checked against the corresponding independent build. The x86-64 build compiled 92 imports in an empty verifier object directory, then compiled the corrected final module against those same imports. The primary host retains the original build log and the successful module list.

| ISA | Candidate proof commit | Independent requirements commit | Full independent source manifest SHA-256 |
| --- | --- | --- | --- |
| ARM64 | `e511378a463f77ca55c481c438283ee16003cfeb` | `b3b764cf5fa01774f41f9d026eac11dc927d9d6a` | `c369e959ca93b725223aaa458c33a15020c8bcd369f0e5fb8ad2de91e2fe3ff3` |
| RV64 | `4b6d5c0905902d82f83d0579fa982a18e60135a3` | `eb1ff450073f6e9acf39008982a49a684302806a` | `58012f5f239b715e9e424229cc45f2cacedbe66bf260ff904d4bfbb301e9f788` |
| x86-64 | `f9d6f61d045cf5aa21c9315e7f8eb86fbba06c14` | `6c61cb5b6d2335f7093f01d5f82fd53c92ea1547` | `ed97d488d5aaf870415ce6663cfe29920ac1e611f9f2b4a45a9fecb0cb599cb9` |

The expected modules were built in separate object directories with disjoint verifier paths. The audited requirements source lists here select the verifier files from each complete independent manifest. The complete manifests, build logs and search path records remain beside the independent trees on the primary host under `~/asm-discv5-fv-01a259f9/expected/verify-<requirements-commit>/`.

| ISA | Independent build log SHA-256 | Independent search path SHA-256 |
| --- | --- | --- |
| RV64 | `9db9c25c9e7e55c4be643f3be54019fabbe29d25b86cc5654442db44ea983a68` | `dca1c4b4f24d39e877dddb3796d6823be059a98f2115179feccdaac56348b04b` |
| x86-64 | `6d2dc732ec350305c3144acbe45b72c6e1b6bb2a1653219a90806cbd34d10d01` | `ced7fe2467fdcf0c3583c8b98184be75c779e5072a1ae8409d8faa2225d28ec4` |

The kernel receipts record recursive replay from a fresh kernel environment. The statement, axiom and kernel checks use the independently checked [audit implementation](../../../Secp256k1Decompress/AuditPinned.lean) with SHA-256 `f3d496ccf56266c200efee16ffc5d47266e027de53f1de459ed0f9e53bfbfc79`. The primary host replay implementation is `import-decompress/ReplayCheckpoint.lean` with SHA-256 `a0414a83f071efb9e3dc5300a584b4a8c754f0458eff6cf31e52ca72f2621ecb`.
