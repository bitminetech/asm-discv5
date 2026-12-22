# Node

The node: table, sessions, lookups, step.

## Contents

### Functions

- [`discv5_init`](#function-discv5_init): starts a node.
- [`discv5_step`](#function-discv5_step): runs the node on events.
- [`discv5_random`](#function-discv5_random): reads bytes from the DRBG.
- [`discv5_reseed`](#function-discv5_reseed): reseeds the DRBG.
- [`discv5_log_distance`](#function-discv5_log_distance): measures the log distance of two node IDs.
- [`discv5_action`](#function-discv5_action): adds an action.
- [`discv5_send_packet`](#function-discv5_send_packet): adds a SEND action.
- [`discv5_enr_endpoint`](#function-discv5_enr_endpoint): reads the UDP endpoint of a record.
- [`discv5_session_find`](#function-discv5_session_find): finds a session.
- [`discv5_session_put`](#function-discv5_session_put): stores a session.
- [`discv5_challenge_find`](#function-discv5_challenge_find): finds a WHOAREYOU sent.
- [`discv5_challenge_new`](#function-discv5_challenge_new): makes a WHOAREYOU.
- [`discv5_send_whoareyou`](#function-discv5_send_whoareyou): sends a WHOAREYOU.
- [`discv5_request_find`](#function-discv5_request_find): finds a request by nonce.
- [`discv5_request_match`](#function-discv5_request_match): matches a response to a request.
- [`discv5_bucket`](#function-discv5_bucket): gives the bucket of a node ID.
- [`discv5_node_find`](#function-discv5_node_find): finds a node in the table.
- [`discv5_node_count`](#function-discv5_node_count): counts a bucket.
- [`discv5_ip_lan`](#function-discv5_ip_lan): tests for a local network address.
- [`discv5_prefix_equal`](#function-discv5_prefix_equal): compares the first bits of two addresses.
- [`discv5_ip_fits`](#function-discv5_ip_fits): checks the IP limits.
- [`discv5_node_add`](#function-discv5_node_add): adds a node to the table.
- [`discv5_node_remove`](#function-discv5_node_remove): removes a node from the table.
- [`discv5_msg_finish`](#function-discv5_msg_finish): finishes a message.
- [`discv5_send_message`](#function-discv5_send_message): sends a message.
- [`discv5_emit_record`](#function-discv5_emit_record): adds a RECORD action.
- [`discv5_emit_found`](#function-discv5_emit_found): adds a NODE_FOUND action.
- [`discv5_emit_done`](#function-discv5_emit_done): adds a LOOKUP_DONE action.
- [`discv5_request_message`](#function-discv5_request_message): writes a request message.
- [`discv5_request_start`](#function-discv5_request_start): starts a request.
- [`discv5_request_end`](#function-discv5_request_end): ends a request.
- [`discv5_requests_resend`](#function-discv5_requests_resend): resends waiting requests.
- [`discv5_candidate_find`](#function-discv5_candidate_find): finds a lookup candidate.
- [`discv5_closer`](#function-discv5_closer): compares distances to a target.
- [`discv5_candidate_insert`](#function-discv5_candidate_insert): adds a lookup candidate.
- [`discv5_lookup_distances`](#function-discv5_lookup_distances): picks the distances to ask.
- [`discv5_lookup_advance`](#function-discv5_lookup_advance): moves a lookup on.
- [`discv5_lookup_start`](#function-discv5_lookup_start): starts a lookup.
- [`discv5_msg_field`](#function-discv5_msg_field): finds a field of the message.
- [`discv5_item_uint`](#function-discv5_item_uint): reads a number field.
- [`discv5_handle_message`](#function-discv5_handle_message): handles a decrypted message.
- [`discv5_reply`](#function-discv5_reply): sends a response.
- [`discv5_reqid_out`](#function-discv5_reqid_out): writes the request ID back.
- [`discv5_on_ping`](#function-discv5_on_ping): answers PING.
- [`discv5_on_pong`](#function-discv5_on_pong): takes PONG.
- [`discv5_on_talkreq`](#function-discv5_on_talkreq): answers TALKREQ.
- [`discv5_result_record`](#function-discv5_result_record): gives a FINDNODE result record.
- [`discv5_nodes_send`](#function-discv5_nodes_send): sends one NODES packet.
- [`discv5_nodes_pack`](#function-discv5_nodes_pack): packs NODES packets.
- [`discv5_on_findnode`](#function-discv5_on_findnode): answers FINDNODE.
- [`discv5_nodes_record`](#function-discv5_nodes_record): takes one record of NODES.
- [`discv5_on_nodes`](#function-discv5_on_nodes): takes NODES.
- [`discv5_on_message_packet`](#function-discv5_on_message_packet): takes a message packet.
- [`discv5_on_whoareyou`](#function-discv5_on_whoareyou): answers WHOAREYOU.
- [`discv5_on_handshake`](#function-discv5_on_handshake): takes a handshake packet.
- [`discv5_on_datagram`](#function-discv5_on_datagram): takes a datagram.
- [`discv5_on_add_node`](#function-discv5_on_add_node): takes ADD_NODE.
- [`discv5_record_change`](#function-discv5_record_change): takes SET_ENDPOINT or SET_ENTRY.
- [`discv5_timers`](#function-discv5_timers): runs the timers.
- [`discv5_wakeup`](#function-discv5_wakeup): adds the WAKEUP action.

### Types

- [`Config`](#type-config): the input of discv5_init.
- [`Tick`](#type-tick): the time and fresh random bytes.
- [`Endpoint`](#type-endpoint): an IP address and UDP port.
- [`State`](#type-state): the node.
- [`NodeSlot`](#type-nodeslot): a slot of the node table.
- [`Session`](#type-session): established keys.
- [`ChallengeSlot`](#type-challengeslot): a WHOAREYOU sent.
- [`Request`](#type-request): a request waiting for an answer.
- [`Lookup`](#type-lookup): a running lookup.
- [`Candidate`](#type-candidate): a lookup candidate.
- [`StepScratch`](#type-stepscratch): the workspace of a step.
- [`EventList`](#type-eventlist): the events of a step.
- [`ActionList`](#type-actionlist): the actions of a step.
- [`DatagramEvent`](#type-datagramevent): event 1: a received datagram.
- [`AddNodeEvent`](#type-addnodeevent): event 2: a record to add.
- [`LookupEvent`](#type-lookupevent): event 3: start a lookup.
- [`SetEndpointEvent`](#type-setendpointevent): event 4: the local endpoint.
- [`SetEntryEvent`](#type-setentryevent): event 5: a local record entry.
- [`OpenedEvent`](#type-openedevent): event 6: the socket result.
- [`SentEvent`](#type-sentevent): event 7: a send result.
- [`IdleEvent`](#type-idleevent): event 8: no datagram.
- [`SendAction`](#type-sendaction): action 1: send a datagram.
- [`NodeFoundAction`](#type-nodefoundaction): action 2: a record found.
- [`LookupDoneAction`](#type-lookupdoneaction): action 3: a lookup ended.
- [`EndpointAction`](#type-endpointaction): action 4: what a node saw.
- [`RecordAction`](#type-recordaction): action 5: the new local record.
- [`WakeupAction`](#type-wakeupaction): action 6: the next call.

### Constants

- `DISCV5_STATE_SIZE`: the size of `State`.
- `DISCV5_SCRATCH_SIZE`: the scratch of a step.
- `DISCV5_ACTIONS_BASE`: action room for a step.
- `DISCV5_ACTIONS_PER_EVENT`: action room for each event.
- `DISCV5_INVALID_EVENT`: status 3.

## Spec

- Document: [discv5-theory.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-theory.md) and [discv5-wire.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire.md), devp2p at commit 88f1c80.
- Section: Node Table, Lookup, Sessions, Protocol Messages.
- Parameters (`DISCV5_K`, `DISCV5_ALPHA`, timeouts and limits) follow go-ethereum v1.17.10 `p2p/discover`.

## Integration

| Item | Value |
|---|---|
| Startup | `discv5_shell_clock` gives the time and entropy for `discv5_init`; `discv5_shell_open` binds the socket |
| Event loop | The application owns it: it calls `discv5_step` with a fresh tick and the events since the last step |
| Actions | After a step returns 0, the application performs each SEND with `discv5_shell_send` and passes the SENT events to the next step |
| Wakeup | The application waits with `discv5_shell_receive` until the WAKEUP time or a datagram, and passes the event to the next step |
| Action room | `DISCV5_ACTIONS_BASE` + events × `DISCV5_ACTIONS_PER_EVENT` bytes after the 24-byte header |
| Bootnodes, lookups, record | ADD_NODE, LOOKUP, SET_ENDPOINT and SET_ENTRY events; NODE_FOUND, LOOKUP_DONE, ENDPOINT and RECORD actions |
| IP limits of the node table | The `discv5_init` config sets them: [Config](#type-config); all zero turns them off |
| Shutdown | `discv5_shell_close` |
| Concurrency | One thread at a time for a state and its shell context |

## Function `discv5_init`

Starts a node: its keys, its record and its timers.

### Signature

```
discv5_init(config, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | `Config` |
| `state` | output | `State` |

### Returns

- `DISCV5_OK`: `state` holds the node.
- `DISCV5_INVALID_KEY` (2) means the private key is zero or at least n.
- `DISCV5_NO_NONCE` (22) and `DISCV5_UNRECOVERABLE_NONCE` (23) report the [record signing failures](enr.md#function-discv5_record_build).
- All failures leave every byte of `state` unchanged.

### Caller must

- Pass a `state` of `DISCV5_STATE_SIZE` bytes.
- Pass 32 random bytes in `entropy`.
- Protect the private key, entropy, stack and state. Keep invocation timing and addresses independent of secrets. The status, public key, node ID, signed record and configuration other than the private key and entropy may be public.
- Pass a sequence number of at least 1.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Stages the first 2096 bytes on the stack, starting with zeroes, and stores the key pair and the node ID there.
- Publishes that prefix and zeroes the remaining state only after the initial record is signed.
- Seeds the DRBG with the entropy.
- Sets "id" = "v4", "secp256k1", and the address and port entries of the config.
- Keeps the IP limit fields of the config; a subnet length above the address size counts as the address size, and a nonzero `limit_lan` as 1.
- Signs the record at the sequence number.
- Sets the first liveness check one interval after `now`.

### Function never

- Writes more than `state` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- `state` holds the private key and the DRBG key.

### Limits

- Stack: 6392 bytes on x86-64 (return address included), 6496 bytes on ARM64, 6608 bytes on RISC-V, callees included.

### ABI

- Role: L2.
- Symbol: `discv5_init` (`_discv5_init` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `state`.

### Proofs

The [Lean reference](../../lean/Reference/Discv5Init.lean) describes the key
check, entropy seed, initial record and publication. The two-run statements
compare calls with the same public configuration, status, public key result,
node ID and published record. The private key and entropy may differ.
On failure the entire previous state is preserved.

- [ARM64 expected statement](../../lean/Requirements/Discv5InitARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5InitX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5InitRISCV64.lean) for Linux.

## Function `discv5_step`

Runs the node on a list of events at a time, and writes the actions that follow.

### Signature

```
discv5_step(state, tick, events, scratch, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `State` |
| `tick` | input | `Tick` |
| `events` | input | `EventList` |
| `scratch` | scratch | `StepScratch` |
| `actions` | output | `ActionList` |

### Returns

- `DISCV5_OK`: The events are handled and `actions` holds the actions, WAKEUP last.
- `DISCV5_BUFFER_TOO_SMALL`: `scratch` is below `DISCV5_SCRATCH_SIZE`, or the room of `actions` is below `DISCV5_ACTIONS_BASE` + events × `DISCV5_ACTIONS_PER_EVENT`. `state` is unchanged.
- `DISCV5_INVALID_EVENT`: An event breaks the rules of its kind. `state` is unchanged.

### Caller must

- Pass a state from `discv5_init` or an earlier step.
- Set the `size` fields of `scratch` and `actions`.
- Pass a `now` that never goes back, and 32 fresh random bytes, in `tick`.
- Call again by the time of the WAKEUP action, with the events that arrived.
- Keep every output and scratch buffer apart from the inputs and from each other.
- Pass buffers that start at a multiple of 8.

### Function does

- Checks the scratch, every event and the action room before it changes anything.
- Takes the time: the larger of `now` and the last time.
- Reseeds the DRBG: its key becomes SHA-256(key || entropy).
- Handles the events in order. A datagram that does not decode, and a shell result, change nothing.
- Ends requests past their deadline, checks one due table member every second, starts the refresh lookup when due, and moves lookups on.
- Writes WAKEUP last, with the earliest of the next check, the next refresh and the request deadlines.

### Function never

- Writes more than `state`, `scratch`, `actions` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Every action in `actions` is for the shell to perform after the call returns 0.
- `scratch` holds session keys after the call.

### Limits

- Stack: 4616 bytes on x86-64 (return address included), 4848 bytes on ARM64, 5072 bytes on RISC-V, callees included.
- Events: as many as fit the action room the caller gives.
- Node table: 442 slots; sessions: 256; challenges: 32; requests: 32; lookups: 4.

### ABI

- Role: L2.
- Symbol: `discv5_step` (`_discv5_step` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `tick`, `events`, `scratch`, `actions`.

### Proofs

The Lean reference covers [validation](../../lean/Reference/Discv5StepValidation.lean),
[event parsing](../../lean/Reference/Discv5StepEvents.lean),
[dispatch](../../lean/Reference/Discv5StepDispatch.lean) and
[publication](../../lean/Reference/Discv5StepCommit.lean). The caller supplies
separate, mapped buffers and stack space, keeps scratch private and maintains
the loader, access and ABI conditions at each reached service boundary.
The two runs agree on public addresses, capacities, event bytes and clocks.
They also agree on the public inputs and permitted disclosures of each
service they reach. The key and entropy may differ. The comparison covers
Step's instruction and memory traces and the paired service calls. Timing
is measured by costs on the trace and excludes host scheduling.

The [stack checker](../../tests/runner/check_step_stack.py) follows direct
calls and branch paths in both linked programs. Its decoding of LLVM
disassembly and accounting of stack adjustments are trusted. Lean checks
the extracted caller depths and callee peaks against the
[stack profile](../../lean/ImportedProofs/Secp256k1Sign/StepDepth.lean).

- [ARM64 expected statement](../../lean/Requirements/Discv5StepARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5StepX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5StepRISCV64.lean) for Linux.

## Function `discv5_random`

Writes n bytes from the DRBG of the state.

### Signature

```
discv5_random(state, out, n) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `State` |
| `out` | output | n bytes |
| `n` | input | u64 in a register |

### Caller must

- Keep the 32-byte key readable and stable. Grant read and write access to
  the adjacent 8-byte counter. Grant write access to the entire output,
  with the key, counter and output in separate ranges.
- On x86-64, enter with SysV AMD64 stack alignment and a canonical readable
  return address. Reserve 664 writable and readable stack bytes below RSP,
  disjoint from the state, output, and loaded code.
- On RISC-V Linux, enter in User mode with the LP64D ABI, a 16-byte-aligned
  stack pointer and a halfword-aligned return address. Align the state to
  8 bytes. Reserve 688 readable and writable bytes of ordinary stack RAM
  below SP for the 208-byte wrapper and 480-byte SHA-256 frame.
- On RISC-V Linux, keep the reserved stack, key and counter, output, and
  executable ranges disjoint. Keep their virtual-to-physical mappings
  stable throughout the call. Writable bytes must have exclusive physical
  backing within the locations observed by the call. Peer writes may
  target ordinary RAM outside those locations and the caller's write loan.

### Function does

- Writes SHA-256(key || counter) blocks, the counter 8 bytes little endian, and adds 1 to the counter for each block.

- Writes exactly n bytes, including a partial final block. The counter
  wraps modulo 2^64. An empty request leaves the counter unchanged.

### Function never

- Writes more than `out`, the DRBG counter and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 192 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_random`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `state`, `out`, `n`.

### Proofs

- The x86-64 requirements bind the 183-byte Random entry and its direct
  scalar SHA-256 call in Linux, Windows, and macOS. The private stack
  comprises the 152-byte wrapper, the nested return slot, and the
  504-byte SHA-256 frame. The proof checks the exact operand trace, output,
  and counter through arbitrary compatible peer prefixes.
  [x86-64 requirements](../../lean/Requirements/Discv5RandomX86_64.lean)
- The ARM64 requirements bind the 184-byte AAPCS64 entry and its direct
  SHA-256 and Copy calls in Linux, Windows, and macOS. The 608-byte stack
  allocation includes the wrapper's saved registers and scratch space and
  the nested SHA-256 frame. The proof covers the exact instruction and
  address trace through arbitrary compatible peer prefixes. The public
  trace is independent of the DRBG key and counter.
  [ARM64 requirements](../../lean/Requirements/Discv5RandomARM64.lean)
- The RISC-V Linux requirements bind the 162-byte archive caller and
  the 154-byte linked caller plus its final fetch halfword. They check
  the exact relaxed calls to SHA-256 and Copy in both runner and node,
  and verify output bytes, the wrapping counter, ABI restoration, and
  the public trace through arbitrary compatible peer prefixes.
  [RISC-V requirements](../../lean/Requirements/Discv5RandomRISCV64.lean)

## Function `discv5_reseed`

Mixes 32 entropy bytes into the DRBG key.

### Signature

```
discv5_reseed(state, entropy) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `State` |
| `entropy` | input | 32 bytes |

### Caller must

- Provide a live state and 32 stable readable entropy bytes disjoint from that
  state. The key at state offset 112 must be readable and writable.
- On ARM64, align the state to 8 bytes and SP to 16 bytes. Reserve 608 bytes
  of ordinary stack RAM below the entering SP for the wrapper and SHA-256.
  Keep the state and reserved stack disjoint from each other and both linked
  executable images. Keep the entropy outside the reserved stack.
- On x86-64, enter with the SysV AMD64 stack alignment and a readable return
  address. Reserve 664 bytes of ordinary stack RAM below the entering RSP.
  Keep the state, entropy and stack outside the two executable images and
  keep the stack separate from the state and entropy.

### Function does

- Sets the key to SHA-256(key || entropy).

### Function never

- Writes outside the DRBG key and the stack reserved for this call.
- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 192 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_reseed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `state`, `entropy`.

### Proofs

- ARM64 Linux, Windows, and macOS requirements bind the 136-byte caller and
  exact `crypto_sha256` target, including its constant pools.
  [ARM64 requirements](../../lean/Requirements/Discv5ReseedARM64.lean)
- x86-64 Linux, Windows, and macOS requirements bind the 147-byte caller
  and exact scalar SHA-256 image, including its constants. The proof covers
  the internal SysV call convention on all three targets. The 664 bytes
  below RSP include the wrapper's 152 bytes, the nested call's 8-byte
  return slot, and the SHA-256 callee's 504 bytes.
  [x86-64 requirements](../../lean/Requirements/Discv5ReseedX86_64.lean)
- RISC-V Linux requirements bind the 128-byte relocatable caller, both relaxed
  calls in the 120-byte runner and node callers, and the exact Copy and
  SHA-256 images. The proof checks Linux User-mode translation and execution
  with a 208-byte wrapper and a further 480 bytes for SHA-256. It uses the
  independently pinned SHA-256 call path and the registered Copy theorem.
  [RISC-V requirements](../../lean/Requirements/Discv5ReseedRISCV64.lean)
- Each wrapper stages the SSZ ByteList header and the exact 64 input bytes.
  On ARM64 the 192-byte wrapper uses 416 further bytes for SHA-256.
- Every fetched instruction and data access is checked against the active
  permissions and the call's borrow. Under permitted peer interference,
  the complete call preserves the serial ABI, digest, and trace. Each call
  instruction preserves unrelated peer memory and platform state.
- Public trace inputs are the state and entropy addresses, entering SP,
  return PC, and linked placement. The input bytes are secret. The modeled
  timing result charges any fixed cost per PC and address observation.


## Function `discv5_log_distance`

Gives the log distance of two node IDs.

### Signature

```
discv5_log_distance(a, b) -> distance
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `NodeId` |
| `b` | input | `NodeId` |

### Caller must

- Keep both 32-byte node IDs readable and stable through return. The read-only extents may overlap.
- Treat the addresses and contents of the IDs as public. The IDs are derived from public keys. [Node ID definition](wire.md#type-nodeid)

### Function does

- Returns 0 for equal IDs, else 256 minus the leading zero bits of a XOR b.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_log_distance`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the distance, not a status.
- Argument order: `a`, `b`.

### Reference

The Lean reference converts the core ABI’s two 256-bit IDs to network-order bytes and calls EthLib’s `logDistance`. The proof checks that the native instruction scan returns the same result for every pair of IDs. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Discv5/Distance.lean) · [ABI adapter](../../lean/Reference/Discv5LogDistance.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. The deployment attests that the fixed integer operations and ordinary RAM reads satisfy its public cost model. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LogDistanceARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS under the same public cost model. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LogDistanceX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. Its 62-byte image uses 64 executable bytes because Sail fetches the final compressed return in a four-byte granule. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LogDistanceRISCV64.lean)

## Function `discv5_action`

Adds an action of a kind and size to the actions of the step.

### Signature

```
discv5_action(scratch, kind, size) -> action or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `kind` | input | u64 in a register |
| `size` | input | u64 in a register, a multiple of 8 |

### Caller must

- Supply a valid action buffer with an accurate size header and an eight-byte-aligned used count within its allocation. Provide exclusive access to the action buffer and keep the context pointer stable through return. The requested size is at least the 16-byte action header and a multiple of eight.

### Function does

- Returns the new action, zeroed, with `size` and `kind` set, after the actions so far.
- Returns 0 and adds nothing when the room is short.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_action`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the action or 0, not a status.
- Argument order: `scratch`, `kind`, `size`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. The proof binds the successful path to the verified zeroing routine and checks that the capacity-rejection path leaves the action buffer unchanged. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ActionARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the capacity decision, checked zeroing call, action header writes, and private stack restoration. [Expected Lean statement](../../lean/Requirements/Discv5ActionX86_64.lean)
- `equal` covers the local RISC-V entry on Linux under the ordinary RAM and alignment assumptions. The proof checks the zeroing call, exact action-buffer updates on success, an unchanged action buffer on rejection, and restoration of the caller's stack and preserved registers. Its 118-byte image requires 120 executable bytes for Sail's four-byte fetch of the final compressed return. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ActionRISCV64.lean)

## Function `discv5_send_packet`

Adds a SEND action with the packet in the scratch.

### Signature

```
discv5_send_packet(scratch, endpoint) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `endpoint` | input | `Endpoint` |

### Caller must

- Supply a prepared packet of at most 1280 bytes and a readable UDP endpoint. Keep both stable while the action is assembled.
- Supply a well-formed action buffer whose capacity describes its actual writable extent. Lend that buffer and the private call stack exclusively for the duration of the call.

### Function does

- Copies the endpoint and the packet bytes into the action.
- Leaves the action buffer and its used length unchanged when the action does not fit.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_send_packet`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `endpoint`.

### Proofs

- `equal` covers x86-64 on Linux, Windows, and macOS. It checks the SEND layout, the EthLib UDP endpoint fields, both native copy calls, zeroed padding, the capacity-rejection path, and the first ABI return. [Expected Lean statement](../../lean/Requirements/Discv5SendPacketX86_64.lean)
- `equal` covers the same SEND contract on ARM64 on Linux, Windows, and macOS. The proof uses separate stack loans for the wrapper and the checked action reservation. [Expected Lean statement](../../lean/Requirements/Discv5SendPacketARM64.lean)
- `equal` covers RISC-V on Linux. It checks the SEND record, the EthLib endpoint fields, the two packet and endpoint copies, zero padding, capacity rejection, and the bounded ABI return. [Expected Lean statement](../../lean/Requirements/Discv5SendPacketRISCV64.lean)

## Function `discv5_enr_endpoint`

Reads the UDP endpoint of a checked record.

### Signature

```
discv5_enr_endpoint(enr, endpoint) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `enr` | input | [`Enr`](enr.md#type-enr) |
| `endpoint` | output | `Endpoint` |

### Function does

- Returns 1 and writes `ip` and `udp` when both are present and the port is above 0.
- Otherwise tries `ip6` with `udp6`, inheriting `udp` when `udp6` is absent. An explicit `udp6` port of 0 prevents inheritance.
- Returns 0 and clears the output if no usable endpoint is present.

### Function never

- Writes more than `endpoint`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_enr_endpoint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `enr`, `endpoint`.

### Caller must

- Keep the checked record's endpoint fields readable and lend an exclusive 32-byte endpoint output that is disjoint from the input and code.

### Proofs

All three `equal` proofs relate the native output to EthLib’s `Enr.endpoints` for successfully decoded records represented by the native input fields.

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. Rejection clears the endpoint, and the execution trace depends on the presence of a usable IPv4 or IPv6 endpoint. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ENREndpointARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including output initialization and consumption of the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ENREndpointX86_64.lean)
- `equal` covers the local RISC-V entry on Linux with naturally aligned ordinary RAM and stable translations for the input and output. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ENREndpointRISCV64.lean)

## Function `discv5_session_find`

Finds the session of a node ID and endpoint.

### Signature

```
discv5_session_find(scratch, id, endpoint) -> session or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |
| `endpoint` | input | `Endpoint` |

### Caller must

- Keep the state pointer, session table, node ID, and endpoint readable and stable through return. Lend a private ABI stack frame. The public observations include the occupancy pattern, the evaluated node-ID comparisons, and the first matching slot.

### Function does

- Returns the first occupied session slot with the matching node ID and endpoint, or 0.

### Function never

- Writes outside its private stack frame.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_session_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `id`, `endpoint`.

### Proofs

- `equal` checks the local ARM64 entry on Linux, Windows, and macOS. It verifies first-match lookup and uses the checked `discv5_equal` routine for both conditional comparisons. [Expected Lean statement](../../lean/Requirements/Discv5SessionFindARM64.lean)
- `equal` checks the local x86-64 entry on Linux, Windows, and macOS. It binds both checked comparisons to their own native return sites and verifies the first matching session and private stack restoration. [Expected Lean statement](../../lean/Requirements/Discv5SessionFindX86_64.lean)
- `equal` checks the local RISC-V entry on Linux, including both linked comparisons, the aligned fetch extent, and preservation of the caller ABI under the Linux RAM grants. [Expected Lean statement](../../lean/Requirements/Discv5SessionFindRISCV64.lean)

## Function `discv5_session_put`

Stores session keys for a node ID and endpoint.

### Signature

```
discv5_session_put(scratch, id, endpoint, write_key, read_key) -> session
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |
| `endpoint` | input | `Endpoint` |
| `write_key` | input | 16 bytes |
| `read_key` | input | 16 bytes |

### Caller must

- Supply a valid `StepScratch` with a readable current tick and state pointer, a readable 256-slot table with a writable selected slot, and readable argument buffers of the declared sizes.
- Serialize access to the session table. Read-only inputs may overlap one another. Keep the writable destination and private stack separate from the other argument buffers and the linked code under their declared loans.
- On ARM64, provide a 16-byte-aligned stack pointer with 192 private bytes for the function and its callees. Prepare the wrapper's 96-byte frame for writes and saved-register reads. The loader establishes the linked code images and executable continuation.
- On x86-64, provide 128 writable private stack bytes below the entry stack pointer and a readable 8-byte return slot at the entry stack pointer.
- On RISC-V, provide a 16-byte-aligned stack pointer with 224 private bytes for the function and its callees. Keep the code, address translations, and declared RAM loans stable throughout the call.

### Function does

- Uses the first occupied slot with the same node and endpoint, else the first free slot, else the slot used longest ago.
- Sets the message counter to 0 and stores `now + 1` as the last-use marker, saturating at the largest `u64`. The two largest ticks share a marker. When occupied slots have equal oldest markers, the first slot is reused.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_session_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot, not a status.
- Argument order: `scratch`, `id`, `endpoint`, `write_key`, `read_key`.

### Proofs

- ARM64 Linux, Windows, and macOS. The `equal` proof checks the exact 112-byte slot, preservation of the other slots, the three linked calls, every executed memory access and its permissions, the required machine state including `x18`, and the public address trace. It bounds each execution by 123,269 retired instructions and 192 private stack bytes. [Expected Lean statement](../../lean/Requirements/Discv5SessionPutARM64Boundary.lean)
- x86-64 Linux, Windows, and macOS. The `equal` proof covers the exact 112-byte slot, preservation of the other slots, the three linked calls, actual memory grants, permitted concurrent writes, and the public address trace. It verifies the required machine state and the modular stack pointer update on return. It bounds each execution by 157,585 retired instructions and 128 private stack bytes. [Expected Lean statement](../../lean/Requirements/Discv5SessionPutX86_64Boundary.lean)
- RISC-V Linux. The `equal` proof checks the exact 112-byte slot, preservation of the other slots, all three linked calls, memory grants, permitted peer writes at every native prefix, and the public trace. Each execution retires at most 155,945 instructions and uses at most 224 private stack bytes. [Expected Lean statement](../../lean/Requirements/Discv5SessionPutRISCV64.lean)

## Function `discv5_challenge_find`

Finds the WHOAREYOU sent to a node ID and endpoint that is still valid.

### Signature

```
discv5_challenge_find(scratch, id, endpoint, any) -> challenge or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |
| `endpoint` | input | `Endpoint` |
| `any` | input | u64 in a register |

### Caller must

- Supply readable scratch fields for the context pointer and clock, readable 32-byte ID and endpoint inputs, and a valid challenge table. Supply readable ID and endpoint bytes for each occupied slot and exclusive read-write access to the sent word of each slot. Keep the writable sent words separate from the inputs, executable code, and private stack.

### Function does

- Clears the sent word of each expired challenge visited before the first valid match. It compares the unsigned 64-bit clock plus one with the stored sent word plus `DISCV5_CHALLENGE_TIMEOUT`.
- Returns the first valid match for both the node ID and endpoint. If no match exists and `any` is nonzero, returns the first free slot or, if all are occupied, the oldest slot with ties resolved by table order. If no match exists and `any` is zero, returns 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_challenge_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `id`, `endpoint`, `any`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. The proof checks both linked comparisons, expiry writes to the visited slots, and selection of the first valid match or the documented fallback. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ChallengeFindARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks both linked comparisons, the same selection and expiry behavior, and restoration of the caller's stack. [Expected Lean statement](../../lean/Requirements/Discv5ChallengeFindX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It checks both linked comparisons, the first valid match or documented fallback, the final value of each slot timestamp, and restoration of the caller's stack. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ChallengeFindRISCV64.lean)

## Function `discv5_challenge_new`

Makes a new WHOAREYOU for the sender of the packet received.

### Signature

```
discv5_challenge_new(scratch, challenge) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `challenge` | output | `ChallengeSlot` |

### Caller must

- Provide the 136-byte slot, the random counter, and a stack borrow covering the deepest child frame. Reserve 704 bytes on ARM64, 728 on x86-64 and 800 on RISC-V.
- Keep the code and shared read regions stable through first return. Treat node-table occupancy and the first matching index as public and keep volatile registers and private stack contents private. Each target timing model holds the public context fixed. [ARM64 entry and borrow conditions](../../lean/ImportedProofs/Discv5ChallengeNew/ARM64/Entry.lean) [x86-64 entry and borrow conditions](../../lean/ImportedProofs/Discv5ChallengeNew/X86_64/Entry.lean)
- On Linux RV64GC, satisfy the [entry and deployment conditions](../../lean/ImportedProofs/Discv5ChallengeNew/RISCV64/FirstDraw.lean) for the linked runner or node. Keep the stack 16-byte aligned and the scratch, slot and state pointers 8-byte aligned. Hold the slot, counter and stack exclusively. Keep the code, mappings and shared inputs stable. Other threads may write unrelated ordinary memory.
- Keep preparation and invocation timing independent of secrets. Expose only the declared output fields and counter update. Keep private stack data, volatile registers and the unchanged slot padding private.

### Function does

- Stores the sender ID, endpoint, and challenge timestamp, which is the current time plus one modulo `2^64`. Stores the 63-byte WHOAREYOU representation with a random IV, the static header with the packet nonce, a random ID nonce, and the sender’s sequence number from the first matching table slot (zero when unknown).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_challenge_new`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `challenge`.

### Proofs

- The [RISC-V statement](../../lean/Requirements/Discv5ChallengeNewRISCV64.lean) covers Linux. The ARM64 and x86-64 `equal` proofs cover the local entry on Linux, Windows, and macOS. Each checks the exact eight linked calls and the six protocol bytes in the linked image. The two 16-byte draws each advance the random counter once. The final slot byte is preserved. [ARM64 statement](../../lean/Requirements/Discv5ChallengeNewARM64.lean) [x86-64 statement](../../lean/Requirements/Discv5ChallengeNewX86_64.lean)

## Function `discv5_send_whoareyou`

Sends a stored WHOAREYOU.

### Signature

```
discv5_send_whoareyou(scratch, challenge) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `challenge` | input | `ChallengeSlot` |

### Caller must

- Provide a readable WHOAREYOU challenge slot with a valid endpoint and a writable step scratch buffer.
- Provide a writable action queue with a valid header, capacity, and eight-byte-aligned used count.
- Keep the scratch, challenge slot, action queue, and private stack regions disjoint.
- On x86-64, enter with the core ABI stack alignment and 1,488 writable bytes below the return slot.
- On ARM64, provide a 16-byte-aligned stack with 1,520 bytes available for the caller and its nested calls.
- On Linux RISC-V, provide a 16-byte-aligned stack with 1,600 bytes available including nested calls. Align the scratch, slot and queue to eight bytes. Keep their translations stable and prevent physical aliases between the readable challenge and writable storage. Other threads may run between instructions but must respect the loan on the input, scratch, queue, stack, code and AES constants.

### Function does

- Masks the bytes after the IV with the first 16 bytes of the challenged node ID and adds a SEND action.
- Sends the same bytes each time for the same challenge.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_send_whoareyou`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `challenge`.

### Proofs

The ARM64 and x86-64 proofs cover the Linux, Windows, and macOS core wrapper.
The RISC-V proof covers Linux LP64D in user mode. The proofs check
the 63-byte WHOAREYOU packet against EthLib's pinned packet encoder, including
the masking key derived from the first 16 bytes of the peer ID. The SEND action
contains the stored endpoint and its core ABI padding when the queue has room.
The queue contents and count are preserved when fewer than 120 bytes are available.

On RISC-V the verifier checks the 234-byte relocatable body and both 214-byte
linked bodies, including all five relaxed calls and the transitive code and
constants. The trace treats the linked program, stack, scratch, challenge and
queue addresses, capacity and used count as public. Its bound includes the
AES-CTR and queue calls. Timing equality applies to costs determined by the
observed instructions and memory accesses. Scratch and private stack storage
may retain intermediate values and must remain confidential. The endpoint,
padding and masked packet are disclosed in the successful queue record.

- [RISC-V requirements](../../lean/Requirements/Discv5SendWhoareyouRISCV64.lean)
- [RISC-V equality](../../lean/Equal/Discv5SendWhoareyouRISCV64.lean)
- [ARM64 requirements](../../lean/Requirements/Discv5SendWhoareyouARM64.lean)
- [ARM64 equality](../../lean/Equal/Discv5SendWhoareyouARM64.lean)
- [x86-64 requirements](../../lean/Requirements/Discv5SendWhoareyouX86_64.lean)
- [x86-64 equality](../../lean/Equal/Discv5SendWhoareyouX86_64.lean)

## Function `discv5_request_find`

Finds the request whose last packet had a nonce.

### Signature

```
discv5_request_find(scratch, nonce) -> request or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `nonce` | input | 12 bytes |

### Caller must

- Keep the nonce, request table, and scratch context's state pointer readable and stable through return. Keep the ABI frame private. Request activity markers, packet nonces, and buffer addresses are public for this lookup.

### Function does

- Returns the request slot, or 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_request_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `nonce`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It proves first-match selection and binds each nonce comparison to the checked `discv5_equal` routine. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5RequestFindARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the loop through active requests, the checked nonce comparison, and restoration through the caller return slot. [Expected Lean statement](../../lean/Requirements/Discv5RequestFindX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including the linked nonce comparison, first-match lookup, and exact stack restoration under the Linux RAM grants. [Expected Lean statement](../../lean/Requirements/Discv5RequestFindRISCV64.lean)

## Function `discv5_request_match`

Finds the request a response answers.

### Signature

```
discv5_request_match(scratch, id, request_id, type) -> request or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |
| `request_id` | input | u64 in a register |
| `type` | input | u64 in a register |

### Caller must

- Keep the state pointer, request table, node ID, and response endpoint readable and stable through return. Lend a private ABI stack frame. The public observations include the layout, the evaluated guard outcomes, and the first matching slot.

### Function does

- Returns the first active request with the matching message type, request ID, node ID, and response endpoint, or 0.

### Function never

- Writes outside its private stack frame.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_request_match`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `id`, `request_id`, `type`.

### Proofs

- `equal` checks the local ARM64 entry on Linux, Windows, and macOS. It proves first-match lookup and binds both conditional 32-byte comparisons to the checked `discv5_equal` routine. [Expected Lean statement](../../lean/Requirements/Discv5RequestMatchARM64.lean)
- `equal` checks the local x86-64 entry on Linux, Windows, and macOS, including the full type and request-ID guards, both linked comparison calls, and the caller return slot. [Expected Lean statement](../../lean/Requirements/Discv5RequestMatchX86_64.lean)
- `equal` checks the RISC-V entry on Linux, including aligned request-word reads, both linked comparisons, the full aligned fetch span, and the caller stack under stable Linux RAM grants. [Expected Lean statement](../../lean/Requirements/Discv5RequestMatchRISCV64.lean)

## Function `discv5_bucket`

Gives the table bucket of a node ID.

### Signature

```
discv5_bucket(state, id) -> bucket
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `State` |
| `id` | input | `NodeId` |

### Caller must

- Keep the local and candidate node IDs readable and stable through return. Treat both IDs and their addresses as public.
- Provide the ABI stack frame and keep it private, including saved register values. On ARM64 the frame is 96 bytes aligned to 16 bytes and must be separate from both ID loans, both code ranges, and the continuation.
- On RISC-V, provide a private 112-byte ordinary RAM frame below the stack pointer, aligned to 16 bytes. Its physical backing must be separate from both ID loans, both code ranges, and the active translation metadata.

### Function does

- Returns 0 for log distances up to 240, else the distance minus 240.

### Function never

- Changes either input or writes outside its stack frame.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_bucket`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the bucket, not a status.
- Argument order: `state`, `id`.

### Reference

[`Discv5.Bucket.reference`](../../lean/Reference/Discv5Bucket.lean) specifies the bucket as the logarithmic distance with saturating subtraction of 240.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It proves that the caller establishes the verified `discv5_log_distance` contract and that the linked call reaches its exact image. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5BucketARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. The caller provides 64 bytes below the entry stack pointer and a separate eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5BucketX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including the relaxed branch to the verified log-distance routine and restoration of the stack pointer and saved registers. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5BucketRISCV64.lean)

## Function `discv5_node_find`

Finds the table slot of a node ID.

### Signature

```
discv5_node_find(scratch, id) -> slot or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |

### Caller must

- Keep the state pointer, routing-table records, and queried 32-byte node ID readable and stable through return. Lend a private ABI stack frame. The frame's addresses, the routing-table occupancy pattern, and the first matching slot are public.

### Function does

- Scans the 442 routing-table slots in index order. Any nonzero occupancy marker makes a slot eligible for comparison. Returns the first matching member or replacement slot, or 0.

### Function never

- Writes outside its private stack frame.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_node_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `id`.

### Proofs

- `equal` checks the local ARM64 and x86-64 entries on Linux, Windows, and macOS. The scan uses the checked `discv5_equal` contract for each 32-byte comparison and confines writes to the private stack while preserving the caller ABI. [ARM64 Lean statement](../../lean/Requirements/Discv5NodeFindARM64.lean) · [x86-64 Lean statement](../../lean/Requirements/Discv5NodeFindX86_64.lean)
- `equal` checks the RISC-V entry on Linux, including the full aligned fetch extent, the checked `discv5_equal` call, and the private stack under the Linux RAM grants. [RISC-V Lean statement](../../lean/Requirements/Discv5NodeFindRISCV64.lean)
- The reference theorem characterizes the result as the least occupied index with a matching identifier. [Reference theorem](../../lean/Proofs/Discv5NodeFindReference.lean)

## Function `discv5_node_count`

Counts the slots of a kind in a bucket.

### Signature

```
discv5_node_count(scratch, bucket, kind) -> count, free, oldest
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `bucket` | input | u64 in a register |
| `kind` | input | u64 in a register: 1 member, 2 replacement |

### Caller must

- Keep the scratch state pointer and the table's routing metadata readable and stable through return. Serialize routing table writes with this call.
- Treat both filters and the routing metadata read by this helper as public, including slot state, bucket, and insertion timestamp.

### Function does

- Returns the count, the first free slot of the table (0 when none), and the matching slot with the least unsigned insertion timestamp (0 when none). Ties select the lowest slot index.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_node_count`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the count in the result register, the free slot in the second argument register and the oldest slot in the third (rdx and rcx on x86-64).
- Argument order: `scratch`, `bucket`, `kind`.
### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeCountARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeCountX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, with an 88-byte executable extent. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeCountRISCV64.lean)

## Function `discv5_ip_lan`

Tests whether the address of an endpoint is on a local network.

### Signature

```
discv5_ip_lan(endpoint) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `endpoint` | input | `Endpoint` |

### Caller must

- Keep the endpoint's address family and address bytes readable and stable through return. Treat those fields and the endpoint pointer as public.

### Function does

- Returns 1 for loopback, private and link local addresses as Go's `net/netip` reports them, which geth's `AddrIsLAN` uses: 127/8, 10/8, 172.16/12, 192.168/16, 169.254/16, ::1, fc00::/7 and fe80::/10.
- Tests an IPv4-mapped IPv6 address (::ffff:a.b.c.d) as its IPv4 address.
- Returns 0 for any other address.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_ip_lan`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `endpoint`.

### Reference

[`Discv5.IPLAN.reference`](../../lean/Reference/Discv5IPLAN.lean) specifies LAN classification for the address family and bytes.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including the IPv4-mapped IPv6 path. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5IPLANARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5IPLANX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It uses the ABI-aligned endpoint and all live fetches fit the 172-byte executable extent. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5IPLANRISCV64.lean)

## Function `discv5_prefix_equal`

Compares the first bits of two byte strings.

### Signature

```
discv5_prefix_equal(a, b, bits) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | bytes |
| `b` | input | bytes |
| `bits` | input | u64 in a register |

### Caller must

- Keep both input extents readable and stable through return. Each extent is `bits / 8` bytes, rounded up. The extents may overlap. Zero bits requires no data access.
- Treat the addresses and bit count as public, and the input bytes as private. The result discloses whether the compared prefixes are equal. Keep unused volatile register contents within the trusted caller.

### Function does

- Returns 1 when the first `bits` bits of `a` and `b`, taken most significant bit first, are equal. Otherwise it returns 0. Zero bits are always equal.
- Reads exactly `bits / 8` bytes, rounded up, of each input, even when a difference occurs early.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_prefix_equal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `a`, `b`, `bits`.

### Reference

[`Discv5.Reference.prefixEqual`](../../lean/Reference/Discv5PrefixEqual.lean) compares every complete byte and the requested high bits of the last byte.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS under the architectural public cost model. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5PrefixEqualARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return-slot read. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5PrefixEqualX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including Sail's instruction fetch granules and U-mode byte reads. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5PrefixEqualRISCV64.lean)

## Function `discv5_ip_fits`

Checks a node endpoint against the IP limits of the table and of a bucket.

### Signature

```
discv5_ip_fits(scratch, endpoint, bucket, exclude) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `endpoint` | input | `Endpoint` |
| `bucket` | input | u64 in a register |
| `exclude` | input | a `NodeSlot` not to count, or 0 |

### Caller must

- Supply a family 4 or 6 endpoint, its configured subnet prefix, and stable readable context, IP policy and routing table regions.
- Keep the private core ABI stack separate from the read and code regions. Concurrent invocations may share stable read regions and each has its own stack.
- Treat the endpoint and routing metadata used by the public trace model as public, and keep stack contents private.

### Function does

- Returns 1 when both limits are 0.
- Returns 1 for a local network address while `limit_lan` is 0.
- Counts the members and replacements other than `exclude` in the same subnet: the same family and the same first `subnet4` or `subnet6` bits; while `limit_lan` is 0, local network addresses do not count.
- Returns 0 when the table count reaches `table_ip_limit`, or the count in `bucket` reaches `bucket_ip_limit`; a limit of 0 does not apply.
- Else returns 1.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_ip_fits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `scratch`, `endpoint`, `bucket`, `exclude`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It checks the 442-slot scan, the disabled limits, the exclusion, and all three linked calls. It also verifies the private stack, access grants, and the public address trace. [Expected Lean statement](../../lean/Requirements/Discv5IPFitsARM64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS. It checks the reference policy across all 442 slots, including the linked subnet and LAN classifiers, with grants for every access and an equal trace for public-equivalent inputs. It bounds the run by 104,412 modeled observations. [Expected Lean statement](../../lean/Requirements/Discv5IPFitsX86_64.lean)
- `equal` covers Linux RISC-V. It verifies the 442-slot reference policy, all access grants, the two linked LAN calls and the linked prefix comparison. Every native prefix extends to a return within a total of 95,146 instructions. Concurrent invocations may share the read-only routing inputs and use separate stacks. [Expected Lean statement](../../lean/Requirements/Discv5IPFitsRISCV64.lean)

## Function `discv5_node_add`

Adds a checked record with a UDP endpoint to the table.

### Signature

```
discv5_node_add(scratch, enr, record) -> slot or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `enr` | input | [`Enr`](enr.md#type-enr) |
| `record` | input | [`ByteList`](enr.md#type-bytelist) |

### Caller must

- Supply the checked ENR and its original record bytes. The caller establishes signature verification, that the bytes decode to the supplied ENR, and that the node ID matches the compressed key.
- Supply valid scratch, ENR, record and state regions. The record payload occupies 1 to 300 bytes inside its `ByteList`. Serialize access to the routing state and keep the writable table and timer separate from the inputs, private stack and code.
- On ARM64, align the argument and state buffers to 8 bytes and provide a 16-byte-aligned stack pointer with 224 private bytes for this function and its callees. The loader establishes the linked code images and executable continuation.
- On x86-64, align the argument and state buffers to 8 bytes. Provide a readable return slot and 192 private bytes below the ABI-aligned entry stack pointer. Keep the caller-owned record payload outside that private stack. Read-only input ranges may overlap one another.
- On Linux RISC-V, use the linked RV64GC/LP64D profile with stable ordinary RAM mappings. Align argument and state buffers to 8 bytes and provide a 16-byte-aligned stack pointer with 256 private bytes, including nested calls. Keep that stack separate from the caller-owned ENR and record, table, and timer. Keep executable code and the halfword-aligned continuation stable. Read-only input ranges may overlap.

### Function does

- Leaves out the local node and records with no UDP endpoint. Each malformed optional address or port is treated as absent, as in ENR Decode. IPv4 takes priority. IPv6 inherits the IPv4 UDP port only when the IPv6 port is absent.
- Updates a known node when the record is newer.
- Leaves out a new node when `discv5_ip_fits` refuses its endpoint.
- Keeps the old record of a known node when `discv5_ip_fits` refuses the endpoint of the newer record, with the node itself not counted.
- Adds a member while its bucket has fewer than 16, else a replacement; with 10 replacements the oldest gives way.
- Schedules a refresh lookup 1,000 milliseconds after the current time when it installs a record and the refresh timer is zero.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_node_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `enr`, `record`.

### Proofs

- The [routing projection](../../lean/Proofs/Discv5NodeAddEthLib.lean) follows the four optional EthLib field reads independently. It preserves the result for inputs where every read succeeds, including absent keys and explicit zero ports.
- ARM64 Linux, Windows, and macOS. The `equal` proof covers the exact selected slot, record bytes, routing policy, refresh timer, all 13 linked call sites, permitted concurrent accesses, and the public address trace. Every execution stays within 215,171 retired instructions and 224 private stack bytes and preserves the required integer, SIMD, floating-point and platform state, including `x18`. [Expected Lean statement](../../lean/Requirements/Discv5NodeAddARM64.lean)
- x86-64 Linux, Windows, and macOS. The `equal` proof covers the exact selected slot and record bytes, the routing decision, refresh timer, all 13 linked call sites, memory grants, permitted concurrent accesses, and the public address trace. It preserves the required machine state and checks the modular stack pointer update on return. Every execution stays within 256,970 modeled instructions and 192 private stack bytes. [Expected Lean statement](../../lean/Requirements/Discv5NodeAddX86_64.lean)
- Linux RISC-V. The `equal` proof checks the returned slot, exact installed or refreshed record, rollback, refresh timer, and all 13 linked call sites. It proves memory grants and peer-write commutation at instruction prefixes, including inside callees. Branches and addresses depend on the declared public routing policy and slot metadata. Compressed keys and record bytes can vary. The proof preserves required integer, floating-point, vector, and platform state and bounds execution by 250,000 retired instructions and 256 private stack bytes. [Expected Lean statement](../../lean/Requirements/Discv5NodeAddRISCV64.lean)

## Function `discv5_node_remove`

Frees a table slot.

### Signature

```
discv5_node_remove(scratch, slot) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `slot` | state | `NodeSlot` |

### Caller must

- Pass a slot in the scratch context's routing table, keep the table exclusively writable through return, and keep the context's state pointer and current time stable. Slot markers, buckets, and unsigned insertion ages are public routing metadata.

### Function does

- Gives the place of a member to the newest replacement of its bucket, which is checked at once.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_node_remove`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `slot`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. For equally recent replacements in the same bucket, the highest-index slot is promoted. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeRemoveARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the routing-table updates and the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeRemoveX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including stable table translations and the 112-byte executable extent needed by the final fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5NodeRemoveRISCV64.lean)

## Function `discv5_msg_finish`

Makes the message of the scratch from a type and an RLP payload.

### Signature

```
discv5_msg_finish(scratch, type, end) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `type` | input | u64 in a register |
| `end` | input | the end of the payload at SC_TMP |

### Caller must

- Supply the writable step scratch, a stable encoded payload within its allocated extent, and the private core ABI stack. The type byte, payload length, and resulting RLP list prefix must fit the documented message buffer.

### Function does

- Writes the type byte, a list header and the payload.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_msg_finish`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `type`, `end`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the message descriptor and bytes using the checked RLP list-prefix and copy calls. The typed message theorem connects the native output to EthLib's `Message.encode` when the caller supplies the encoded fields. [Expected Lean statement](../../lean/Requirements/Discv5MsgFinishARM64.lean) · [Typed message theorem](../../lean/Proofs/Discv5MsgFinishARM64EthLibMessage.lean) · [Pinned EthLib message codec](https://github.com/ethereum/EthLib/blob/83312b82c61142a352f4d29a936ed34a136d7c4d/EthLib/Networking/Discv5/Message.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the SysV register and stack obligations, the message descriptor and bytes, and the linked RLP list-prefix and copy calls. A typed theorem connects the output to EthLib's `Message.encode`. [Expected Lean statement](../../lean/Requirements/Discv5MsgFinishX86_64.lean) · [Typed message theorem](../../lean/Proofs/Discv5MsgFinishX86_64EthLibMessage.lean)
- `equal` covers the local RISC-V entry on Linux. It checks first return in Sail, the descriptor and serialized bytes, both linked calls and the read and write permissions for the payload, output and private stack. A typed theorem connects the output to EthLib's `Message.encode`. [Expected Lean statement](../../lean/Requirements/Discv5MsgFinishRISCV64.lean) · [Typed message theorem](../../lean/Proofs/Discv5MsgFinishRISCV64EthLibMessage.lean)

## Function `discv5_send_message`

Sends the message of the scratch to a node.

### Signature

```
discv5_send_message(scratch, id, endpoint) -> nonce
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `id` | input | `NodeId` |
| `endpoint` | input | `Endpoint` |

### Caller must

- Provide a valid, exclusively owned step context, including the 245392-byte state, at least 65536 bytes of scratch, and an aligned action buffer. The scratch and action sizes must match their accessible extents. Actions start at offset 24 with an aligned count that fits.
- Pass the received sender ID and endpoint in scratch, or the ID and endpoint of the same request slot. Provide a well-formed UDP endpoint and the complete 32-byte representation, including any IPv4 padding. Prepare a valid 1304-byte plaintext `ByteList` in scratch.
- Keep code mapped and stable. Protect live caller frame bytes under the shared read loan. Only instruction ranges need execute permission. Grant separate private stack and writable storage for the call and all its callees, and exclude conflicting peer and pending OS accesses. Supply the ISA-specific execution and timing profile in the expected statement.
- Treat the addresses, table occupancy and ID test results, selected slot, message size and action occupancy as public. Keep keys, counters, plaintext, stack and unused storage private. Control preparation and invocation timing. Allow the returned nonce and the recorded endpoint, padding and wire bytes to be disclosed.
- Keep accounting for committed state changes and queued records in the enclosing step. Only deliver the queued SEND after the step succeeds.

### Function does

- Draws a masking IV, copies the local ID and searches the session table. A hit increments the session count modulo 2⁶⁴ and stores the current tick plus one modulo 2⁶⁴. The nonce contains the low four count bytes in big-endian order followed by eight random bytes.
- On a miss, uses a random nonce, a fresh random key and four random plaintext bytes. The sealed payload includes a 16-byte tag and the complete probe is 91 bytes.
- Uses the [pinned EthLib packet reference](../../lean/ImportedProofs/Discv5SendMessage/Ref.lean). For an encodable packet with space available, appends one SEND to the caller's queue with the endpoint, packet length, exact wire bytes and zero alignment tail. Preserves existing records.
- Returns a pointer to the 12-byte nonce. The generator advances by two blocks on a hit and four on a miss. These changes and the selected session update survive an oversized message or insufficient queue space.

### Function never

- Makes an OS call, waits for network completion or transfers ownership of the borrowed buffers.
- Publishes a partial SEND or modifies the action buffer when the packet is oversized or the record cannot fit.

### Limits

- The ordinary message limit is 1193 plaintext bytes. The wire overhead is 87 bytes. The action requires 56 bytes plus the wire length rounded up to an eight-byte boundary. With 1336 free bytes every encodable packet fits.
- The wrapper uses 72 bytes below the entry stack pointer on x86-64, 96 on ARM64 and 112 on RISC-V. Including nested calls, reserve 4048, 4080 and 4176 bytes respectively, plus the incoming eight-byte x86-64 return slot.

### ABI

- Role: L0.
- Symbol: `discv5_send_message`, local to its object.
- Uses the section 6 core ABI with arguments `scratch`, `id`, `endpoint` in that order. The result is a nonce pointer.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5SendMessageARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5SendMessageX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5SendMessageRISCV64.lean) covers Linux.

## Function `discv5_emit_record`

Adds a RECORD action with the local record.

### Signature

```
discv5_emit_record(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Pass initialized step scratch with a cached local ENR that equals the pinned EthLib encoding and a valid exclusive action buffer.
- Keep the cached record, scratch metadata, linked code, and private stack space stable and disjoint from action output. The record length and action buffer allocation are public for the trace claim.

### Function does

- Copies the record into a RECORD action, including its length and zero alignment padding. A full action buffer stays unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_emit_record`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It verifies publication of the EthLib-encoded record, zero padding, full-buffer behavior, and both linked helper calls. [Expected Lean statement](../../lean/Requirements/Discv5EmitRecordARM64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS. It verifies the EthLib-encoded record and length, zero padding, full-buffer behavior, both linked helper calls, and the first return within 701 retired instructions. [Expected Lean statement](../../lean/Requirements/Discv5EmitRecordX86_64.lean)
- `equal` covers RISC-V on Linux. It verifies the EthLib-encoded record and length, zero padding, full-buffer behavior, both linked helper calls, and the first return within 3,900 modeled instructions. [Expected Lean statement](../../lean/Requirements/Discv5EmitRecordRISCV64.lean)

## Function `discv5_emit_found`

Adds a NODE_FOUND action with the record in the scratch.

### Signature

```
discv5_emit_found(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply step scratch with an already validated node ID and a cached record containing the pinned EthLib ENR encoding.
- Keep the record, node ID, scratch metadata, and linked code stable. Lend the action buffer and private stack exclusively, with distinct backing from the input loans.
- Treat the record length and action-buffer layout as public for the trace claim.
- On x86-64 and Linux RISC-V, also treat the ENR cache offset and the addresses used by the function as public. Provide the ordinary-RAM grants, including the private stack needed by the linked calls.
- On x86-64, the timing model holds scheduling and cache context fixed and assumes that `REP MOVSB` cost depends on public addresses and length.

### Function does

- Copies the node ID and record into a NODE_FOUND action with the length and zero alignment padding. A full action buffer stays unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_emit_found`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It verifies publication of the validated node ID and exact EthLib encoding, full-buffer behavior, and the linked reservation and two copy calls. [Expected Lean statement](../../lean/Requirements/Discv5EmitFoundARM64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS. It verifies the exact NODE_FOUND record and full-buffer behavior through the linked reservation and both copies, and bounds the native execution by 1,000 modeled events. [Expected Lean statement](../../lean/Requirements/Discv5EmitFoundX86_64Contract.lean)
- `equal` covers Linux RISC-V. It verifies the node ID, exact EthLib encoding, length and zero padding, and full-buffer behavior, using the linked reservation and two copy calls. The modeled execution bound is 5,000 events. [Expected Lean statement](../../lean/Requirements/Discv5EmitFoundRISCV64.lean)

## Function `discv5_emit_done`

Adds a LOOKUP_DONE action.

### Signature

```
discv5_emit_done(scratch, target, found) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `target` | input | `NodeId` |
| `found` | input | u64 in a register |

### Caller must

- Provide a writable action buffer through `scratch`, a readable 32-byte `target`, and the private core ABI stack. Keep the target disjoint from action-buffer and private-stack writes.

### Function does

- Appends a 56-byte LOOKUP_DONE action containing the target and count when capacity permits. A full action buffer remains unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_emit_done`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `target`, `found`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the exact 56-byte LOOKUP_DONE record through the verified action reservation and copy calls, the full-buffer rejection path, and restoration of the private stack. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5EmitDoneARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the 56-byte LOOKUP_DONE record, full-buffer rejection, the linked action reservation and copy calls, and restoration of the six saved registers and private stack. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5EmitDoneX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It checks the exact 56-byte record and full-buffer rejection, both linked calls, the saved registers and private stack, and first return within 600 retired instructions. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5EmitDoneRISCV64.lean)

## Function `discv5_request_message`

Writes the message of a request into the scratch.

### Signature

```
discv5_request_message(scratch, request) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `request` | input | `Request` |

### Caller must

- Supply a stable readable request and state sequence, and at most three distances for FINDNODE.
- Supply writable scratch buffers and private stack frames separate from the inputs and code.

### Function does

- Writes PING [request-id, enr-seq] or FINDNODE [request-id, [distance, ...]], the request ID as 8 bytes big endian.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_request_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `request`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It checks the final wire bytes against EthLib’s typed PING and FINDNODE encoder, including the eight-byte request ID and the four linked calls. [Expected Lean statement](../../lean/Requirements/Discv5RequestMessageARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the final wire bytes against EthLib’s typed PING and FINDNODE encoder, the four linked calls, and the first return within 1,750 retired instructions. [Expected Lean statement](../../lean/Requirements/Discv5RequestMessageX86_64.lean)
- `equal` covers RISC-V on Linux. It verifies exact typed EthLib PING and FINDNODE encodings, the output descriptor, bounded first return, and all four linked calls. [Expected Lean statement](../../lean/Requirements/Discv5RequestMessageRISCV64.lean)

## Function `discv5_request_start`

Starts a PING or FINDNODE request to a node.

### Signature

```
discv5_request_start(scratch, node, kind, count, distances) -> request or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `node` | input | node ID, public key and endpoint: 104 bytes |
| `kind` | input | type | purpose << 8 | lookup << 16 |
| `count` | input | u64 in a register, at most 3 |
| `distances` | input | count u16 values in a register |

### Caller must

- Supply an accessible 104-byte node within the borrowed footprint, separate from the stack and the 32 request slots. Supply at most three packed distances, lowest pair first.
- Supply live send state, generator, sessions, current time, and action queue with offset 24. Provide at least 65536 accessible scratch bytes independently of the size header. Keep code and borrowed regions live and exclude conflicting accesses until return.
- Treat the first free slot, encoding choices and public send parameters as public. Protect request IDs, keys, randomness and unused storage. The caller controls invocation and owns the resulting queue and encrypted actions.

### Function does

- [Selects the first free slot](../../lean/ImportedProofs/Discv5RequestStart/Plan.lean). When all 32 markers are nonzero, returns zero without sending or changing the request state.
- Otherwise increments the 64-bit ID counter modulo 2⁶⁴, initializes the slot with the peer and request fields, and sets the deadline. Encodes PING for type 1 or FINDNODE otherwise.
- Calls [SendMessage](#function-discv5_send_message) once and saves its nonce even if the action queue is full. Returns the slot address.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4112 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4176 bytes on ARM64 or 4288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_request_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the slot or 0, not a status.
- Argument order: `scratch`, `node`, `kind`, `count`, `distances`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5RequestStartARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5RequestStartX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5RequestStartRISCV64.lean) covers Linux.

## Function `discv5_request_end`

Frees a request and uses its result.

### Signature

```
discv5_request_end(scratch, request, ok) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `request` | state | `Request` |
| `ok` | input | u64 in a register |

### Caller must

- Own the completed request, routing and lookup tables, transport state, action queue, scratch and call stack exclusively.
- Supply the memory permissions, linked callees, instruction and stack budgets, and execution environment in the target requirements below.
- Treat the request purpose, success flag, time, routing fields, identifiers, lookup contents, request availability, addresses, queue layout and declared transport decisions as public. Protect keys, private transport data, unused bytes and stack contents throughout the call.

### Function does

- Releases the completed request slot before advancing a lookup.
- A check: marks the node live, or counts a failure; a node that is not live, or failed 3 times in a row, leaves the table.
- A lookup request: marks its candidate answered or failed, and moves the lookup on.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_request_end`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `request`, `ok`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5RequestEndARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5RequestEndX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5RequestEndRISCV64.lean) covers Linux.

## Function `discv5_requests_resend`

Sends the other waiting requests to a node again after its handshake.

### Signature

```
discv5_requests_resend(scratch, request) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `request` | input | `Request` |

### Caller must

- Supply the address of one of the 32 request slots. Every slot with marker 1 must have at most three distances. The source must contain the peer ID and a well-formed destination.
- Supply live send state, generator, sessions, current time, and action queue with offset 24. Provide at least 65536 accessible scratch bytes independently of the size header. Keep code and borrowed regions live and exclude conflicting accesses until return.
- Treat slot flags and the results of node and endpoint comparisons, encoding choices and public send parameters as public. Protect request IDs, keys, randomness and unused storage. The caller controls invocation and owns the resulting queue and encrypted actions.

### Function does

- [Visits slots in table order](../../lean/ImportedProofs/Discv5RequestsResend/Plan.lean), skipping the source. Selects exactly those with marker 1 and the same 32-byte node ID and 32-byte endpoint, including padding.
- Encodes each selected request and calls [SendMessage](#function-discv5_send_message) with the preceding call's updated state. Refreshes its deadline and nonce, including when the action queue is full. Preserves the source and the request ID counter.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4112 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4176 bytes on ARM64 or 4288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_requests_resend`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `request`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5RequestsResendARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5RequestsResendX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5RequestsResendRISCV64.lean) covers Linux.

## Function `discv5_candidate_find`

Finds a candidate of a lookup by node ID.

### Signature

```
discv5_candidate_find(lookup, id) -> candidate or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `lookup` | input | `Lookup` |
| `id` | input | `NodeId` |

### Caller must

- Keep the lookup count, candidate IDs, and queried node ID readable and stable through return. Supply a valid lookup with at most 16 candidates and a private ABI frame. The count, candidate IDs, queried ID, and input addresses are public.

### Function does

- Returns the first matching candidate, or 0.

### Function never

- Writes outside its private stack frame.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64, including the nested call return slot, 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_candidate_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the candidate or 0, not a status.
- Argument order: `lookup`, `id`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the bounded scan, including duplicate IDs, and binds each comparison to the verified `discv5_equal` routine. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CandidateFindARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the repeated checked comparator calls, the private stack restores, and the separate caller return slot. [Expected Lean statement](../../lean/Requirements/Discv5CandidateFindX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It checks the full aligned executable extent, the native comparator calls, the first matching candidate, and the private stack frame. [Expected Lean statement](../../lean/Requirements/Discv5CandidateFindRISCV64.lean)

## Function `discv5_closer`

Tells whether one node ID is closer to a target than another.

### Signature

```
discv5_closer(a, b, target) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | `NodeId` |
| `b` | input | `NodeId` |
| `target` | input | `NodeId` |

### Caller must

- Keep the three 32-byte input extents readable and stable through return. The extents may overlap.
- Treat the candidate IDs `a` and `b` and all three addresses as public. The target ID may be private, and the result discloses only the ordering. Keep unused volatile register contents within the trusted caller.

### Function does

- Returns 1 when a XOR target is below b XOR target, else 0.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_closer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `a`, `b`, `target`.

### Reference

[`Discv5.Reference.Closer.compare`](../../lean/Reference/Discv5Closer.lean) compares the two unsigned 256-bit XOR distances in network byte order.

### Lean reference

The adapter converts all three IDs to network-order bytes and compares the two numerical distances supplied by EthLib. A tie returns zero. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Discv5/Distance.lean) · [ABI adapter](../../lean/Reference/Discv5Closer.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. The trace depends on the public candidates and input addresses while the returned bit depends on the target. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CloserARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return slot and the same permitted disclosure. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CloserX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. Its 58-byte image requires 60 executable bytes for the final fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5CloserRISCV64.lean)

## Function `discv5_candidate_insert`

Adds a node to the candidates of a lookup.

### Signature

```
discv5_candidate_insert(scratch, lookup, node) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `lookup` | state | `Lookup` |
| `node` | input | node ID, public key and endpoint: 104 bytes |

### Caller must

- Supply a lookup with at most 16 active candidates, a stable readable input node and local ID, and a separate private stack.
- Lend the candidate table exclusively for the duration of the call. The target, node IDs, and active count are public inputs to the ordering trace.

### Function does

- Keeps the 16 closest to the target, closest first.
- Leaves out the local node and known candidates.
- Returns 1 when the node joins.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_candidate_insert`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `scratch`, `lookup`, `node`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It verifies duplicate rejection, the insertion order by EthLib distance, bounded table movement, and all five linked calls. [Expected Lean statement](../../lean/Requirements/Discv5CandidateInsertARM64.lean)
- `equal` covers Linux RISC-V. It verifies the EthLib distance order, rollback on rejection, memory permissions, and trace equality for inputs with the same public ordering data. It checks all five linked calls and bounds native retirement by 26,000 instructions. [Expected Lean statement](../../lean/Requirements/Discv5CandidateInsertRISCV64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS. It verifies the EthLib distance order, rollback on rejection, and trace equality for the same public ordering data with arbitrary private payloads. It checks all five linked calls and bounds native retirement by 10,000 instructions. [Expected Lean statement](../../lean/Requirements/Discv5CandidateInsertX86_64.lean)

## Function `discv5_lookup_distances`

Picks the 3 distances to ask a node for in a lookup.

### Signature

```
discv5_lookup_distances(target, id) -> distances, count
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `target` | input | `NodeId` |
| `id` | input | `NodeId` |

### Caller must

- Supply both 32-byte node IDs as readable, stable inputs and provide the private stack space required by the core ABI.

### Function does

- Returns the exact log distance `d` first, including zero for identical IDs. Adds the next two distances in the order `d + 1`, `d - 1`, `d + 2`, `d - 2`, keeping values from 1 to 256. Returns the three values packed as u16s with `d` in the low bits, and their count separately.

### Function never

- Writes outside its private stack.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_lookup_distances`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the distances in the result register and the count in the second argument register (rdx on x86-64).
- Argument order: `target`, `id`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the linked log-distance call and both result registers for every possible distance, along with the private stack and return behavior. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LookupDistancesARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks both result registers, the linked EthLib-backed log-distance call, and the private stack and return slot. [Expected Lean statement](../../lean/Requirements/Discv5LookupDistancesX86_64.lean)
- `equal` covers the local RISC-V entry on Linux. It checks the linked log-distance call, both result registers, and all 13 saved registers. The 138-byte symbol has a 140-byte executable extent for Sail’s final compressed-return fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5LookupDistancesRISCV64.lean)

## Function `discv5_lookup_advance`

Asks new candidates while fewer than 3 requests are pending.

### Signature

```
discv5_lookup_advance(scratch, lookup) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `lookup` | state | `Lookup` |

### Caller must

- Supply one of the four lookup slots. For an active lookup, supply the target, the completion count and at most 16 candidates in nearest-first order with their current states and valid peer data. Keep the free request slots in table order.
- Supply live transport state, current time, sessions, generator, the action buffer at offset 24 and at least 65536 accessible scratch bytes. Own the borrowed regions and exclude conflicting accesses until return.
- Treat lookup inputs, available request slots, queue geometry, encoding choices and public send parameters as public. Protect keys, request counters, randomness and unused storage. The caller controls invocation and use of the results.

### Function does

- Leaves an inactive lookup unchanged. For an active lookup, [counts pending requests and scans candidates in order](../../lean/Reference/Discv5LookupAdvance.lean). While fewer than three requests are pending, computes the distances and tries to start a FINDNODE request for each new candidate.
- Marks a candidate pending only after a successful allocation. A full request table leaves that candidate new and the scan continues.
- Clears the active flag when no requests are pending and no new candidates remain. Appends the 56-byte LOOKUP_DONE record if the action queue has room. Otherwise the lookup still ends and the queue stays unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4192 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4272 bytes on ARM64 or 4400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_lookup_advance`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `lookup`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5LookupAdvanceARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5LookupAdvanceX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5LookupAdvanceRISCV64.lean) covers Linux.

## Function `discv5_lookup_start`

Starts a lookup of a target from the table members.

### Signature

```
discv5_lookup_start(scratch, target) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `target` | input | `NodeId` |

### Caller must

- Supply a readable 32-byte target in state or in the caller's protected read-only region, disjoint from all four lookup slots. Keep it stable while the function reads it.
- Supply the local ID, valid member records and peer data, free request slots in table order, current time, sessions, generator and an action buffer with payload at offset 24. Own the state, scratch and nested stack regions through return. Reserve at least 65536 bytes for scratch.
- Treat the target and its address, slot flags, member records used for seeding, local ID, available request slots, queue geometry and public send choices as public. Keep keys, request counters, random data and unused storage private.

### Function does

- [Selects the first vacant lookup slot](../../lean/Reference/Discv5LookupStart.lean). Clears its 1848 bytes, copies the target and sets the active flag.
- Scans all 442 node slots in order. Each slot marked 1 contributes one candidate insertion attempt. The resulting list holds at most 16 candidates. Calls `discv5_lookup_advance` once with no requests pending.
- If all four lookup slots are busy, skips seeding and tries to append a 56-byte LOOKUP_DONE record for the target with 0 found. If the action buffer lacks room, it stays unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4256 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4368 bytes on ARM64 or 4512 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_lookup_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `target`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5LookupStartARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5LookupStartX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5LookupStartRISCV64.lean) covers Linux.

## Function `discv5_msg_field`

Finds a field of the message list.

### Signature

```
discv5_msg_field(scratch, k) -> item or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `k` | input | u64 in a register |

### Caller must

- Supply a successfully decoded RLP list in the scratch Items buffer. Keep its header, root, and immediate-child subtree counts readable and stable through return.
- Treat the index and the record layout used for traversal as public. The field payload bytes may remain private.

### Function does

- Returns the asm-rlp `Item` of field k (0 is the request ID), or 0 when the list is shorter.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_msg_field`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the item or 0, not a status.
- Argument order: `scratch`, `k`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, for every unsigned index and every permitted decoded list. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5MsgFieldARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including its eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5MsgFieldX86_64.lean)
- `equal` covers the local RISC-V entry on Linux with a 52-byte executable extent. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5MsgFieldRISCV64.lean)

## Function `discv5_item_uint`

Reads a message field as a number.

### Signature

```
discv5_item_uint(scratch, item) -> value, ok
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `item` | input | asm-rlp `Item`, or 0 |

### Caller must

- Pass a null item or a readable decoded item in stable scratch storage. Keep the payload readable through return when the item is a byte string of a valid length.
- Treat the item metadata and the interpreted payload as public. Use the number only when the second result register is 1.

### Function does

- Returns the number and status 1 for a canonical byte string of at most eight bytes. The empty string encodes zero. A null item, another item kind, a longer string, or a leading zero byte returns status 0.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_item_uint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the number in the result register and ok in the second argument register (rdx on x86-64).
- Argument order: `scratch`, `item`.

### Reference

The Lean reference passes the bytes of the decoded item to EthLib’s `Item.toScalar` after checking its kind and width. [Pinned EthLib definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Rlp/Scalar.lean) · [ABI adapter](../../lean/Reference/Discv5ItemUIntEthLib.lean)

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS, including the raw register values on each rejection path. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ItemUIntARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including the eight-byte return slot and zeroed result registers on rejection. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ItemUIntX86_64.lean)
- `equal` covers the local RISC-V entry on Linux, including the aligned item reads and an 80-byte executable extent. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ItemUIntRISCV64.lean)

## Function `discv5_handle_message`

Handles a decrypted message from the sender of the packet.

### Signature

```
discv5_handle_message(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Provide an aligned, exclusively owned `StepScratch` of at least 65,536 bytes, a live 245,392-byte state, a valid action queue and a private stack. Establish accessible extents independently of buffer headers. Keep the writable regions separate from one another and from executable code.
- Supply the authenticated plaintext as a valid 1,304-byte ByteList at scratch offset 5,472, including its actual offset and length. The payload may be empty, truncated or malformed. Supply the sender, transport, routing and request context required by the reached handler.
- Supply the core ABI, ordinary memory permissions, return path and loaded images for every reached call, including the pinned `rlp_decode` and RISC-V fetch windows. Reserve the decoder and handler frames below the dispatcher's saves. Concurrent callers must use disjoint mutable storage.
- The authenticated message bytes, layout, lengths, call paths and each handler's declared public inputs are public. Protect keys, private transport fields, scratch and temporary stack bytes. The caller controls invocation timing and delivery of queued actions.

### Function does

- Drops inputs shorter than two bytes. Decodes the bytes after the type tag with the pinned RLP decoder. Drops malformed encodings, non-lists and lists without a leading byte string of at most eight bytes.
- Stores the request ID, zero-padded to eight bytes, and its length in scratch. Calls at most one of the PING, PONG, FINDNODE, NODES and TALKREQ handlers. Unsupported tags leave state and queued actions unchanged, including when the request ID has been stored.
- Preserves the selected handler's state changes and queued actions. The handler validates the remaining fields.

### Function never

- Makes a direct OS call, retains borrowed storage or publishes an action on a dispatcher rejection.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- At most 15 execution segments. The wrapper executes at most 79 instructions on x86-64, 89 on ARM64 and 110 on RISC-V. Add the checked bounds for each reached byte copy, RLP decode, field lookup and handler.

### ABI

- Role: L0.
- Symbol: `discv5_handle_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5HandleMessageARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5HandleMessageX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5HandleMessageRISCV64.lean) covers Linux.
- [Proof boundary and trusted tools](../models/handle-message.md)

## Function `discv5_reply`

Finishes the message and sends it to the sender of the packet received.

### Signature

```
discv5_reply(scratch, type, end) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `type` | input | u64 in a register |
| `end` | input | the end of the payload |

### Caller must

- Supply the live state, scratch and action queue required by `discv5_send_message`, with the received sender ID at scratch offset 176 and UDP endpoint at offset 32. Grant the complete extents, including at least 65536 bytes of scratch, independently of embedded lengths.
- Place the concatenated RLP field encodings at offset 11016 and pass their one-past-end address. The type byte, RLP list prefix and fields together must fit 1280 bytes. The old plaintext descriptor and its bytes may be arbitrary.
- Keep code mapped and stable and grant private stack and data permissions throughout both calls. Exclude conflicting peer and pending OS access. Supply the execution and timing profile of the expected statement.
- Treat placement, lengths, session-search decisions and action occupancy as public. Protect the field bytes, keys, counters, stack and unused storage, including during preparation and invocation. Keep the nonce internal. Account for session and generator changes even if no SEND fits. Release only the recorded SEND after the enclosing step succeeds.

### Function does

- Calls `discv5_msg_finish` to build a 1304-byte `ByteList` at scratch offset 5472. The body at byte 24 contains the low type byte followed by the RLP list. For fields and type from a [pinned EthLib message](../../lean/ImportedProofs/Discv5Reply/Ref.lean), the body matches its encoding.
- Calls `discv5_send_message` with the original sender ID and endpoint. Applies its exact session, generator and queue effects, including the four-byte probe on a session miss.

### Function never

- Makes an OS call, retains borrowed buffers or publishes an incomplete SEND.

### Limits

- The wrapper uses 64 bytes on x86-64 including the return address, 96 bytes on ARM64 and 112 bytes on RISC-V.
- Including nested calls, reserve 4112 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4176 bytes on ARM64 or 4288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_reply`, local to its object.
- Uses the section 6 core ABI with arguments `scratch`, `type`, `end` in that order. It returns no status.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5ReplyARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5ReplyX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5ReplyRISCV64.lean) covers Linux.

## Function `discv5_reqid_out`

Writes the request ID received at the start of a payload.

### Signature

```
discv5_reqid_out(scratch) -> position
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply the received request ID and its recorded length of 0 to 8 bytes in `StepScratch`. Provide readable access to those fields and exclusive writable access to the encoded output at `SC_TMP`, with enough room for the ID and its RLP prefix.

### Function does

- Writes the canonical RLP byte string at `SC_TMP` and returns the position immediately after the encoding.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_reqid_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the position, not a status.
- Argument order: `scratch`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. It checks the exact RLP encoding, the returned write position, and preservation of memory outside the output and private stack. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ReqidOutARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the linked RLP call, the exact output bytes and position, and the private stack and return slot. [Expected Lean statement](../../lean/Requirements/Discv5ReqidOutX86_64.lean)
- `equal` covers the local RISC-V entry on Linux under the ordinary RAM and alignment assumptions. It checks the linked RLP call, the exact output and returned position, and the 112-byte private stack. The 82-byte image requires 84 executable bytes for the final compressed return's four-byte fetch. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ReqidOutRISCV64.lean)

## Function `discv5_on_ping`

Answers PING [request-id, enr-seq] with PONG.

### Signature

```
discv5_on_ping(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply the live state, received sender and endpoint, queue, and execution mappings required by `discv5_reply`. Grant at least 65536 accessible scratch bytes independently of embedded sizes. The previous output bytes may be arbitrary.
- Supply the validated request ID at scratch offset 64 and its length from zero through eight at offset 72. Supply the decoded list layout at offset 23776. For a nonempty byte string of up to eight bytes in the second field, its payload must lie within the 1280-byte message area at offset 9408.
- Treat the ID, inspected incoming fields, sender endpoint and local sequence as public. Follow the timing and disclosure rules of `discv5_reply`. Keep keys, randomness, temporary data and stack private. Exclude conflicting access to borrowed storage and keep the code stable throughout the call.

### Function does

- Selects the second field with `discv5_msg_field` and checks its canonical unsigned encoding with `discv5_item_uint`. A missing, list-valued, oversized or noncanonical sequence leaves the state and queue unchanged.
- For a valid sequence, constructs [EthLib PONG](../../lean/ImportedProofs/Discv5OnPing/Ref.lean) with the original request ID, local sequence, sender IP (4 or 16 bytes) and port. The port scalar uses all eight bytes of the event field. Values above 65535 have an exact RLP encoding but fall outside the EthLib UDP port type. Calls `discv5_reply` with type 2 and the end pointer. Its session, generator and queue effects include the session-miss probe and the case where no SEND fits.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

- Including nested calls, reserve 4176 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4272 bytes on ARM64 or 4400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_ping`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnPingARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnPingX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnPingRISCV64.lean) covers Linux.

## Function `discv5_on_pong`

Takes PONG [request-id, enr-seq, ip, port] for a PING sent.

### Signature

```
discv5_on_pong(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply a live state and action queue, at least 65536 accessible scratch bytes, and a validated PONG list. Put the sender ID at scratch offset 176, the source endpoint at 32, the request ID at 64 and its length from zero to eight at 72.
- Supply the public decoded list layout at scratch offset 23776. The descriptor table starts at its aligned relative offset. Keep the inspected nonempty byte strings up to 16 bytes inside the 1280-byte message area at offset 9408.
- Maintain the 32 request slots and the routing table. Every occupied PING is a check with purpose 2. Supply the live peer and transport state required by `discv5_request_start` if a refresh is due.
- Treat the inspected fields and offsets, IDs, addresses, matching and routing data, sequences, clock, queue sizes, selection and encoding choices, and linked call targets as public. Keep keys, randomness, stack contents, unused space and temporary bytes private. Preserve the code and mappings and exclude conflicting access to borrowed storage until return. The caller controls invocation timing and releases only the accounted actions after a successful enclosing step.

### Function does

- Leaves the data unchanged when the ID length differs from eight, the sequence fails canonical unsigned decoding or no PING matches the ID, sender and source.
- Appends an 80-byte ENDPOINT action for a four-byte or sixteen-byte IP and a canonical port below 65536 when there is room. Zeroes unused IP bytes.
- Ends the matching check as passed even if the observation was invalid or the queue was full. If the peer remains present and its stored sequence is older, starts FINDNODE [0] using the first vacant request slot. The nested transport accounts for the SEND or the lack of queue space.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

- Including nested calls, reserve 4336 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4464 bytes on ARM64 or 4624 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_pong`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnPongARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnPongX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnPongRISCV64.lean) covers Linux.

## Function `discv5_on_talkreq`

Answers TALKREQ with an empty TALKRESP.

### Signature

```
discv5_on_talkreq(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply the live receive state, peer, endpoint, queue and mappings required by `discv5_reply`. Grant at least 65536 bytes of scratch independently of the stored size. The old payload and plaintext bytes may be arbitrary.
- Place the validated request ID at scratch offset 64 and its length from zero through eight at offset 72 as a little-endian u64. As in `discv5_reqid_out`, the ID and its length are public.
- Supply the execution and timing profile in the expected statement. Keep code stable and exclude conflicting access to private data and stack throughout the call. Keep keys, nonce and spills private. Release only an accounted SEND after a successful enclosing step.

### Function does

- Calls `discv5_reqid_out` and appends the RLP empty byte string at its returned pointer. Calls `discv5_reply` with type 6 and the new end pointer. The plaintext matches [EthLib TALKRESP](../../lean/ImportedProofs/Discv5OnTalkReq/Ref.lean) with the original ID and an empty response.
- Applies the session, generator and queue effects of `discv5_reply`, including the session-miss probe and the case where no SEND fits.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4176 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4272 bytes on ARM64 or 4400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_talkreq`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnTalkReqARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnTalkReqX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnTalkReqRISCV64.lean) covers Linux.

## Function `discv5_result_record`

Gives the record of a FINDNODE result.

### Signature

```
discv5_result_record(scratch, result) -> bytes, length
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `result` | input | a table slot, or 0 for the local record |

### Caller must

- Pass a valid table slot or zero. For zero, keep the scratch state pointer and local record readable and stable. For a slot, keep its record readable and stable.
- Keep the selected record within its State or Slot storage and at most 300 bytes long. Treat the selector, storage addresses, and call layout as public.

### Function does

- Returns the address and length of the record. The result is a read-only borrow of the selected storage.

### Function never

- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_result_record`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the bytes in the result register and the length in the second argument register (rdx on x86-64).
- Argument order: `scratch`, `result`.

### Proofs

- `equal` covers the local ARM64 entry on Linux, Windows, and macOS. Its trace reveals the selector and accessed locations. The ABI result includes the selected record length. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ResultRecordARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS, including consumption of the eight-byte return slot. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ResultRecordX86_64.lean)
- `equal` covers the local RISC-V entry on Linux using aligned ordinary RAM reads for the selected record and its length. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5ResultRecordRISCV64.lean)

## Function `discv5_nodes_send`

Sends one NODES message with some results.

### Signature

```
discv5_nodes_send(scratch, start, end, total, bytes) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `start` | input | u64 |
| `end` | input | u64 |
| `total` | input | u64 |
| `bytes` | input | u64 |

### Caller must

- Supply the live state, sender endpoint, session and action queue required by `discv5_reply`. Provide at least 65536 accessible scratch bytes independently of the size header. Supply the validated ID at offset 64 and its length from zero through eight at offset 72.
- Use a half-open result range with `0 ≤ start ≤ end ≤ 16`. The selector array starts at scratch offset 13408. A zero selector borrows the local record. Each other selector points to an accessible 448-byte routing slot in the state. Each record is a canonical RLP item of at most 300 bytes. Set `bytes` to the sum of their encoded lengths, at most 1000.
- Keep the code and borrowed storage stable and exclude conflicting access until return. The ID, result selectors and records, range, total, destination and public choices of `discv5_reply` are public. Keep keys, randomness, other scratch and stack data private.

### Function does

- Encodes the [EthLib NODES message](../../lean/ImportedProofs/Discv5NodesSend/Ref.lean) with the request ID, total and records in order. An empty range produces an empty record list.
- Calls `discv5_reply` with type 4 and the end pointer. Its session, generator and queue effects include the session-miss probe and the case where no SEND fits.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

- Including nested calls, reserve 4176 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4272 bytes on ARM64 or 4400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_nodes_send`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `start`, `end`, `total`, `bytes`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5NodesSendARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5NodesSendX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5NodesSendRISCV64.lean) covers Linux.

## Function `discv5_nodes_pack`

Packs the results into NODES packets.

### Signature

```
discv5_nodes_pack(scratch, count, send, total) -> packets
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `count` | input | u64 |
| `send` | input | u64 |
| `total` | input | u64 |

### Caller must

- Supply the live state, sender endpoint, session and action queue required by [`discv5_reply`](#function-discv5_reply). Provide at least 65536 accessible scratch bytes, independently of the size header. Place the validated ID at offset 64 and its length from zero through eight at offset 72.
- Supply at most 16 selectors at scratch offset 13408. Each is zero for the local record or names an accessible 448-byte routing slot in state. Each record must be a canonical RLP item of at most 300 bytes. Keep the eight-byte length and 300-byte record area separate from the generator cursor and session table.
- Keep code and borrowed storage live and exclude conflicting access until return. The ID, selectors, records, count, mode, total, destination and public choices of each send are public. Protect keys, randomness and unused scratch and stack bytes. The caller controls preparation, timing and use of the returned count and encrypted actions.

### Function does

- Returns the number of packets in the [greedy partition](../../lean/ImportedProofs/Discv5NodesPack/Ref.lean). Each packet holds the longest remaining prefix with at most 1000 encoded record bytes. An empty result list produces one empty packet.
- With `send = 0`, counts only. Otherwise calls [`discv5_nodes_send`](#function-discv5_nodes_send) once per group in order with the supplied total. Each call uses the preceding call's updated session, generator and action queue, including when there was no room for a SEND. The caller owns queued actions.

### Function never

- Changes the state or action queue in count-only mode.
- Makes an OS call.

### Limits

- Its own frame takes 80 bytes on x86-64 including the return address, 96 bytes on ARM64 or 112 bytes on RISC-V.
- Including nested calls, reserve 4256 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4368 bytes on ARM64 or 4512 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_nodes_pack`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the packet count, not a status.
- Argument order: `scratch`, `count`, `send`, `total`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5NodesPackARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5NodesPackX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5NodesPackRISCV64.lean) covers Linux.

## Function `discv5_on_findnode`

Answers FINDNODE [request-id, [distance, ...]] with NODES.

### Signature

```
discv5_on_findnode(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply a decoded public RLP message in StepScratch with a valid preorder table at offset 23776 and valid descriptor offsets into the packet. Provide at least 65536 accessible scratch bytes independently of its size header. Keep the request ID, sender, session, state and queue valid for [NodesPack](#function-discv5_nodes_pack).
- Provide the local ID, routing slots and canonical records required by the [input contract](../../lean/ImportedProofs/Discv5OnFindNode/InputAt.lean). Keep the image and borrowed data live, and exclude conflicting access through return.
- Treat the query, descriptor offsets, routing data, records, request ID, source, layout and public send choices as public. Protect private transport data, keys, randomness and unused storage during preparation, invocation and use of the encrypted actions. The caller controls invocation timing and owns queued actions.

### Function does

- Ignores an absent or non-list distance field. Rejects the entire response on an invalid scalar, even after collecting 16 distances.
- Takes the first 16 distinct distances up to 256.
- Gives the local record for distance 0, else live members at exactly that log distance, up to 16 records.
- Counts 1 to 6 NODES packets, including one empty packet for an empty result. Calls [NodesPack](#function-discv5_nodes_pack) again to send each group in order with that same total, subject to the transport and queue limits.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4336 bytes below the incoming x86-64 stack pointer plus the eight-byte return slot, 4464 bytes on ARM64 or 4624 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_findnode`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnFindNodeARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnFindNodeX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnFindNodeRISCV64.lean) covers Linux.

## Function `discv5_nodes_record`

Takes one record of a NODES answer.

### Signature

```
discv5_nodes_record(scratch, item, request, lookup) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `item` | input | asm-rlp `Item` |
| `request` | input | `Request` |
| `lookup` | state | `Lookup`, or 0 |

### Caller must

- Pass an aligned `StepScratch` of at least 65,536 bytes. Set up the current time, the aligned 245,392-byte state and an aligned action buffer of at least 24 bytes. Establish all extents independently. Store those sizes in the headers. The action capacity and used payload are multiples of eight, and the header plus used payload must fit.
- Supply a 32-byte asm-rlp descriptor in the scratch item array. A list must describe its canonical RLP payload in the received message of at most 1,280 bytes, with room for its original prefix. Its contents may fail ENR validation. Provide one of the 32 request slots with the answering node ID and up to three counted distances. Pass zero or one of the four lookup slots with at most 16 active candidates.
- Keep exclusive ownership of the state, scratch, actions and private stack until return. Keep these regions disjoint. Other calls may use separate storage. Establish the core ABI, stable code and decoder bindings, executable return path and ordinary RAM permissions. Provide 2,064 bytes below entry SP on ARM64, 2,000 bytes plus the readable caller return slot on x86-64, or 2,176 bytes on RISC-V. Map the final four-byte instruction fetch window on RISC-V.
- Treat the descriptor and wire bytes, request, register context, placement, code bindings, routing decision inputs, lookup target, active IDs and queue occupancy as public. On ARM64 reserve the decoder's immutable staging area for public data, including unused bytes. Keep remaining workspace, stack, candidate payloads and counters private. Control preparation, invocation timing and publication of results.

### Function does

- Ignores byte strings and records whose encoding exceeds 300 bytes. Checks the entire list encoding including its prefix. Ignores invalid ENRs, missing endpoints, UDP ports at or below 1024, unrequested distances from the responder and the local node ID.
- For a new ID in a supplied lookup, attempts to queue NODE_FOUND, increments the 64-bit discovery counter modulo 2⁶⁴ and applies the candidate insertion policy. The count advances even when the queue is full or the node falls outside the closest 16.
- Submits each admitted record to [the routing policy](#function-discv5_node_add), including known candidates and records received without a lookup.

### Function never

- Makes an OS call, retains a borrowed pointer or publishes private lookup padding.

### Effects

- The caller owns the queue and any successfully appended NODE_FOUND record. A failed reservation leaves the queue unchanged. Subsequent candidate and routing decisions preserve committed action bytes. The caller remains responsible for delivery and completion accounting.

### Limits

- Stack of its own is 80 bytes on x86-64 (return address included), 96 bytes on ARM64 and 112 bytes on RISC-V.
- The instruction bound includes 400 wrapper instructions, the linked ENR decoder bound and the bounded copy, filtering, lookup and routing calls in each ISA's `stepLimit`.

### ABI

- Role: L0.
- Symbol: `discv5_nodes_record`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `item`, `request`, `lookup`.

### Proofs

The `equal` statements relate the [pinned RLP, ENR and lookup reference](../../lean/Reference/Discv5NodesRecord.lean) to all eleven linked calls and the wrapper. They cover rejection, routing, action bytes, the lookup update, memory permissions, return state and termination. Timing charges the wrapper and nested architectural traces. Only the routing decision and newly appended action may be published.

- [ARM64 expected statement](../../lean/Requirements/Discv5NodesRecordARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5NodesRecordX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5NodesRecordRISCV64.lean) for Linux.

## Function `discv5_on_nodes`

Takes NODES [request-id, total, [record, ...]] for a FINDNODE sent.

### Signature

```
discv5_on_nodes(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply an aligned `StepScratch` of at least 65,536 bytes, a live 245,392-byte state and an aligned action queue with at least its 24-byte header. Establish the accessible sizes independently of their headers. The queue capacity and used payload must be multiples of eight, with the used payload inside the buffer.
- Supply the decoded NODES list at scratch offset 23776, the sender ID at 176, the source endpoint at 32, and a request ID of zero to eight bytes at 64 with its length at 72. Keep the descriptor table and its relative offsets valid. Each list record must describe its original canonical RLP payload and prefix in the 1,280-byte message area at offset 9408. ENR validation may fail.
- Maintain the routing table, 32 request slots and four lookup slots. Supply at most three requested distances and at most 16 candidates per active lookup. Provide the current time and the peer, session and transport state required for a successful `discv5_request_end` and its follow-up calls.
- Keep the state, scratch, queue and stack disjoint and exclusively owned through return. Other calls may use separate storage. Maintain the core ABI, stable linked code, return path and decoder bindings, and ordinary RAM permissions for each reachable call. Keep the RISC-V instruction fetch windows mapped.
- Treat the inspected message and record data, descriptor locations, request matching data, routing decisions, candidate IDs and control fields, fixed platform context, clock, queue sizes, transport choices and loader grants as public. Protect private keys, session material, randomness, unused storage and temporary data. The enclosing caller controls invocation timing and delivery of accounted actions.

### Function does

- Leaves the state and queue unchanged for an ID of the wrong length, an invalid unsigned total, a missing record list or an unmatched FINDNODE response.
- Visits records in wire order through `discv5_nodes_record`. Preserves previously queued actions and accounts for routing decisions and any FOUND records.
- On the first packet, clamps the total to the range 1 through 5. Counts each accepted packet using the stored total. If more packets are due, sets the deadline to the current time plus 1,000 milliseconds. Otherwise ends the request as successful and accounts for any lookup sends or completion.

### Function never

- Makes an OS call, retains a borrowed buffer or exposes private lookup padding.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4,336 bytes below the incoming stack pointer plus the eight-byte return slot on x86-64, 4,464 bytes on ARM64 or 4,624 bytes on RISC-V.
- The checked route has at most 5,143 segments, including at most 1,280 record visits. The instruction budget sums the local traces and the individual callee bounds.

### ABI

- Role: L0.
- Symbol: `discv5_on_nodes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnNodesARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnNodesX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnNodesRISCV64.lean) covers Linux.

## Function `discv5_on_message_packet`

Takes an ordinary message packet.

### Signature

```
discv5_on_message_packet(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply an aligned, exclusively owned `StepScratch` of at least 65,536 bytes, a live 245,392-byte state, an action queue with valid capacity and used count, and a private stack. Establish accessible extents independently of headers and separate writable storage from code and other concurrent calls.
- Supply an ordinary packet accepted by packet decoding, its matching decoded header at scratch offset 136 and its 1,304-byte ByteList at offset 8,080. Provide the sender, endpoint, clock sample and consistent session, node, challenge and random state. Authentication may fail.
- Establish the core ABI, loaded code, permissions, memory mappings, stack for nested calls and the transport and routing prerequisites of the selected message handler. Retain ownership through return and account for delivery of published actions.
- Protect keys, rejected plaintext, private state, scratch and stack bytes. Invocation timing, lengths, addresses, table search tests and authentication success are public. Authenticated bytes enter the message handler's disclosure policy.

### Function does

- Looks up the sender ID and endpoint. On a successful authenticated open, refreshes that session's timestamp and dispatches the plaintext, including malformed message bodies.
- On a miss or authentication failure, clears expired challenge timestamps and reuses the matching live WHOAREYOU or creates a new one. Creation consumes two random draws.
- Publishes the response when 120 bytes remain after the action queue header and used bytes. Otherwise leaves the queue unchanged and retains the completed challenge state changes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_message_packet`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnMessagePacketARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnMessagePacketX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnMessagePacketRISCV64.lean) covers Linux.
- [Proof boundary and trusted tools](../models/on-message-packet.md)

## Function `discv5_on_whoareyou`

Answers a WHOAREYOU for a waiting request with a handshake.

### Signature

```
discv5_on_whoareyou(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Provide the decoded WHOAREYOU challenge in `StepScratch` and the initialized state, generator and action buffer for the current step.
- Maintain valid request counts and message lengths in all 32 slots. The matching waiting request must identify the peer used for the handshake.
- Keep the local record within 300 bytes and reserve space for the handshake and any retransmissions.

### Function does

- Matches the request by nonce; a request already answered once is left alone.
- Draws one 32-byte ephemeral private key for a matching waiting request. If the draw is invalid, consumes that draw and leaves the request waiting with its original deadline. No session or packet is produced.
- For a valid draw, derives the keys with `discv5_derive_keys` and signs the ID proof with `discv5_id_sign`.
- Stops on a signing failure without installing a session or sending the handshake. The random bytes already drawn remain consumed.
- Adds the local record when the challenge sequence number is older.
- Sends the request again in a handshake packet, then the other waiting requests to the node.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_whoareyou`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

The [Lean reference](../../lean/Reference/Discv5OnWhoareyou.lean) specifies
the effects of the request lookup, each failure path, session installation
and packet delivery. The two-run statements compare instruction and memory
traces for calls with the same public layout, lookup decisions, cryptographic
status and packet and retransmission metadata. They track the bytes released
by the send and resend operations separately.

- [ARM64 expected statement](../../lean/Requirements/Discv5OnWhoareyouARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5OnWhoareyouX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5OnWhoareyouRISCV64.lean) for Linux.

## Function `discv5_on_handshake`

Takes a handshake packet for a WHOAREYOU sent.

### Signature

```
discv5_on_handshake(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply an aligned, exclusively owned `StepScratch` of at least 65,536 bytes, its live 245,392-byte state, an action queue with valid capacity and used count, and a private stack with room for nested calls. Establish accessible extents independently of untrusted headers. Keep writable storage separate from code and concurrent operations.
- Provide a decoded handshake packet with its matching header at scratch offset 136, packet ByteList at offset 8,080, sender, endpoint, recipient and clock sample. The embedded record, ID proof, ephemeral key and encrypted message may all be invalid.
- Establish the core ABI, loaded images, memory grants and the challenge, peer, session, routing, random and reply invariants. Supply a consistent handler directory for either a cached peer or the routing update resulting from a checked record. Retain ownership through return and account for any published actions.
- Control preparation and invocation timing. Keep private scalars, session keys, rejected plaintext, temporary data, volatile registers and stack private. Supply the public parser context and ENR transport bytes. The public inputs and permitted disclosures are listed in the [proof boundary](../models/on-handshake.md).

### Function does

- Scans for a live challenge matching the sender and endpoint, clearing expired timestamps. A missing challenge ends processing.
- Checks a supplied record and matches its node ID to the sender. Only an absent record selects the cached peer lookup.
- Checks the identity proof, derives the responder keys and authenticates the encrypted message. On rejection, preserves the action queue and all state except the challenge scan timestamps.
- On acceptance, installs the session, consumes the selected challenge, submits any supplied record to the routing table and dispatches the authenticated plaintext. These changes survive rejection of a malformed message body by the handler.

### Function never

- Publishes a session, consumes a live challenge or dispatches a message before authentication succeeds.
- Falls back to a cached peer after rejecting a supplied record.
- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_handshake`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5OnHandshakeARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnHandshakeX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnHandshakeRISCV64.lean) covers Linux.
- [Proof boundary and trusted tools](../models/on-handshake.md)

## Function `discv5_on_datagram`

Takes a received datagram.

### Signature

```
discv5_on_datagram(scratch, event) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `event` | input | `DatagramEvent` |

### Caller must

- Establish the accessible extents independently of the size fields. Supply an aligned workspace of at least 65,536 bytes and a stable kind-1 event with family 4 or 6, length at most 1,280 and at least 56 + length accessible bytes. The packet may be empty or malformed.
- Set up the current step's state pointer, local node ID, tick, generator and action space. Keep the event separate from writable storage. Reserve the state, workspace and private stack for the call and its callees. Concurrent calls may use disjoint storage.
- Establish the core ABI and stable loader mappings, including the copy routine, packet decoder, three handlers and their callees. Provide their stack and memory grants at reachable calls. On RISC-V use ordinary RAM, map the final four-byte instruction fetch and supply a populated register file and platform mappings when a handler returns.
- Treat packet bytes, node ID, address-family branch and buffer placement as public. Apply the selected handler's disclosure policy to its inputs and results. Keep temporary data private and control invocation timing and publication of actions.

### Function does

- Copies the sender, including the full port word, and clears the twelve unused address bytes for IPv4.
- Copies the packet to scratch and decodes it using the local node ID. A decode failure returns without calling a handler.
- On success, initializes the empty message buffer and calls the message, WHOAREYOU or handshake handler selected by the decoded flag.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_datagram`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `event`.

### Proofs

The [Lean reference](../../lean/Reference/Discv5OnDatagram.lean) specifies
the sender, packet and decoded header handed to the selected handler. The
two-run statements compare caller observations, both copy traces and the
decoder trace. They use the selected handler's rules for trace equivalence,
timing and disclosure. On RISC-V the caller accounts for its own effects
before and after dispatch separately from the handler's effects.

- [ARM64 equal](../../lean/Requirements/Discv5OnDatagramARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5OnDatagramX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5OnDatagramRISCV64.lean) covers Linux.

## Function `discv5_on_add_node`

Adds a record from an event to the table.

### Signature

```
discv5_on_add_node(scratch, event) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `event` | input | `AddNodeEvent` |

### Caller must

- Pass an aligned `StepScratch` of at least 65,536 bytes and a kind-2 `AddNodeEvent` with room for the indicated record. Establish the accessible extents independently and set the size fields to those extents. The record may be malformed or longer than 300 bytes.
- Set up the step context, including the aligned 245,392-byte state and current time. Keep exclusive ownership of the state, workspace and private stack until return. Keep the event stable and separate from those regions. Other calls may use disjoint storage.
- Establish the core ABI, stable loader bindings, verified ENR decoder environment and executable return path. Supply 2,064 bytes below entry SP on ARM64, 1,984 bytes plus a readable caller return slot on x86-64, or 2,176 bytes on RISC-V. Provide ordinary, nonaliasing RAM on RISC-V and map the final four-byte fetch window, including two bytes beyond the last compressed instruction.
- Treat event bytes and length, placement, initial register context and routing decision inputs as public. On ARM64 the decoder's immutable transport includes the record staging area, including unused bytes. Reserve that area for public data. Keep other temporary storage private and control invocation timing and publication of results.

### Function does

- Ignores oversized records without decoding them. Otherwise copies the event bytes, validates the ENR and submits the authenticated record to the routing policy on success. A rejected record leaves the state unchanged.
- Applies the same endpoint, slot selection, record and timer rules as [`discv5_node_add`](#function-discv5_node_add). Returns without a status.

### Function never

- Makes an OS call, retains the event or changes state outside the routing table and refresh timer.

### Limits

- Stack of its own including the incoming return address on x86-64 is 64 bytes on x86-64, 96 bytes on ARM64 and 112 bytes on RISC-V.
- In addition to the linked ENR decoder bound, the instruction limits are 259,111 on x86-64, 217,317 on ARM64 and 252,166 on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_on_add_node`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `event`.

### Proofs

The `equal` proofs connect the [pinned ENR check and routing reference](../../lean/Reference/Discv5OnAddNode.lean) to the linked code. They cover the early return, rejected records, successful routing, call and return conventions, memory permissions, concurrent loans and confinement of writes. The timing model charges the observed wrapper and nested instruction traces. The only public state changes are those authorized by the routing decision.

- [ARM64 expected statement](../../lean/Requirements/Discv5OnAddNodeARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5OnAddNodeX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5OnAddNodeRISCV64.lean) for Linux.

## Function `discv5_record_change`

Changes the local record for SET_ENDPOINT or SET_ENTRY.

### Signature

```
discv5_record_change(scratch, event) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |
| `event` | input | `SetEndpointEvent` or `SetEntryEvent` |

### Caller must

- Validate the event before calling. A SET_ENTRY key must be available to the application.
- Provide exclusive, eight-byte-aligned access to the first 2096 bytes of State with a valid private key and a well-formed, strictly sorted local entry table.
- Keep the event readable and separate from writable storage. Provide a private stack, a valid StepScratch with 1544 writable temporary bytes, and a disjoint action buffer with at least 328 bytes free after the header and prior actions.
- Protect the private key, stack and scratch. Keep invocation timing and addresses independent of secrets. The event, sequence, entries, action cursor, build status and published record may be public.

### Function does

- Sets the entries, adds 1 to the sequence number, signs the record again, and adds a RECORD action.
- Restores the complete entry table and sequence number on a full table, oversized record or signing failure. These outcomes preserve the signed record and produce no RECORD action.

The [Lean reference](../../lean/Reference/Discv5RecordChange.lean) takes the
number of action bytes already used. A successful update appends one
8-byte-aligned RECORD containing the new signed ENR. A rejected update
leaves the action cursor unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_record_change`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`, `event`.

### Proofs

The caller establishes the state, event, stack, scratch and action-buffer loans. The loader supplies the linked images, permissions and platform mappings. The two executions can have different private keys and schedules. They agree on the public inputs and, when the setter succeeds, on the released build status and record. The proofs compare the wrapper and callee traces, the reference outcome, the cursor and the appended bytes.

- [ARM64 expected statement](../../lean/Requirements/Discv5RecordChangeARM64.lean) for Linux, macOS and Windows.
- [x86-64 expected statement](../../lean/Requirements/Discv5RecordChangeX86_64.lean) for Linux, macOS and Windows.
- [RISC-V expected statement](../../lean/Requirements/Discv5RecordChangeRISCV64.lean) for Linux.

## Function `discv5_timers`

Runs the timers of a step.

### Signature

```
discv5_timers(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply an aligned `StepScratch` of at least 65,536 bytes, a live 245,392-byte state and an aligned action buffer with at least its 24-byte header. Establish accessible sizes independently of headers. Queue capacity and used payload must be multiples of eight and the used payload must fit.
- Maintain the routing table, 32 request slots and four lookup slots, with at most three requested distances and at most 16 candidates per active lookup. Supply a consistent clock sample and valid peer, session, queue and transport data for each request retirement, request allocation, lookup start and lookup advance. Account for earlier actions when establishing later slot contents.
- Own the state, scratch, queue and stack exclusively through return. Keep them disjoint and separate from the stable executable image. Use the core ABI, valid return path, ordinary RAM permissions and loader bindings at each reachable call, including RISC-V instruction fetch windows. Concurrent calls must use separate mutable storage.
- Treat time, deadlines, occupancy, control fields, routing and lookup IDs, allocation decisions, action geometry, transport choices and trace bindings as public. Protect keys, private session fields, randomness and temporary storage. The caller controls invocation timing and delivery of queued actions.

### Function does

- Inspects requests in slot order. Ends each occupied request whose deadline has arrived, treating a nonzero received count as success.
- When the ping deadline arrives, schedules the next scan in 1,000 ms. Selects the earliest due live member without a pending check, breaking ties by slot order. If a request is allocated, marks the check pending and sets its next check 30,000 ms ahead.
- When the nonzero refresh deadline arrives, schedules the next refresh in 1,800,000 ms and starts a lookup of the local node ID.
- Advances all four lookups in order, accounting for each send or completion. Deadline additions use unsigned 64-bit arithmetic.

### Function never

- Makes an OS call or retains borrowed storage.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including nested calls, reserve 4,328 bytes on x86-64 including the return slot, 4,464 bytes on ARM64 or 4,624 bytes on RISC-V.
- At most 558 segments and 13,392 local instructions, plus the checked budgets for each reached callee.

### ABI

- Role: L0.
- Symbol: `discv5_timers`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- [ARM64 equal](../../lean/Requirements/Discv5TimersARM64.lean) covers Linux, Windows and macOS.
- [x86-64 equal](../../lean/Requirements/Discv5TimersX86_64.lean) covers Linux, Windows and macOS.
- [RISC-V equal](../../lean/Requirements/Discv5TimersRISCV64.lean) covers Linux.

## Function `discv5_wakeup`

Adds the WAKEUP action.

### Signature

```
discv5_wakeup(scratch) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `scratch` | scratch | `StepScratch` |

### Caller must

- Supply stable readable timer state and a valid action buffer, and keep the private stack separate from the timer, action, and code regions.
- Keep the refresh-enabled and active-request indicators public for the architectural trace model.
- On Linux RISC-V, also treat the addresses used by the function and action-buffer occupancy as public. Supply the ordinary-RAM grants and separate loans for the wrapper and nested action stack.

### Function does

- Gives the earliest of the next check, the next refresh and the request deadlines.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `discv5_wakeup`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `scratch`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. It checks the earliest deadline, the linked `discv5_action` call, the action record, and the first return within 424 retired instructions. [Expected Lean statement](../../lean/Requirements/Discv5WakeupARM64.lean)
- `equal` covers the local x86-64 entry on Linux, Windows, and macOS. It checks the earliest deadline over all 32 slots, the linked `discv5_action` call, the exact WAKEUP record, and the first return within 352 retired instructions. [Target assumptions](../models/byte-helpers.md#assumptions) · [Expected Lean statement](../../lean/Requirements/Discv5WakeupX86_64.lean)
- `equal` covers Linux RISC-V. It checks the earliest deadline over all 32 slots, the linked `discv5_action` call, the published count and WAKEUP record, and the first return within 554 modeled steps. The public trace is independent of deadline values. [Expected Lean statement](../../lean/Requirements/Discv5WakeupRISCV64.lean)

## Type `Config`

The input of `discv5_init`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key` | 32 bytes | The private key |
| 32 | `seq` | u64 | The first record sequence number, at least 1 |
| 40 | `entropy` | 32 bytes | Random bytes for the DRBG |
| 72 | `now` | u64 | Milliseconds |
| 80 | `endpoint` | `Endpoint` | The address and port for the record; family 0 for none, port 0 for no port |
| 112 | `bucket_ip_limit` | u64 | The most table nodes of one bucket in one subnet; 0 for no limit |
| 120 | `table_ip_limit` | u64 | The most table nodes in one subnet; 0 for no limit |
| 128 | `subnet4` | u64 | The prefix length of an IPv4 subnet in bits; above 32 counts as 32 |
| 136 | `subnet6` | u64 | The prefix length of an IPv6 subnet in bits; above 128 counts as 128 |
| 144 | `limit_lan` | u64 | 0: local network addresses are left out of the limits; else they count |

### Rules

- Size: 152 bytes.
- The IP limits count members and replacements together.
- Both limits 0: no IP limit applies.
- go-ethereum v1.17.10 `p2p/discover`: 2, 10, 24, 24 and 0.
- nim-eth at 57da57b, `discoveryv5`: 2 and 10, with /24 IPv4 and /64 IPv6 subnets.
- sigp discv5 0.12.0 with `ip_limit`: 2 and 10 for IPv4 /24 subnets only, local addresses included.

## Type `Tick`

The time and fresh random bytes for a step.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `now` | u64 | Milliseconds, never decreasing |
| 8 | `entropy` | 32 bytes | Random bytes |

### Rules

- Size: 40 bytes.

## Type `Endpoint`

An IP address and UDP port.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `port` | u64 | The UDP port |
| 8 | `family` | u64 | 4 or 6 |
| 16 | `address` | 16 bytes | An IPv4 address uses the first 4; the rest are zero |

### Rules

- Size: 32 bytes.
- Endpoints are equal when all 32 bytes are equal.

## Type `State`

The node: keys, DRBG, record, timers and tables, at fixed offsets.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `private_key` | 32 bytes | Secret |
| 32 | `public_key` | 33 bytes | Compressed |
| 72 | `node_id` | 32 bytes | The node ID |
| 104 | `seq` | u64 | The local record sequence number |
| 112 | `drbg_key` | 32 bytes | Secret |
| 144 | `drbg_count` | u64 | DRBG blocks drawn |
| 152 | `now` | u64 | The time of the last step |
| 160 | `next_ping` | u64 | The next liveness check |
| 168 | `next_refresh` | u64 | The next refresh lookup; 0 until the table has a node |
| 176 | `req_id` | u64 | The last request ID |
| 184 | `record_len` | u64 | Record bytes |
| 192 | `record` | 300 bytes | The local record |
| 496 | `entry_count` | u64 | Entries in use |
| 504 | `entries` | [`LocalEntry`](enr.md#type-localentry) [16] | Sorted by key |
| 2056 | `bucket_ip_limit` | u64 | From the config |
| 2064 | `table_ip_limit` | u64 | From the config |
| 2072 | `subnet4` | u64 | From the config, at most 32 |
| 2080 | `subnet6` | u64 | From the config, at most 128 |
| 2088 | `limit_lan` | u64 | From the config, 0 or 1 |
| 2096 | `nodes` | `NodeSlot` [442] | The node table |
| 200112 | `sessions` | `Session` [256] | Session keys |
| 228784 | `challenges` | `ChallengeSlot` [32] | WHOAREYOU packets sent |
| 233136 | `requests` | `Request` [32] | Requests waiting |
| 238000 | `lookups` | `Lookup` [4] | Running lookups |

### Rules

- Size: 245392 bytes (`DISCV5_STATE_SIZE`).
- It holds no pointers and can be copied as one block.
- It holds secrets: the private key, the DRBG key and session keys.

## Type `NodeSlot`

A slot of the node table.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | 32 bytes | The node ID |
| 32 | `pubkey` | 33 bytes | Compressed public key |
| 72 | `endpoint` | `Endpoint` | Its UDP endpoint |
| 104 | `state` | u8 | 0 free, 1 member, 2 replacement |
| 105 | `bucket` | u8 | 0 to 16 |
| 106 | `live` | u8 | 1 after a PONG |
| 107 | `fails` | u8 | Failed checks in a row |
| 108 | `pinging` | u8 | 1 while a check waits |
| 112 | `seq` | u64 | Record sequence number |
| 120 | `added` | u64 | When it was added |
| 128 | `check` | u64 | When to check it next |
| 136 | `record_len` | u64 | Record bytes |
| 144 | `record` | 300 bytes | The record |

### Rules

- Size: 448 bytes.
- 17 buckets of 16 members and 10 replacements.

## Type `Session`

Session keys for a node ID and endpoint.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | 32 bytes | The node ID |
| 32 | `endpoint` | `Endpoint` | Its UDP endpoint |
| 64 | `used` | u64 | Last use plus 1; 0 marks a free slot |
| 72 | `write_key` | 16 bytes | Secret |
| 88 | `read_key` | 16 bytes | Secret |
| 104 | `counter` | u64 | Messages sent |

### Rules

- Size: 112 bytes.

## Type `ChallengeSlot`

A WHOAREYOU sent and not yet answered.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | 32 bytes | The node ID |
| 32 | `endpoint` | `Endpoint` | Its UDP endpoint |
| 64 | `sent` | u64 | Time plus 1; 0 marks a free slot |
| 72 | `data` | 63 bytes | The unmasked WHOAREYOU |

### Rules

- Size: 136 bytes.
- Valid for `DISCV5_CHALLENGE_TIMEOUT`.

## Type `Request`

A PING or FINDNODE sent and waiting.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | 32 bytes | The node ID |
| 32 | `pubkey` | 33 bytes | Compressed public key |
| 72 | `endpoint` | `Endpoint` | Its UDP endpoint |
| 104 | `req_id` | u64 | Sent as 8 bytes big endian |
| 112 | `nonce` | 12 bytes | Of the last packet sent |
| 124 | `state` | u8 | 0 free, 1 waiting, 2 handshake sent |
| 125 | `type` | u8 | PING or FINDNODE |
| 126 | `purpose` | u8 | 1 lookup, 2 check, 3 record refresh |
| 127 | `lookup` | u8 | The lookup slot |
| 128 | `deadline` | u64 | When it fails |
| 136 | `dist_count` | u8 | Distances asked |
| 137 | `got` | u8 | NODES packets received |
| 138 | `total` | u8 | NODES packets announced |
| 140 | `distances` | u16 [3] | The distances |

### Rules

- Size: 152 bytes.

## Type `Lookup`

A lookup and its candidates.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `target` | 32 bytes | The node ID looked up |
| 32 | `active` | u64 | 1 while running |
| 40 | `found` | u64 | Records found |
| 48 | `count` | u64 | Candidates |
| 56 | `candidates` | `Candidate` [16] | Closest first |

### Rules

- Size: 1848 bytes.

## Type `Candidate`

A node a lookup may ask.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | 32 bytes | The node ID |
| 32 | `pubkey` | 33 bytes | Compressed public key |
| 72 | `endpoint` | `Endpoint` | Its UDP endpoint |
| 104 | `state` | u64 | 0 new, 1 asked, 2 answered, 3 failed |

### Rules

- Size: 112 bytes.

## Type `StepScratch`

The workspace of `discv5_step`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |

### Rules

- `size` is at least `DISCV5_SCRATCH_SIZE` (65536).
- The step lays out its own fields after `size`; they are not an interface.
- It holds session keys after a step.

## Type `EventList`

A `ByteList` of events, one after another.

### Rules

- Each event starts with `size` (a multiple of 8, at least 16) and `kind`.
- The sizes sum to `count`.
- The step handles them in order.

## Type `ActionList`

A `ByteList` of actions, one after another.

### Rules

- Each action starts with `size` (a multiple of 8) and `kind`.
- The step writes `offset` 24 and `count`.
- WAKEUP comes last, once.
- The shell performs them only after the step returns 0.

## Type `DatagramEvent`

Event kind 1: a datagram received.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `from` | `Endpoint` | The sender |
| 48 | `len` | u64 | At most 1280 |
| 56 | `data` | len bytes | The datagram |

### Rules

- `size` is at least 56 + `len`.
- Family 4 or 6.
- Duplicates and stale packets fail the nonce, session or challenge checks and change nothing.

## Type `AddNodeEvent`

Event kind 2: a record to add, such as a bootnode.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `len` | u64 | Record bytes |
| 24 | `data` | len bytes | The record |

### Rules

- `size` is at least 24 + `len`.
- A record that does not check is ignored.

## Type `LookupEvent`

Event kind 3: start a lookup.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `target` | 32 bytes | The node ID to look up |

### Rules

- `size` is at least 48.
- Its result is the NODE_FOUND actions and one LOOKUP_DONE with the target.

## Type `SetEndpointEvent`

Event kind 4: the address and port for the local record.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `endpoint` | `Endpoint` | The local endpoint |

### Rules

- `size` is at least 48.
- Family 4 or 6; port below 65536.
- Its result is a RECORD action when the record changes.

## Type `SetEntryEvent`

Event kind 5: a key and byte string value for the local record.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `key_len` | u64 | 1 to 16 |
| 24 | `key` | 16 bytes | The key |
| 40 | `value_len` | u64 | 0 to 64 |
| 48 | `value` | value_len bytes | The value |

### Rules

- `size` is at least 48 + `value_len`.
- The keys "id", "secp256k1", "ip", "udp", "ip6" and "udp6" are refused.
- Its result is a RECORD action when the record changes.

## Type `OpenedEvent`

Event kind 6: the result of `discv5_shell_open`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `error` | u64 | 0, or the OS error |
| 24 | `endpoint` | `Endpoint` | The bound endpoint on success. Zero bytes on Windows setup failure. |

### Rules

- `size` is at least 56.
- A Windows error can accompany an unresolved ownership record in the context. The [Open requirements](shell.md#function-discv5_shell_open) describe lifecycle handling.
- The step accepts it and changes nothing.

## Type `SentEvent`

Event kind 7: the result of `discv5_shell_send`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `error` | u64 | 0, or the OS error |

### Rules

- `size` is at least 24.
- The step accepts it and changes nothing: a lost datagram ends as a request timeout.

## Type `IdleEvent`

Event kind 8: `discv5_shell_receive` got no datagram.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `error` | u64 | 0 after a confirmed deadline, an OS error, or Windows `ERROR_RETRY` (1237) when a finite poll expires before the deadline |

### Rules

- `size` is at least 24.
- The step accepts it and changes nothing.

## Type `SendAction`

Action kind 1: send a datagram.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `to` | `Endpoint` | The destination |
| 48 | `len` | u64 | At most 1280 |
| 56 | `data` | len bytes | The datagram |

### Rules

- Its result is a `SentEvent`.

## Type `NodeFoundAction`

Action kind 2: a checked record a lookup found.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `id` | 32 bytes | The node ID |
| 48 | `len` | u64 | Record bytes |
| 56 | `data` | len bytes | The record |

### Rules

- A lookup reports each record once while it is among its candidates.

## Type `LookupDoneAction`

Action kind 3: a lookup ended.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `target` | 32 bytes | The node ID to look up |
| 48 | `found` | u64 | NODE_FOUND actions of the lookup |

### Rules

- Size: 56 bytes.

## Type `EndpointAction`

Action kind 4: the endpoint a node saw the local node at.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `seen` | `Endpoint` | The endpoint the node saw |
| 48 | `from` | 32 bytes | The node ID that reported it |

### Rules

- Size: 80 bytes.
- The application may answer with SET_ENDPOINT.

## Type `RecordAction`

Action kind 5: the local record changed.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `len` | u64 | Record bytes |
| 24 | `data` | len bytes | The record |

## Type `WakeupAction`

Action kind 6: call `discv5_step` again by this time.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 16 | `at` | u64 | Milliseconds |

### Rules

- Size: 24 bytes.

## Test vectors

- devp2p discv5 wire test vectors
  - File: [discv5-wire-test-vectors.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/discv5/discv5-wire-test-vectors.md), SHA-256 dbcb81f70bc963cad2d5b28fd7ef99e0c4b4ce4d03497f7c75d63ef752115170
- devp2p node record examples
  - File: [enr.md](https://github.com/ethereum/devp2p/blob/88f1c80800d622cc3a542a2125bbe33cc18c9f9c/enr.md), SHA-256 29260bceb96e289140dc08c1336e1f26e070613664a7ec6db72fffbfb85cc58d
- go-ethereum v1.17.10 (commit 1df30b18): records, packets, handshakes and keys built with its `enr`, `enode` and `v5wire` packages
  - Files: written by [tests/generator/](../../tests/generator/) and run by [tests/runner/](../../tests/runner/)
- go-ethereum v1.17.10 conformance suite: `devp2p discv5 test`
  - Run by: [tests/conformance/](../../tests/conformance/)

## Results

<!-- CI generates the tick table for each function here. -->

### `discv5_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_random`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_reseed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_log_distance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_action`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_send_packet`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_enr_endpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_session_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_session_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_challenge_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_challenge_new`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_send_whoareyou`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_request_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_request_match`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_bucket`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_node_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_node_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_ip_lan`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_prefix_equal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_ip_fits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_node_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_node_remove`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_msg_finish`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_send_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_emit_record`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_emit_found`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_emit_done`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_request_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_request_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_request_end`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_requests_resend`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_candidate_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_closer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_candidate_insert`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_lookup_distances`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_lookup_advance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_lookup_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_msg_field`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_item_uint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_handle_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_reply`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_reqid_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_ping`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_pong`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_talkreq`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_result_record`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_nodes_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_nodes_pack`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_findnode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_nodes_record`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_nodes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_message_packet`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_whoareyou`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_handshake`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_datagram`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_on_add_node`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_record_change`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_timers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_wakeup`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
