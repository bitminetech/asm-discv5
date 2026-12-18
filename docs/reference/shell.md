# Shell

UDP socket, clock and random bytes.

## Contents

### Functions

- [`discv5_shell_open`](#function-discv5_shell_open): opens the UDP socket.
- [`discv5_shell_clock`](#function-discv5_shell_clock): reads the time and random bytes.
- [`discv5_shell_send`](#function-discv5_shell_send): performs a SEND action.
- [`discv5_shell_receive`](#function-discv5_shell_receive): waits for a datagram.
- [`discv5_shell_close`](#function-discv5_shell_close): closes the socket.
- [`discv5_shell_sockaddr`](#function-discv5_shell_sockaddr): builds a native socket address.
- [`discv5_shell_endpoint`](#function-discv5_shell_endpoint): reads a native socket address.
- [`discv5_shell_now`](#function-discv5_shell_now): reads the clock.

### Types

- [`ShellContext`](#type-shellcontext): the socket of the shell.

### Constants

- `DISCV5_OS_ERROR`: status 8.
- `DISCV5_EVENT_MAX`: the largest event, 1336 bytes.

## Spec

- Document: ARCHITECTURE.md section 2 (core and shell) and section 6 (actions and events).
- Section: the shell of this library: one UDP socket, the clock and random bytes.

## OS calls

| OS | Calls | Requirements |
|---|---|---|
| Linux | System calls `socket`, `setsockopt`, `bind`, `getsockname`, `sendto`, `recvfrom`, `ppoll`, `clock_gettime`, `getrandom`, `close` | Linux 3.17 or later, for `getrandom`. Numbers and layouts from the kernel uapi headers of each ISA, as in Debian trixie |
| macOS | libSystem functions of the `# uses` lines in [platform/deps.sh](../../platform/deps.sh) | macOS 11.0 or later |
| Windows | Winsock 2.2, `QueryInterruptTimePrecise`, `BCryptGenRandom` | Windows 10 or later, or Windows Server 2016 or later |

- The OS calls use their own native stack, beyond the stack limit of the library's functions.

## Function `discv5_shell_open`

Opens a UDP socket bound to an endpoint.

### Signature

```
discv5_shell_open(endpoint, context, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `endpoint` | input | [`Endpoint`](node.md#type-endpoint) |
| `context` | resource context | `ShellContext` |
| `event` | output | [`OpenedEvent`](node.md#type-openedevent) |

### Returns

- `DISCV5_OK`: `event` holds 0 and the bound endpoint, or the OS error.
- On Windows a successful open publishes a bound nonblocking socket in `context`.

### Caller must

- Pass family 4 or 6. Port 0 binds any free port.
- Supply a readable 32-byte endpoint, a readable and writable 64-byte context and a writable 56-byte event, all aligned to eight bytes. Give this call exclusive use of the context, socket, event and private stack. Keep the argument buffers, code, loader slots and stack disjoint and the endpoint stable.
- Use a fresh or fully released context. Keep the stack ABI-aligned and readable and writable through the bounds below. On x86-64 enter with the direction flag clear and the eight-byte return word readable.
- Call `discv5_shell_close` before reusing an opened context.
- On macOS, keep the calling thread’s errno slot live and private and exclude thread cancellation throughout open, including rollback through libSystem `close`.
- On Windows, call outside `DllMain`. Check both lifecycle and socket fields for confirmed release before reuse.
- Keep a successful Windows socket in nonblocking mode. Preserve the context-owned Winsock startup reference and socket ownership until teardown.
- On Windows, check `event.error` before using the socket. When setup fails, inspect the lifecycle field before reusing the context. Preserve an unresolved ownership record under the same rules as close. Close a successful socket before reusing its context.

### Function does

- Windows requests Winsock 2.2 first. It reports the startup error directly or `WSAVERNOTSUPPORTED` if Winsock negotiates a different version.
- Makes a datagram socket of the family. An IPv6 socket also takes IPv4.
- Windows reports `WSAEAFNOSUPPORT` for family values other than 4 or 6.
- Windows configures IPv6 sockets with `IPV6_V6ONLY=0` and enables nonblocking mode with `ioctlsocket(FIONBIO)` and a 32-bit value of 1 before binding. [Microsoft ioctlsocket](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-ioctlsocket)
- Binds the socket, then reads the bound address.
- On Linux and macOS, if setup fails after acquisition, closes the socket and preserves the setup error even if close reports a late error.
- On macOS, obtains the calling thread’s errno address from `__error` before issuing `socket`. On failure it reads that slot directly before cleanup.
- On Windows setup failure, leaves the event endpoint zero and reports the original error. It attempts to close any acquired socket and releases an acquired Winsock reference after confirmed socket release or when socket acquisition failed.

### Function never

- Writes to caller memory outside the context fields, event and private stack. On macOS the declared system footprint also covers the thread’s errno slot and lazy binding slots.
- Retains pointers to the caller's buffers after it returns.

### Effects

- The context owns the socket until `discv5_shell_close`.
- A Windows cleanup failure publishes lifecycle 2 with the acquired handle when release of the socket is unresolved, or lifecycle 3 with the closed sentinel when release of the Winsock reference is unresolved. An unresolved socket still has its retained Winsock reference. A later close preserves unresolved ownership records.
- The address, port, event and native status values are public. Open does not read protocol secrets.

### Limits

- Stack of its own: 208 bytes on Linux x86-64, 208 bytes on Linux ARM64, 208 bytes on Linux RISC-V, 208 bytes on macOS x86-64, 208 bytes on macOS ARM64, 656 bytes below entry SP on Windows x86-64, and 624 bytes on Windows ARM64. The Windows x86-64 bound includes the nested call’s eight-byte return slot. The entry return word and native OS stack usage are additional.
- On macOS reserve another 16 bytes below the 208-byte frame for lazy binding, giving 224 bytes in total before the system library and resolver stack requirements.
- Windows performs at most nine Winsock calls, with at most one socket close and one Winsock cleanup attempt.

### Verification

The [open reference](../../lean/Reference/Discv5ShellOpen.lean) specifies the order and arguments of native operations, the original error on failure and the [ownership transfer](../../lean/Requirements/Discv5ShellOpenOwnership.lean). The OS must complete each call synchronously, assign a fresh descriptor on success and return a valid local address on successful `getsockname`. The POSIX model requires a dispatched rollback close to detach the owned descriptor, including on late error. The Windows model records unresolved release separately.

The caller keeps invocation, layout, resource allocation and use of the public results independent of secrets. The loader must establish the checked code and import bindings, preserve them during the call and keep any lazy slot updates isolated. The bounds below count modeled observations including the two address helpers and native boundaries. They exclude time inside the OS and dynamic linker.

| Target | Expected statement | Observation bound | Native receipt bound |
|---|---|---:|---:|
| Linux x86-64 | [`equal`](../../lean/Requirements/Discv5ShellOpenX86_64Linux.lean) | 175 | 5 |
| Linux ARM64 | [`equal`](../../lean/Requirements/Discv5ShellOpenARM64Linux.lean) | 160 | 5 |
| Linux RISC-V | [`equal`](../../lean/Requirements/Discv5ShellOpenRISCV64Linux.lean) | 180 | 5 |
| Windows ARM64 | [`equal`](../../lean/Requirements/Discv5ShellOpenARM64Windows.lean) | 220 | 9 |
| Windows x86-64 | [`equal`](../../lean/Requirements/Discv5ShellOpenX86_64Windows.lean) | 219 | 9 |
| macOS ARM64 | [`equal`](../../lean/Requirements/Discv5ShellOpenARM64MacOS.lean) | 256 | 6 |
| macOS x86-64 | [`equal`](../../lean/Requirements/Discv5ShellOpenX86_64MacOS.lean) | 243 | 6 |

### ABI

- Role: L2.
- Symbol: `discv5_shell_open` (`_discv5_shell_open` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `endpoint`, `context`, `event`.

## Function `discv5_shell_clock`

Reads the time and 32 random bytes.

### Signature

```
discv5_shell_clock(tick) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tick` | output | [`Tick`](node.md#type-tick) |

### Returns

- `DISCV5_OK`: `tick` holds the time and the bytes.
- `DISCV5_OS_ERROR`: The clock or the random source failed, or the Linux or macOS clock adapter returned zero milliseconds.

### Caller must

- On Linux RISC-V and ARM64, give the function exclusive use of the 40-byte `tick` output and the 80-byte stack region covering its own frame and the nested clock frame. Align `tick` to 8 bytes. Discard `tick` after failure, which can leave part of the output written.
- On Linux x86-64, give the function exclusive use of the 40-byte `tick` output and the 88 bytes below the entry stack pointer, with a readable eight-byte return slot. Discard `tick` after failure, which can leave part of the output written.
- On Linux, provide synchronous `clock_gettime` and `getrandom` with the target's Linux syscall ABI. Each operation releases its buffer lease on return.
- On macOS, provide exclusive access to the 40-byte `tick`. On ARM64, align `tick` to 8 bytes and provide 128 bytes of stack for the caller and nested frames. On x86-64, provide 80 bytes below the entry stack pointer and a readable eight-byte return slot. Keep the code and loader-owned clock and entropy GOT slots stable and distinct from the writable regions. Resolve both imports directly to their named `libSystem` implementations before the first call. Both calls complete synchronously, and `getentropy` releases its 32-byte buffer lease on return. Discard `tick` after failure.

- On Windows, provide exclusive access to the 40-byte `tick` and separate readable and writable private stack regions covering 144 bytes below entry SP on both ISAs. On ARM64, align `tick` to eight bytes. On x86-64, provide a readable eight-byte return slot. Keep the code and named imports stable. The precise clock's eight-byte stack loan and the RNG's 32-byte output loan terminate on synchronous return. Discard `tick` after failure.

### Function does

- Linux: `clock_gettime(CLOCK_MONOTONIC)` and `getrandom`.
- On Linux RISC-V, a zero millisecond result skips `getrandom`, even when the clock read succeeded. For a nonzero result it requests 32 bytes with flags zero and requires a return count of exactly 32.
- macOS: `clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)` and `getentropy`.
- Windows: `QueryInterruptTimePrecise` and `BCryptGenRandom` with the system RNG.

### Function never

- Writes more than `tick` and its own stack.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 64 bytes on Linux x86-64, 64 bytes on Linux ARM64, 64 bytes on Linux RISC-V, 64 bytes on macOS x86-64, 64 bytes on macOS ARM64, 96 bytes on Windows x86-64, 64 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `discv5_shell_clock` (`_discv5_shell_clock` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `tick`.

### Proofs

- `equal` covers Linux RISC-V with the checked local `discv5_shell_now` call and the declared `getrandom` boundary, including errors and short replies. It bounds modeled observations by 49 and accounts for multiplication and division costs using public operands. Time spent inside Linux is outside this timing model. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockRISCV64Linux.lean) · [Linux v6.12 syscall assignment](https://github.com/torvalds/linux/blob/v6.12/include/uapi/asm-generic/unistd.h) · [Linux v6.12 getrandom implementation](https://github.com/torvalds/linux/blob/v6.12/drivers/char/random.c)
- `equal` covers Linux ARM64 with the checked local `discv5_shell_now` call and synchronous `getrandom`, including errors and short copies. It bounds native execution prefixes by 41 instructions and excludes syscall latency from the public timing model. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockARM64Linux.lean)
- `equal` covers Linux x86-64 with the checked local `discv5_shell_now` call and synchronous `getrandom`, including errors and short copies. It bounds native observations by 47 and excludes syscall latency from the public timing model. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockX86_64Linux.lean)
- `equal` covers macOS ARM64 with the checked local `discv5_shell_now` call and the eagerly bound `getentropy` import from `libSystem`. A zero millisecond clock result skips entropy and returns `DISCV5_OS_ERROR`. For other clock results, the proof checks status, bounded writes and the successful 32-byte output. It bounds native observations by 64. Its timing model includes unsigned division cost for equal public clock samples and excludes time inside system calls. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockARM64Macos.lean)
- `equal` covers macOS x86-64 with the checked local `discv5_shell_now` call and the eagerly bound `getentropy` import from `libSystem`. It checks the zero-clock bypass, the status and output frame on both entropy outcomes, and the exact 32-byte entropy result on success. It bounds native observations by 45. Its timing model includes unsigned division cost for equal public clock samples and excludes time inside system calls. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockX86_64Macos.lean)
- `equal` covers Windows ARM64 with the checked local `discv5_shell_now` call and the named `BCryptGenRandom` import. It preserves a valid zero clock value, verifies the status and entropy on success, and bounds all writes from `BCryptGenRandom` to its 32-byte output buffer. It bounds native observations by 48. Its timing model includes unsigned division cost for equal public clock samples and excludes time inside the OS calls. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockARM64Windows.lean)
- `equal` covers Windows x86-64 with the checked local `discv5_shell_now` call and the named `BCryptGenRandom` import. It preserves a valid zero clock value, verifies status and entropy, and bounds native observations by 46. Its timing model includes unsigned division cost for equal public clock samples and excludes time inside the OS calls. [Expected Lean statement](../../lean/Requirements/Discv5ShellClockX86_64Windows.lean)

## Function `discv5_shell_send`

Sends the datagram of a SEND action.

### Signature

```
discv5_shell_send(context, action, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | `ShellContext` |
| `action` | input | [`SendAction`](node.md#type-sendaction) |
| `event` | output | [`SentEvent`](node.md#type-sentevent) |

### Returns

- `DISCV5_OK`: `event` holds 0, or the OS error.

### Caller must

- Pass the context of an open socket and keep its descriptor live throughout the call.
- For the checked Linux builds and the macOS and Windows ARM64 builds, supply 8-byte-aligned context, action and event addresses. For a SEND action, provide the complete action, a well-formed endpoint, and a readable payload of at most 1280 bytes. For another kind, provide the readable action header. Provide a writable 24-byte event, 192 readable and writable bytes below the ABI-aligned stack pointer. On x86-64, also provide a readable 8-byte return slot. Keep the event and private stack separate from the input regions and checked code.
- Keep the Linux wrapper and its linked `discv5_shell_sockaddr` code stable, with an executable return address outside both. Allow the synchronous Linux `sendto` to read the declared payload and destination while the call is outstanding.
- On Linux RISC-V, keep ordinary RAM backing and address translations stable. Separate the physical backing of the private stack and event from other inputs and code, and provide contiguous backing for the checked fetch and aligned data access granules.
- On Windows ARM64, provide a 16-byte-aligned stack pointer. Keep the checked wrapper, linked `discv5_shell_sockaddr`, import thunks, and read-only IAT slots stable. Bind `sendto` and `WSAGetLastError` to their linked Winsock entries, complete them synchronously, and preserve the invoking thread’s Winsock error until it is queried.
- On Windows x86-64, provide 8-byte-aligned context, action and event storage, a readable context and action header, and a writable 24-byte event. For SEND, supply a well-formed endpoint and the complete readable payload of at most 1280 bytes. At entry, RSP is 8 modulo 16 with a readable 8-byte return word and 240 private readable and writable bytes below RSP. Allow additional native stack headroom. Keep the event and private stack separate from each other, the inputs, return word, import slots and executable code. Keep the linked code and both read-only Winsock bindings stable. Use the synchronous [Windows send boundary](../models/windows-shell-send.md), including its socket ownership and thread-error rules.

- On macOS, keep the wrapper, linked `discv5_shell_sockaddr`, and the read-only import slots stable. A synchronous `sendto` borrows the declared payload and destination. Reserve native stack headroom for libSystem and pthread cleanup. Dyld resolves both imports at launch.

### Function does

- Sends with `sendto`; an IPv4 endpoint on an IPv6 socket goes as an IPv4-mapped address.
- On Windows ARM64 and x86-64, attempts the nonblocking send once. If `sendto` returns `SOCKET_ERROR`, it queries `WSAGetLastError` once and publishes that error in the SENT event. This includes `WSAEWOULDBLOCK` (10035) when the send would block. [Winsock sendto](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-sendto)
- Gives EINVAL for another action kind and EAFNOSUPPORT for an endpoint the socket cannot reach.

- On macOS with pthread cancellation enabled, the native call may terminate the invoking thread before entering the socket operation or after that operation is interrupted. At cancellation handoff the socket and input loans are released, no native send remains pending, the event has no published result, and the shell does not resume. The thread runtime may execute caller cleanup after handoff.

### Function never

- Writes outside `event` and its own stack in wrapper code. The macOS imports may update the invoking thread’s errno and libSystem’s legacy global errno on a returning failure. Libpthread owns its cancellation state.
- Keeps an input pointer after it returns or hands off cancellation.

### Limits

- Stack of its own: 192 bytes on Linux x86-64, 192 bytes on Linux ARM64, 192 bytes on Linux RISC-V, 192 bytes on macOS x86-64, 192 bytes on macOS ARM64, 240 bytes on Windows x86-64, 192 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own. On x86-64, the local `discv5_shell_sockaddr` call raises the bound to 200 bytes on Linux and macOS and 248 bytes on Windows.

### ABI

- Role: L2.
- Symbol: `discv5_shell_send` (`_discv5_shell_send` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `action`, `event`.

### Proofs

- On Linux ARM64, x86-64 and RISC-V, `equal` covers the actual `discv5_shell_sockaddr` call and the `sendto` syscall with flags zero. It checks the sent request, exact event, ABI, memory grants, and peer activity at instruction prefixes, including inside the child. It accounts for Linux acceptance, including short acceptance, and errors in at most 65 modeled observations on ARM64, 72 on x86-64 and 82 on RISC-V. The timing model uses public addresses, action and socket families, payload length, and the error outcome. Syscall latency and datagram delivery are outside the model. [ARM64 requirements](../../lean/Requirements/Discv5ShellSendARM64Linux.lean) [x86-64 requirements](../../lean/Requirements/Discv5ShellSendX86_64Linux.lean) [RISC-V requirements](../../lean/Requirements/Discv5ShellSendRISCV64Linux.lean) [Send reference](../../lean/Reference/Discv5ShellSend.lean)
- On Windows ARM64, `equal` checks the linked child and both Winsock imports. `WSAGetLastError` is called only after `SOCKET_ERROR` and reads the invoking thread’s error for that send. This covers a nonblocking failure with `WSAEWOULDBLOCK` and a single send attempt. Winsock releases its payload and destination loans on completion. The proof bounds native observations by 75, including the checked import thunks. It excludes time inside Winsock. [Expected Lean statement](../../lean/Requirements/Discv5ShellSendARM64Windows.lean)
- On macOS ARM64, `equal` checks the shipped image’s `discv5_shell_sockaddr` call and two exact tail-call thunks to the non-lazy libSystem slots for `_sendto` and `___error`. The deployment target is macOS 11.0. The proof covers synchronous results, terminal cancellation, stack and memory grants, ABI on first return, and corresponding peer prefixes. Both pthread cancellation type settings deliver cancellation at the native send boundary. Cancellation requested outside a cancellation point remains pending. The bounds are 91 observations for returns and 67 to cancellation handoff. OS internals and cleanup after handoff are outside these bounds. [Expected Lean statement](../../lean/Requirements/Discv5ShellSendARM64MacOS.lean)

- On macOS x86-64, `equal` checks the linked `discv5_shell_sockaddr` call and both inline calls through the non-lazy libSystem slots. It uses the macOS 11.0 deployment floor and covers synchronous acceptance and failure, pthread cancellation at the send boundary, first-return ABI, scoped memory and peer activity, and public observations. The bounds are 73 observations for returns and 58 to cancellation handoff. OS internals and cleanup after handoff are outside these bounds. [Expected Lean statement](../../lean/Requirements/Discv5ShellSendX86_64MacOS.lean)

- On Windows x86-64, `equal` covers the linked socket-address conversion, both PE import thunks, and the Win64 register and stack arguments. It checks one send attempt for a valid destination, short acceptance, and exactly one error query after `SOCKET_ERROR`, including `WSAEWOULDBLOCK`. It proves the returned event, ABI, memory permissions, independent writes, and public trace through at most 75 observations. Native call duration and datagram delivery are outside the bound. [Expected Lean statement](../../lean/Requirements/Discv5ShellSendX86_64Windows.lean)

## Function `discv5_shell_receive`

Waits for a datagram until a time.

### Signature

```
discv5_shell_receive(context, until, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | `ShellContext` |
| `until` | input address | Readable `u64` containing an absolute deadline in milliseconds on the `discv5_shell_now` clock |
| `event` | output | `DISCV5_EVENT_MAX` bytes: a [`DatagramEvent`](node.md#type-datagramevent) or an [`IdleEvent`](node.md#type-idleevent) |

### Returns

- `DISCV5_OK`: `event` holds a datagram or an IDLE event. IDLE holds 0 after a confirmed deadline, the Windows continuation code described below, or an OS error.

### Caller must

- Pass the context of an open socket. Keep the eight bytes at `until` readable and stable through return.
- On Linux x86-64, keep the UDP descriptor live and exclusively owned, and provide a stable readable 64-byte context and an 8-byte-aligned, writable 1336-byte event. Provide 248 readable and writable bytes below the System V entry stack pointer and a readable eight-byte return word. Keep the event and private stack separate from one another and from input and code regions.
- On Linux ARM64, keep the UDP descriptor live and exclusively owned, and provide a stable readable 64-byte context and an 8-byte-aligned, writable 1336-byte event. Provide 240 readable and writable bytes below the 16-byte-aligned entry stack pointer, including the clock helper's 16-byte frame. Keep the event and private stack separate from one another and from input and code regions.
- On Linux RISC-V, keep the UDP descriptor live and exclusively owned. Provide 8-byte-aligned context, deadline and event addresses, a readable 64-byte context, a writable 1336-byte event, and 240 readable and writable bytes below the 16-byte-aligned entry stack pointer. The stack allowance includes the clock helper’s 16-byte frame. Keep stack and event storage separate in both virtual addresses and backing RAM, with code and stable inputs outside their writable backing.
- For the checked Linux x86-64, ARM64 and RISC-V environments, keep the wrapper and both linked helpers stable, with an executable return address outside their code. Use native Linux syscalls with a working `CLOCK_MONOTONIC`, a stable time namespace, and synchronous Linux `ppoll` and nonblocking `recvfrom` ownership and memory behavior.
- On macOS, keep the socket descriptor live and exclusively owned through return or cancellation. Supply a readable, stable context and an exclusive writable 1336-byte event. On ARM64, align the context, deadline, and event to 8 bytes and the entry stack to 16 bytes. On x86-64, supply a readable return word at the ABI-aligned entry stack pointer. Keep the event and private stack disjoint from each other, the inputs, and code. Reserve native stack headroom for libSystem and pthread cleanup.
- On Windows, serialize access to the live socket opened by `discv5_shell_open` and its context. Keep the context stable and provide exclusive writable storage for the event. Reserve 304 readable and writable bytes below entry SP on both Windows targets, plus headroom for the external Windows API calls. On x86-64, the entry return word must also be readable. Keep the stack and event disjoint from each other, inputs and code.
- On Windows, use the genuine Winsock and clock imports with their synchronous buffer lifetimes. Follow Winsock’s restriction on re-entering a blocking operation from a same-thread asynchronous procedure call. [Winsock wait behavior](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsapoll)
- Pass an `event` of `DISCV5_EVENT_MAX` bytes.

### Function does

- Linux waits with `ppoll`. Windows waits with `WSAPoll`. macOS waits with `poll` and may use `select` in the case described below. Each target reads at most one datagram without blocking.
- On Windows, issues one `WSAPoll` with the remaining milliseconds capped at `INT_MAX`. An initial clock sample at or beyond the deadline selects a zero-timeout poll.
- On Windows, if a positive finite poll expires, samples `discv5_shell_now` again. IDLE holds 0 if the second sample reaches the deadline and `ERROR_RETRY` (1237) otherwise. The application can continue the wait by calling receive again with the same deadline. [WSAPoll](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsapoll) · [ERROR_RETRY](https://learn.microsoft.com/en-us/windows/win32/debug/system-error-codes--1000-1299-)
- A positive Windows poll result attempts one nonblocking `recvfrom`. Failed poll and receive calls report their Winsock error in IDLE, including `WSAEWOULDBLOCK` if no datagram can be read when receive is attempted. Windows can write a truncated packet prefix into the event buffer before reporting `WSAEMSGSIZE`. [recvfrom](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-recvfrom)
- Gives an IPv4-mapped sender as IPv4.
- On Linux x86-64, ARM64 and RISC-V, if a positive finite `ppoll` expires, samples the same clock again. If the original deadline is still ahead after native timer saturation, waits for readiness or a native error without arming a second timer.
- On macOS, compares the deadline with sleep-inclusive `CLOCK_MONOTONIC_RAW` milliseconds. An already elapsed deadline performs a zero-timeout socket poll. A future deadline that can be represented in the originating clock epoch uses a one-shot absolute Mach continuous timer on a private kqueue. ARM64 converts the deadline with the Mach timebase and rounds up to a tick. An unrepresentable deadline waits for socket readiness or a native error with no timer armed.
- The macOS timed path polls the socket and private queue together and gives the socket priority when both signal. If the socket reports no event and the queue reports a result other than timer readiness, one cancellable `select` waits on the same two descriptors using a temporary zero-initialized read bitmap. Native allocation, timer-registration and wait errors produce an IDLE event carrying the OS error.
- Linux and macOS keep the first 1280 bytes of a longer datagram. Windows returns IDLE with the OS error.

### Function never

- On Linux and Windows, writes outside the event and its own stack.
- Retains caller pointers after return or cancellation handoff.

### Effects

- Windows waits for the native poll to complete with an empty result, a socket notification, or a native failure. A failed Winsock call is followed immediately by a read of the calling thread’s Winsock error. No operation retains the event or stack buffers after returning. [WSAGetLastError](https://learn.microsoft.com/en-us/windows/win32/api/winsock/nf-winsock-wsagetlasterror)
- On both macOS architectures, Receive reads the calling thread’s error through the `___error` import bound at launch. The four error paths use that slot directly through a local thunk, so first-use resolution cannot change the error between the failed call and the load.
- The macOS wrapper writes the event, its private stack, the invoking thread’s cleanup chain, and the temporary read bitmap when allocated. Native calls also use runtime-owned state, including the invoking thread’s errno.
- The macOS timed path installs a pthread cleanup record while cancellation is disabled. With the caller’s cancellation state restored, a wait can hand off cancellation without publishing an event. The cleanup callback frees any allocated bitmap and invokes noncancellable close on the private queue. Normal completion unlinks the record, runs the same resource cleanup, and restores the caller’s cancellation state.

### Limits

- Own stack on Linux: 224 bytes on x86-64, ARM64 and RISC-V. The Windows wrapper reserves 248 bytes below entry SP on x86-64 and 224 bytes on ARM64. The wrapper and linked helpers together use at most 304 bytes below entry SP on either target. The x86-64 caller return word and OS call headroom are separate.
- On macOS, the wrapper frame uses 272 bytes below entry SP on ARM64 and 264 bytes on x86-64. With resolved imports the nested library code and a normal cleanup call use up to 336 bytes below entry SP on ARM64 and 288 bytes on x86-64. The x86-64 caller return word, libSystem, dyld and pthread cancellation stack requirements are separate.
- The macOS timed path owns at most one private timer queue. The fallback allocates one read bitmap with four bytes per group of 32 descriptor numbers through the larger of the two descriptors.

### ABI

- Role: L2.
- Symbol: `discv5_shell_receive` (`_discv5_shell_receive` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `until`, `event`.

### Reference

- [macOS wait and receive reference](../../lean/Proofs/Discv5ShellReceiveMacOSReference.lean) and [native boundary assumptions](../models/macos-shell-receive.md).
- Windows: [Causal wait and receive reference](../../lean/Reference/Discv5ShellReceiveWindowsWait.lean).

### Proofs

- The macOS `equal` claims cover all 928 ARM64 bytes and 942 x86-64 bytes of Receive, the linked clock and endpoint calls, the pthread cleanup handler, and eager and lazy import paths. The bounds are 744 modeled observations on ARM64 and 511 on x86-64, with a separate allowance of 31 and 21 respectively for a cancellation callback. They exclude waiting and execution inside the native providers. The statements cover the returned event, deadline evidence, memory frame, private datagram bytes, and ownership at native waits and cancellation. See the [ARM64 requirements](../../lean/Requirements/Discv5ShellReceiveARM64MacOS.lean) and [x86-64 requirements](../../lean/Requirements/Discv5ShellReceiveX86_64MacOS.lean).

- Linux x86-64 `equal` checks the emitted instructions, the registered `discv5_shell_now` and `discv5_shell_endpoint` calls, and the native `ppoll` and `recvfrom(MSG_DONTWAIT)` boundaries. It checks the exact event and padding, stack and output permissions, and compatible peer writes at caller and callee prefixes. It bounds a completing call by 171 modeled observations and five native receipts, with pending native wait boundaries reached within 49 or 88 observations. A zero-error IDLE requires a genuine clock sample at or beyond the original deadline. The public trace uses native status and sender metadata, lengths, addresses and clock inputs. Datagram bytes are confined to the event loan. Bounds exclude time inside the kernel. [Linux x86-64 requirements](../../lean/Requirements/Discv5ShellReceiveX86_64Linux.lean) [Receive reference](../../lean/Reference/Discv5ShellReceive.lean)

- Linux ARM64 `equal` checks the 352 emitted instruction bytes, the registered clock and endpoint calls, and the native `ppoll` and `recvfrom(MSG_DONTWAIT)` boundaries. It checks the event and padding, the ABI and private stack, and compatible peer writes at caller and callee prefixes. A completing call takes at most 183 modeled observations and five native receipts. It reaches the first and fallback native wait boundaries within 47 and 87 observations, respectively. A zero-error IDLE requires a genuine clock sample at or beyond the original deadline. The public trace and timing are independent of private datagram payload bytes. Bounds exclude time inside the kernel. [Linux ARM64 requirements](../../lean/Requirements/Discv5ShellReceiveARM64Linux.lean)

- Linux RISC-V `equal` checks the 274-byte receive symbol and the final instruction fetch within its 276-byte executable extent. It checks both registered clock calls, the registered endpoint call, and the Linux `ppoll` and `recvfrom(MSG_DONTWAIT)` boundaries. The proof covers the event and padding, ABI restoration, physical memory grants, and peer writes at caller and callee instruction boundaries. It bounds a completing call by 206 modeled observations and five native receipts. The first and unarmed wait boundaries are reached within 53 and 93 observations, respectively. A zero-error IDLE requires a genuine clock sample at or beyond the original deadline. Private datagram payload bytes are confined to the event loan and do not affect the public trace or modeled timing. Bounds apply to modeled execution outside the kernel. [Linux RISC-V requirements](../../lean/Requirements/Discv5ShellReceiveRISCV64Linux.lean)

- Windows ARM64 and x86-64 `equal` check the exact linked receiver, both clock call sites, the endpoint call and the three Winsock imports. Any completed native execution produces one causal reference execution and its event. The proofs check the ABI, event padding, socket ownership, access grants and public traces for payload-independent scheduling. They bound each completing call by four native receipts and 146 modeled observations on ARM64 or 120 on x86-64. Both proofs account for instruction prefixes inside the checked clock and endpoint routines. [Windows ARM64 requirements](../../lean/Requirements/Discv5ShellReceiveARM64Windows.lean) · [Windows x86-64 requirements](../../lean/Requirements/Discv5ShellReceiveX86_64Windows.lean) · [Windows boundary model](../models/windows-shell-receive.md)

- macOS Receive does not yet have an `equal` proof. Native regression tests on macOS 15.6 ARM64 and x86-64 covered the high-descriptor poll fallback, deadline expiry, and cleanup with both pthread cancellation type settings. These tests cover the hosted runtime and leave macOS 11 legacy binding and cancellation behavior unverified.

## Function `discv5_shell_close`

Closes the socket.

### Signature

```
discv5_shell_close(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | `ShellContext` |

### Caller must

- Serialize access to a valid `ShellContext` and retain ownership of any live socket until close is dispatched.
- On Linux ARM64, provide an 8-byte-aligned, readable and writable 64-byte context, a 16-byte-aligned stack pointer, and an aligned executable return address. Keep the checked instructions stable throughout the call.
- On Linux x86-64, supply a valid, 8-byte-aligned 64-byte context and an ABI-aligned stack with a readable return slot outside the context. Supply a canonical return address and stack pointer after return. Keep the checked code, mappings, and return slot stable.
- On Linux RISC-V, supply a valid context in ordinary RAM and an executable return address. Keep the address translations, checked code, and return address stable. Keep the context's physical backing separate from unrelated writes.
- On macOS, provide a valid, 8-byte-aligned, readable and writable 64-byte context containing a live owned unguarded blocking UDP descriptor or the closed sentinel. Supply an ABI-aligned stack with 80 readable and writable bytes below the entry stack pointer. On x86-64, also provide a readable 8-byte return slot and clear the direction flag.
- For the checked macOS builds, use the linked dyld stub and `libSystem` binding for `close$NOCANCEL`. Keep the wrapper and loader code, loader data, context, and stack in disjoint regions. Keep the checked instructions, address mappings, return address, and loader data stable except for authorized dyld binding of the import slot. Serialize access to the same context and keep peer operations outside the caller’s context, stack, and live descriptor authority.

- On Windows, use a context initialized by open or previous close with an aligned, readable and writable 64-byte context. Provide a private readable and writable stack region below the ABI-aligned entry stack pointer. Use 64 bytes on ARM64 or 96 bytes on x86-64, with a separate readable eight-byte caller return slot and the direction flag clear on x86-64. Keep the code, named Winsock import slots, return address, stack, and context separate as required by the ABI. Use synchronous `closesocket` and `WSACleanup` imports and call outside `DllMain`.
- On Windows, keep independent Winsock users from consuming the context’s startup reference or closing or operating on its socket during teardown. Each live peer must hold its own reference.
- After Windows close, inspect the lifecycle field at offset 16. An unresolved outcome makes the context unavailable for open, send, receive, disposal or reinitialization until external reconciliation establishes both releases. Retain its ownership record while unresolved.

### Returns

- `DISCV5_OK` on Linux and macOS: The socket is closed.
- `DISCV5_OK` on Windows: The teardown outcome is available in `ShellContext.started`. Only lifecycle value 0 confirms both releases.

### Function does

- On Linux and macOS, closes an open socket and marks the context closed.
- macOS uses `close$NOCANCEL` so a pending deferred pthread cancellation cannot interrupt descriptor release at the close call.
- On Windows, calls `closesocket` for a live socket. After socket release succeeds, or if the socket was already closed, calls `WSACleanup` for the context’s retained startup reference. Records either uncertain teardown outcome without discarding the corresponding ownership record. A later close of an unresolved context republishes that state without invoking either import.
- On Windows, the wrapper address, import target addresses, context and stack addresses, continuation, socket field, lifecycle field, and native success tests are public. The x86-64 observation also includes the addresses written in the native home area. Native calls can set the thread’s Winsock last error. Timing inside Winsock is outside the wrapper’s timing model.

### Function never

- Writes outside `context` and its own stack directly. The macOS dynamic loader can update its own import slot.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 0 bytes on Linux ARM64, 0 bytes on Linux RISC-V, 64 bytes on macOS x86-64, 64 bytes on macOS ARM64, 96 bytes on Windows x86-64, 64 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `discv5_shell_close` (`_discv5_shell_close` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`.

### Proofs

- Linux ARM64. The `equal` proof checks the exact 8-byte socket field, required machine state, and at most 10 modeled steps with no private stack use. It checks that the `close` syscall detaches the owned descriptor, preserves a later reuse of its number by another owner, and retains no accesses to the caller's buffer. The entry address, context address, return address, and raw descriptor or sentinel are public. [Expected Lean statement](../../lean/Requirements/Discv5ShellCloseARM64Linux.lean)
- Linux x86-64 and RISC-V. Each `equal` proof bounds execution by nine modeled steps with no private stack use. It checks the 8-byte socket field, machine state, descriptor and completion effects, and permitted peer writes at any instruction prefix. The x86-64 caller return slot and its address are public. [x86-64 requirements](../../lean/Requirements/Discv5ShellCloseX86_64Linux.lean) [RISC-V requirements](../../lean/Requirements/Discv5ShellCloseLinuxRISCV64.lean)
- The trusted Linux environment dispatches `close` using syscall 3 on x86-64 and 57 on ARM64 and RISC-V. It eventually completes the operation and preserves the declared userspace state with the result in the ABI result register. A late error can follow descriptor detachment. [Linux close reference](../../lean/Reference/Discv5ShellCloseLinux.lean)
- macOS ARM64 and x86-64. Each `equal` proof checks the linked wrapper, dyld stub and lazy binding helper, the 8-byte socket field, native ABI preservation, and permitted peer activity. It covers closed, already-bound, and lazy binding paths in at most 31 modeled steps. The wrapper and loader addresses, binding state, context address, stack pointer, continuation, and descriptor are public. [ARM64 requirements](../../lean/Requirements/Discv5ShellCloseARM64MacOS.lean) [x86-64 requirements](../../lean/Requirements/Discv5ShellCloseX86_64MacOS.lean)
- The trusted macOS environment resolves the `libSystem` import with dyld, detaches the owned descriptor, and completes the call without retaining caller memory. A late `errno` can follow detachment. The descriptor number can be reused by another owner after detachment. [macOS close reference](../../lean/Reference/Discv5ShellCloseMacOS.lean)
- Windows ARM64 and x86-64. Each `equal` proof checks the linked wrapper and both Winsock import thunks, native ABI preservation, frame and context grants, and permitted peer writes at any instruction prefix. Each wrapper returns within 37 modeled observations and issues at most two Winsock calls. The public trace depends on the entry and import addresses, stack and continuation, context address and teardown state, and the low 32-bit Winsock results. On x86-64 the offsets of permitted import home-area writes are also public. [ARM64 requirements](../../lean/Requirements/Discv5ShellCloseARM64Windows.lean) [x86-64 requirements](../../lean/Requirements/Discv5ShellCloseX86_64Windows.lean)
- The trusted Winsock environment reports socket and startup-reference effects independently. An error can leave the corresponding release unresolved. The wrapper publishes the lifecycle outcome in the context and avoids further teardown calls on unresolved contexts. The resource model preserves other owners' references and unrelated descriptors. [Windows close reference](../../lean/Reference/Discv5ShellCloseWindows.lean)

## Function `discv5_shell_sockaddr`

Builds the native socket address of an endpoint.

### Signature

```
discv5_shell_sockaddr(endpoint, family, sockaddr) -> length or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `endpoint` | input | [`Endpoint`](node.md#type-endpoint) |
| `family` | input | u64 in a register: 4 or 6 |
| `sockaddr` | output | 32 bytes |

### Caller must

- Supply a typed IPv4 or IPv6 endpoint with a UDP port in the unsigned 16-bit range.
- Keep the 32-byte endpoint and executable code stable, and lend a separate, writable 32-byte output for the duration of the call.

### Function does

- Returns the length of `sockaddr_in` or `sockaddr_in6`, or 0 when the endpoint does not fit the socket family.
- Maps IPv4 into IPv6 for a family 6 socket.

### Function never

- Writes more than `sockaddr`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 0 bytes on Linux ARM64, 0 bytes on Linux RISC-V, 8 bytes on macOS x86-64, 0 bytes on macOS ARM64, 8 bytes on Windows x86-64, 0 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `discv5_shell_sockaddr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns the length or 0, not a status.
- Argument order: `endpoint`, `family`, `sockaddr`.

### Proofs

- `equal` covers ARM64 on Linux, Windows, and macOS. Each proof uses the pinned EthLib endpoint and the platform's exact native ABI, including its address family codes and header layout. [Linux Lean statement](../../lean/Requirements/Discv5ShellSockaddrARM64Linux.lean) · [Windows Lean statement](../../lean/Requirements/Discv5ShellSockaddrARM64Windows.lean) · [macOS Lean statement](../../lean/Requirements/Discv5ShellSockaddrARM64MacOS.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS, including IPv4-mapped IPv6 addresses and the zeroed result for rejected address families. [Linux Lean statement](../../lean/Requirements/Discv5ShellSockaddrX86_64Linux.lean) · [Windows Lean statement](../../lean/Requirements/Discv5ShellSockaddrX86_64Windows.lean) · [macOS Lean statement](../../lean/Requirements/Discv5ShellSockaddrX86_64MacOS.lean)
- `equal` covers Linux RISC-V under the ordinary RAM and alignment assumptions. Its 142-byte image requires 144 executable bytes for the final compressed return. Lean proves the two trailing bytes have no effect on that return. [Expected Lean statement](../../lean/Requirements/Discv5ShellSockaddrRISCV64Linux.lean)

## Function `discv5_shell_endpoint`

Reads a native socket address as an endpoint.

### Signature

```
discv5_shell_endpoint(sockaddr, endpoint) -> 1 or 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sockaddr` | input | a native socket address |
| `endpoint` | output | [`Endpoint`](node.md#type-endpoint) |

### Caller must

- On Linux RISC-V, supply aligned, stable ordinary RAM for at least 24 bytes of native socket-address fields and a separate, aligned, exclusive 32-byte output region.
- On x86-64, supply at least 24 stable bytes for the native socket-address fields, a separate writable 32-byte endpoint, and a stable eight-byte return slot.
- On ARM64, supply at least 24 stable readable bytes for the native socket-address fields and a separate, exclusive writable 32-byte endpoint.
- Preserve the mappings and ownership of the code, input, and output through the return.

### Function does

- Returns 1 for IPv4 or IPv6, else 0.
- Gives an IPv4-mapped IPv6 address as IPv4.
- A rejected family leaves the decoded UDP port and clears the rest of the output.

### Function never

- Writes more than `endpoint`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 0 bytes on Linux ARM64, 0 bytes on Linux RISC-V, 8 bytes on macOS x86-64, 0 bytes on macOS ARM64, 8 bytes on Windows x86-64, 0 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `discv5_shell_endpoint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns 1 or 0, not a status.
- Argument order: `sockaddr`, `endpoint`.

### Proofs

- `equal` covers Linux RISC-V. It checks the pinned EthLib endpoint projection, the unsupported-family result, the bounded return, and the native ABI. [Expected Lean statement](../../lean/Requirements/Discv5ShellEndpointLinuxRISCV64.lean)
- `equal` covers x86-64 on Linux, Windows, and macOS. The decoded endpoint is independent of the IPv6 scope bytes beyond the first 24 input bytes. [Linux Lean statement](../../lean/Requirements/Discv5ShellEndpointX86_64Linux.lean) · [Windows Lean statement](../../lean/Requirements/Discv5ShellEndpointX86_64Windows.lean) · [macOS Lean statement](../../lean/Requirements/Discv5ShellEndpointX86_64MacOS.lean)
- `equal` covers ARM64 on Linux, Windows, and macOS. It checks each platform's native address-family layout, IPv4-mapped normalization, and identical output when permitted peer activity leaves the owned input unchanged. [Linux Lean statement](../../lean/Requirements/Discv5ShellEndpointARM64Linux.lean) · [Windows Lean statement](../../lean/Requirements/Discv5ShellEndpointARM64Windows.lean) · [macOS Lean statement](../../lean/Requirements/Discv5ShellEndpointARM64MacOS.lean)

## Function `discv5_shell_now`

Reads the monotonic clock in milliseconds.

### Signature

```
discv5_shell_now() -> milliseconds
```

### Caller must

- Compute absolute deadlines using samples from this provider.
- On Linux ARM64 and RISC-V, provide an aligned stack and a private, writable and readable 16-byte `timespec` slot below it for the duration of the call.
- On Linux x86-64, provide a SysV-aligned stack with a readable return slot and a separate private 24-byte frame below it. The first 16 bytes of that frame form the readable and writable `timespec` slot. Treat the clock outcome, successful sample and offsets written by Linux as public for the trace model.
- On Linux, provide the synchronous `clock_gettime` boundary for the native Linux ABI. Linux may copy part of the slot before reporting an error. The call leaves no pending access to the slot.
- On macOS x86-64, provide a System V aligned stack with a readable return slot and a separate private 16-byte writable frame below it. The loader binds the named `libSystem!clock_gettime_nsec_np` non-lazy GOT entry to the genuine executable API before the first call, keeps the code and slot stable, and excludes API interposition and replacement. The synchronous API preserves the System V callee-saved state and caller-owned memory. Its own stack and TLS are outside the modeled frame.
- On macOS ARM64, the loader resolves the named `libSystem!clock_gettime_nsec_np` non-lazy GOT entry to the genuine executable API before the first call, keeps the entry and checked code stable, and loads code and GOT with a common page-compatible slide. The API returns synchronously and preserves the native callee-saved state. The loader configuration excludes interposition and replacement of that API.
- On Windows x86-64, the System V shell entry calls the named `api-ms-win-core-realtime-l1-1-1.dll!QueryInterruptTimePrecise` import using the Windows x64 API convention. Provide a private 40-byte frame for the 32-byte home area and aligned 8-byte output. The loader resolves the named IAT entry to the genuine executable API, keeps the import slot and checked caller and thunk stable, and applies a common executable slide. The API returns synchronously, preserves Windows x64 nonvolatile state, and writes the unsigned 64-bit sample to the output loan and may write its home area. It retains no access to either after return.
- On Windows ARM64, the loader resolves the named `api-ms-win-core-realtime-l1-1-1.dll!QueryInterruptTimePrecise` import to the genuine executable API entry, keeps its import slot and checked code stable through the call, and loads the main code and thunk with a common page-compatible slide. Provide a private 80-byte stack frame with an aligned 8-byte output loan. The synchronous API writes the unsigned 64-bit sample to that loan, preserves the native callee-saved state, and retains no access to the loan after return.

### Function does

- Returns 0 when the clock fails on Linux or macOS. Zero can also be a valid millisecond sample.
- On macOS, invokes `clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)` once and divides its unsigned 64-bit nanosecond result by 1000000. The clock includes time spent asleep. The libSystem conversion from continuous ticks first multiplies the unsigned 64-bit tick count by the timebase numerator, then divides by the denominator. This finite-width arithmetic can wrap before division. [Apple Libc-1669.60.4](https://github.com/apple-oss-distributions/Libc/blob/Libc-1669.60.4/gen/clock_gettime.c#L99-L122)
- On Windows, invokes `QueryInterruptTimePrecise` once and divides the unsigned 64-bit result in 100-nanosecond units by 10000, truncating submilliseconds. Interrupt time includes time spent asleep. [Microsoft QueryInterruptTimePrecise](https://learn.microsoft.com/en-us/windows/win32/api/realtimeapiset/nf-realtimeapiset-queryinterrupttimeprecise) · [Microsoft QueryInterruptTime](https://learn.microsoft.com/en-us/windows/win32/api/realtimeapiset/nf-realtimeapiset-queryinterrupttime)
- On Linux, invokes `clock_gettime(CLOCK_MONOTONIC)` once. A successful result supplies nonnegative seconds and normalized nanoseconds. The adapter returns `seconds * 1000 + nanoseconds / 1000000` in the unsigned 64-bit return register, truncating submilliseconds and wrapping modulo 2⁶⁴.

### Function never

- Writes more than its own stack.

### Limits

- Stack of its own: 32 bytes on Linux x86-64, 16 bytes on Linux ARM64, 16 bytes on Linux RISC-V, 16 bytes on macOS x86-64, 64 bytes on macOS ARM64, 48 bytes on Windows x86-64, 80 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `discv5_shell_now`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns milliseconds, not a status.

### Proofs

- `equal` covers Linux RISC-V under the declared clock boundary, including error returns and partial writes. It bounds user instructions and the single environment step. The timing model accounts for multiplication and division costs using their public operands. Linux supplies the elapsed time spent inside the syscall. [Expected Lean statement](../../lean/Requirements/Discv5ShellNowLinuxRISCV64.lean) · [Linux v6.12 syscall assignment](https://github.com/torvalds/linux/blob/v6.12/include/uapi/asm-generic/unistd.h) · [Linux v6.12 clock implementation](https://github.com/torvalds/linux/blob/v6.12/kernel/time/time.c)
- `equal` covers Linux ARM64 under the same clock contract. The proof checks the fetched `SVC #0`, the native arguments and stack lease, the error path, and the conversion of a successful sample to milliseconds. [Expected Lean statement](../../lean/Requirements/Discv5ShellNowARM64Linux.lean)
- `equal` covers Linux x86-64 under the declared clock boundary. It checks syscall 228, completion within 17 modeled steps, the stack lease, and the return value after success or a partial-write failure. The timing model uses public multiplication and division operands. [Expected Lean statement](../../lean/Requirements/Discv5ShellNowX86_64Linux.lean)
- `equal` covers Windows x86-64 and ARM64 under the declared loader and synchronous clock boundary. It checks the linked import, eight-byte output loan, private stack, caller ABI, and unsigned millisecond conversion. It bounds completed calls by 11 observations on x86-64 and 21 on ARM64. The modeled timing accounts for division on public operands and excludes time inside the API. [Windows x86-64 requirements](../../lean/Requirements/Discv5ShellNowX86_64Windows.lean) · [Windows ARM64 requirements](../../lean/Requirements/Discv5ShellNowARM64Windows.lean)
- `equal` covers macOS x86-64 and ARM64 under the declared loader and synchronous clock boundary. It checks the non-lazy named GOT binding, the raw clock identifier, the caller ABI and stack, and conversion of the returned finite-width sample. It bounds completed calls by nine observations on x86-64 and 19 on ARM64. The system library supplies its own elapsed time. [macOS x86-64 requirements](../../lean/Requirements/Discv5ShellNowX86_64MacOS.lean) · [macOS ARM64 requirements](../../lean/Requirements/Discv5ShellNowARM64MacOS.lean)
## Type `ShellContext`

The native resource context of the shell: one UDP socket.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `socket` | u64 | The descriptor or SOCKET; all ones when closed |
| 8 | `family` | u64 | Requested family, 4 or 6 for an open socket |
| 16 | `started` | u64 | Windows Winsock reference state and teardown outcome |

### Rules

- Size: 64 bytes (`DISCV5_SHELL_SIZE`).
- One thread uses a context at a time.
- Native and opaque to the core. The Windows caller may read the lifecycle field after open or close while holding serialized access.

| Windows value | Meaning |
|---|---|
| 0 | Released. The socket field is the closed sentinel and there is no context-owned Winsock reference. |
| 1 | A Winsock reference is owned. Open initializes this state after successful startup. A live socket requires this state. |
| 2 | Socket release unresolved. The stored handle is an ownership record of uncertain validity. The Winsock reference is still held. |
| 3 | Winsock release unresolved. The socket is closed and consumption of the Winsock reference is unconfirmed. |

## Test vectors

- [Windows Open vectors](../../tests/runner/shell_open_windows.c) check native-ABI call order, argument values and injected setup and cleanup outcomes. Expected results follow the Open requirements.
- The same Windows test source links to Winsock to verify bound IPv4 and IPv6 loopback endpoints, IPv6 dual-stack mode and would-block on an empty socket.
- go-ethereum v1.17.10 conformance suite: `devp2p discv5 test`
  - Run by: [tests/conformance/](../../tests/conformance/) against the test node on each target

## Results

<!-- CI generates the tick table for each function here. -->

### `discv5_shell_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_shell_clock`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_shell_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_shell_receive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_shell_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `discv5_shell_sockaddr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_shell_endpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `discv5_shell_now`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
