"""Check registered assembly proofs against an externally pinned expected checkout."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile


IMPORTED = runpy.run_path(str(Path(__file__).with_name("check_imported_equal.py")))
IMPORTED_PROFILE = IMPORTED["PROFILE"]
imported_call = IMPORTED["imported_call"]
challenge_new = IMPORTED["challenge_new"]

REGISTRY = "lean/equal-claims.json"
WORKFLOW = ".github/workflows/ci.yml"
TOOLCHAIN = "leanprover/lean4:v4.29.1"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGETS = {
    "arm64": ("ARM64", "aapcs64", ("linux", "windows", "macos")),
    "x86_64": ("X86_64", "sysv-amd64", ("linux", "windows", "macos")),
    "riscv64": ("RISCV64", "rv64gc-lp64d", ("linux",)),
}
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
HASH = re.compile(r"[0-9a-f]{40}")
LOCAL_ROOTS = {"Reference", "Models", "Proofs", "Requirements", "ImportedProofs"}
PINNED_SOURCE_ROOTS = {root: Path("lean") for root in LOCAL_ROOTS}
PINNED_SOURCE_ROOTS["EthLib"] = Path("lean/Imports/ethlib")
PINNED_SOURCE_ROOTS["EthLibRouting"] = PINNED_SOURCE_ROOTS["EthLib"]
PINNED_SOURCE_ROOTS["EthLibPacket"] = Path("lean/Imports/ethlib-packet")
PINNED_SOURCE_ROOTS["EthLibIdentity"] = Path("lean/Imports/ethlib-identity")
STACK = "--tstack=400000"
REPLAY_STACK_BYTES = 512 * 1024 * 1024
LEAF = "position-independent-core-leaf"
DIRECT_CALL = "position-independent-core-direct-call"
SHELL_LEAF = "position-independent-shell-leaf"
SHELL_RV64_CLOCK = "position-independent-shell-linux-rv64-clock"
SHELL_ARM64_CLOCK = "position-independent-shell-linux-arm64-clock"
SHELL_RV64_CLOCK_ENTROPY = "position-independent-shell-linux-rv64-clock-entropy"
SHELL_ARM64_CLOCK_ENTROPY = "position-independent-shell-linux-arm64-clock-entropy"
SHELL_X86_CLOCK = "position-independent-shell-linux-x86-64-clock"
SHELL_X86_CLOCK_ENTROPY = "position-independent-shell-linux-x86-64-clock-entropy"
SHELL_LINUX_RV64_SEND = "position-independent-shell-linux-rv64-send"
SHELL_LINUX_ARM64_SEND = "position-independent-shell-linux-arm64-send"
SHELL_LINUX_X86_SEND = "position-independent-shell-linux-x86-64-send"
SHELL_LINUX_RV64_RECEIVE = "position-independent-shell-linux-rv64-receive"
SHELL_LINUX_ARM64_RECEIVE = "position-independent-shell-linux-arm64-receive"
SHELL_LINUX_X86_RECEIVE = "position-independent-shell-linux-x86-64-receive"
SHELL_MACOS_X86_RNG = "linked-shell-macos-x86_64-rng"
SHELL_MACOS_ARM64_RNG = "linked-shell-macos-arm64-rng"
SHELL_WINDOWS_ARM64_RNG = "linked-shell-windows-arm64-rng"
SHELL_WINDOWS_X86_RNG = "linked-shell-windows-x86-64-rng"
SHELL_WINDOWS_X86_CLOCK = "linked-shell-windows-x86-64-clock"
SHELL_WINDOWS_ARM64_SEND = "linked-shell-windows-arm64-send"
SHELL_WINDOWS_X86_SEND = "linked-shell-windows-x86-64-send"
SHELL_WINDOWS_ARM64_CLOCK = "linked-shell-windows-arm64-clock"
MACOS_X86_RNG = {"operation": "getentropy", "library": "libSystem", "apiAbi": "sysv", "length": 32, "offset": 44}
MACOS_ARM64_RNG = {"operation": "getentropy", "library": "libSystem", "apiAbi": "aapcs64", "length": 32, "offset": 48}
SHELL_MACOS_X86_CLOCK = "linked-shell-macos-x86-64-eager-clock"
SHELL_MACOS_ARM64_CLOCK = "linked-shell-macos-arm64-eager-clock"
LINUX_RV64_CLOCK = {"operation": "clock_gettime", "number": 113, "clock": "CLOCK_MONOTONIC", "offset": 10}
LINUX_ARM64_CLOCK = {"operation": "clock_gettime", "number": 113, "clock": "CLOCK_MONOTONIC", "offset": 16}
LINUX_RV64_ENTROPY = {"operation": "getrandom", "number": 278, "length": 32, "flags": 0, "offset": 42}
LINUX_ARM64_ENTROPY = {"operation": "getrandom", "number": 278, "length": 32, "flags": 0, "offset": 56}
LINUX_X86_CLOCK = {"operation": "clock_gettime", "number": 228, "clock": "CLOCK_MONOTONIC", "offset": 17}
LINUX_X86_ENTROPY = {"operation": "getrandom", "number": 318, "length": 32, "flags": 0, "offset": 51}
WINDOWS_INTERRUPT_TIME = {
    "operation": "QueryInterruptTimePrecise",
    "library": "api-ms-win-core-realtime-l1-1-1.dll",
    "outputBytes": 8,
}
WINDOWS_X86_CLOCK = {**WINDOWS_INTERRUPT_TIME, "apiAbi": "win64", "offset": 9}
WINDOWS_ARM64_CLOCK = {**WINDOWS_INTERRUPT_TIME, "apiAbi": "windows-arm64", "offset": 28}
WINDOWS_ARM64_RNG = {"operation": "BCryptGenRandom", "library": "bcrypt.dll", "apiAbi": "windows-arm64", "handle": 0, "length": 32, "flags": 2, "offset": 56}
WINDOWS_X86_RNG = {"operation": "BCryptGenRandom", "library": "bcrypt.dll", "apiAbi": "win64", "handle": 0, "length": 32, "flags": 2, "offset": 53}
MACOS_X86_CLOCK = {"operation": "clock_gettime_nsec_np", "library": "libSystem", "clock": 4, "offset": 9}
MACOS_ARM64_CLOCK = {"operation": "clock_gettime_nsec_np", "library": "libSystem", "clock": 4, "offset": 24}
SHELL_MACOS_ARM64_CLOSE = "linked-shell-macos-arm64-lazy-close"
SHELL_MACOS_X86_CLOSE = "linked-shell-macos-x86-64-lazy-close"
SYSTEM_MACOS_CLOSE_IMPORTS = {
    SHELL_MACOS_ARM64_CLOSE: {"symbol": "_close$NOCANCEL", "type": "ARM64_RELOC_BRANCH26"},
    SHELL_MACOS_X86_CLOSE: {"symbol": "_close$NOCANCEL", "type": "X86_64_RELOC_BRANCH"},
}
WINDOWS_X86_SEND = {
    "operations": [
        {"operation": "sendto", "offset": 123, "stubDelta": 3429, "iatDelta": 5048},
        {"operation": "WSAGetLastError", "offset": 133, "stubDelta": 3371, "iatDelta": 5032},
    ],
    "library": "WS2_32.dll", "apiAbi": "win64", "flags": 0,
}
WINDOWS_ARM64_SEND = {
    "operation": "sendto", "library": "WS2_32.dll", "apiAbi": "windows-arm64", "flags": 0,
    "offset": 120, "stubDelta": 3236, "iatPageDelta": 4096, "iatOffset": 3000,
    "error": {"operation": "WSAGetLastError", "offset": 132, "stubDelta": 3200,
              "iatPageDelta": 4096, "iatOffset": 2936},
}
SHELL_WINDOWS_ARM64_CLOSE = "linked-shell-windows-arm64-close"
SHELL_WINDOWS_X86_CLOSE = "linked-shell-windows-x86-64-close"
WINDOWS_ARM64_CLOSE = {
    "operations": [
        {"operation": "closesocket", "offset": 48, "stubDelta": 2668,
         "iatPageDelta": 4096, "iatOffset": 2968},
        {"operation": "WSACleanup", "offset": 72, "stubDelta": 2656,
         "iatPageDelta": 4096, "iatOffset": 2928},
    ],
    "library": "WS2_32.dll", "apiAbi": "windows-arm64",
}
WINDOWS_X86_CLOSE = {
    "operations": [
        {"operation": "closesocket", "offset": 33, "stubDelta": 2975, "iatDelta": 5048},
        {"operation": "WSACleanup", "offset": 56, "stubDelta": 2968, "iatDelta": 4992},
    ],
    "library": "WS2_32.dll", "apiAbi": "win64",
}
SHELL_WINDOWS_ARM64_RECEIVE = "linked-shell-windows-arm64-receive"
WINDOWS_ARM64_RECEIVE = {
    "operations": [
        {"operation": "WSAPoll", "offset": 92, "stubDelta": 2980, "iatPageDelta": 4096, "iatOffset": 2944},
        {"operation": "recvfrom", "offset": 144, "stubDelta": 2940, "iatPageDelta": 4096, "iatOffset": 2992},
        {"operation": "WSAGetLastError", "offset": 260, "stubDelta": 2764, "iatPageDelta": 4096, "iatOffset": 2936},
    ],
    "library": "WS2_32.dll", "apiAbi": "windows-arm64",
}
SHELL_WINDOWS_X86_RECEIVE = "linked-shell-windows-x86-64-receive"
WINDOWS_X86_RECEIVE = {
    "operations": [
        {"operation": "WSAPoll", "offset": 96, "stubDelta": 3296, "iatDelta": 4976},
        {"operation": "recvfrom", "offset": 172, "stubDelta": 3236, "iatDelta": 5008},
        {"operation": "WSAGetLastError", "offset": 279, "stubDelta": 3049, "iatDelta": 5032},
    ],
    "library": "WS2_32.dll", "apiAbi": "win64",
}
SHELL_MACOS_ARM64_SEND = "linked-shell-macos-arm64-eager-send"
SHELL_MACOS_X86_SEND = "linked-shell-macos-x86-64-eager-send"


def macos_send_boundary(abi, send, error):
    return {
        "operations": [
            {"operation": operation, "symbol": symbol, "library": "libSystem", "apiAbi": abi, "offset": offset}
            for operation, symbol, offset in (("sendto", "_sendto", send), ("__error", "___error", error))
        ],
        "flags": 0,
        "runtime": {"macOSMinimum": "11.0"},
        "fixups": "non-lazy-libSystem-got",
        "cancellation": "enabled-pthread-at-sendto",
    }


MACOS_ARM64_SEND = macos_send_boundary("aapcs64", 116, 124)
MACOS_X86_SEND = macos_send_boundary("sysv-x86-64", 111, 122)
SHELL_MACOS_ARM64_RECEIVE = "linked-shell-macos-arm64-receive"
SHELL_MACOS_X86_RECEIVE = "linked-shell-macos-x86-64-receive"


def macos_receive_boundary(arm):
    sites = [
        (172, 80, "pthread_setcancelstate"), (176, 85, "kqueue"), (188, 105, "pthread_self"),
        (236, 194, "pthread_setcancelstate"), (308, 304, "kevent64"), (360, 383, "poll"),
        (396, 433, "pthread_setcancelstate"), (428, 476, "calloc"),
        (500, 523, "pthread_setcancelstate"), (524, 547, "select$DARWIN_EXTSN"),
        (560, 580, "__error"), (576, 590, "__error"), (596, 602, "pthread_setcancelstate"),
        (628, 649, "pthread_setcancelstate"), (648, 667, "__error"), (700, 719, "poll"),
        (752, 783, "recvfrom"), (836, 866, "__error"), (912, 931, "free"),
        (924, 937, "close$NOCANCEL"),
    ]
    if arm:
        sites = [(48, None, "mach_timebase_info"), (92, None, "mach_continuous_time")] + sites
    return {
        "operations": [
            {"operation": name, "symbol": "_" + name, "library": "libSystem",
             "apiAbi": "aapcs64" if arm else "sysv-x86-64", "offset": a if arm else x,
             "binding": "eager" if name == "__error" else "lazy"}
            for a, x, name in sites
        ],
        "runtime": {"macOSMinimum": "11.0"},
        "clock": "CLOCK_MONOTONIC_RAW",
        "cancellation": "deferred-pthread",
        "cleanup": {"call": 616 if arm else 635, "entry": 892 if arm else 916},
    }


SHELL_LINUX_X86_OPEN = "position-independent-shell-linux-x86-64-open"
SHELL_LINUX_ARM64_OPEN = "position-independent-shell-linux-arm64-open"
SHELL_LINUX_RV64_OPEN = "position-independent-shell-linux-rv64-open"
SHELL_WINDOWS_ARM64_OPEN = "linked-shell-windows-arm64-open"
SHELL_WINDOWS_X86_OPEN = "linked-shell-windows-x86-64-open"
SHELL_MACOS_ARM64_OPEN = "linked-shell-macos-arm64-open"
SHELL_MACOS_X86_OPEN = "linked-shell-macos-x86-64-open"
SHELL_OPEN_LAYOUTS = {
    SHELL_LINUX_X86_OPEN: (1, 361, 224, 301),
    SHELL_LINUX_ARM64_OPEN: (4, 352, 200, 276),
    SHELL_LINUX_RV64_OPEN: (4, 276, 160, 220),
    SHELL_WINDOWS_ARM64_OPEN: (4, 456, 288, 348),
    SHELL_WINDOWS_X86_OPEN: (1, 510, 336, 407),
    SHELL_MACOS_ARM64_OPEN: (4, 320, 192, 252),
    SHELL_MACOS_X86_OPEN: (1, 338, 216, 280),
}


def macos_open_boundary(arm):
    sites = [
        (32, 81, "__error"), (124, 136, "socket"), (172, 197, "setsockopt"),
        (208, 229, "bind"), (236, 263, "getsockname"), (272, 297, "close"),
    ]
    return {
        "operations": [
            {"operation": name, "symbol": "_" + name, "library": "libSystem",
             "apiAbi": "aapcs64" if arm else "sysv-x86-64", "offset": a if arm else x,
             "binding": "lazy"}
            for a, x, name in sites
        ],
        "runtime": {"macOSMinimum": "11.0"},
        "cancellation": "disabled-during-open",
    }


SHELL_ENVIRONMENT_TARGETS = {
    SHELL_LINUX_X86_OPEN: (("discv5_shell_open", "x86_64", "linux"), {
        "operations": [
            {"operation": "socket", "number": 41, "offset": 137},
            {"operation": "setsockopt", "number": 54, "offset": 204},
            {"operation": "bind", "number": 49, "offset": 243},
            {"operation": "getsockname", "number": 51, "offset": 283},
            {"operation": "close", "number": 3, "offset": 326},
        ],
    }),
    SHELL_LINUX_ARM64_OPEN: (("discv5_shell_open", "arm64", "linux"), {
        "operations": [
            {"operation": "socket", "number": 198, "offset": 120},
            {"operation": "setsockopt", "number": 208, "offset": 176},
            {"operation": "bind", "number": 200, "offset": 220},
            {"operation": "getsockname", "number": 204, "offset": 256},
            {"operation": "close", "number": 57, "offset": 300},
        ],
    }),
    SHELL_LINUX_RV64_OPEN: (("discv5_shell_open", "riscv64", "linux"), {
        "operations": [
            {"operation": "socket", "number": 198, "offset": 98, "archiveOffset": 98},
            {"operation": "setsockopt", "number": 208, "offset": 140, "archiveOffset": 140},
            {"operation": "bind", "number": 200, "offset": 174, "archiveOffset": 178},
            {"operation": "getsockname", "number": 204, "offset": 202, "archiveOffset": 206},
            {"operation": "close", "number": 57, "offset": 240, "archiveOffset": 248},
        ],
    }),
    SHELL_WINDOWS_ARM64_OPEN: (("discv5_shell_open", "arm64", "windows"), {
        "operations": [
            {"operation": "WSAStartup", "offset": 116, "stubDelta": 3476, "iatPageDelta": 4096, "iatOffset": 2952},
            {"operation": "socket", "offset": 184, "stubDelta": 3420, "iatPageDelta": 4096, "iatOffset": 3016},
            {"operation": "setsockopt", "offset": 236, "stubDelta": 3380, "iatPageDelta": 4096, "iatOffset": 3008},
            {"operation": "ioctlsocket", "offset": 268, "stubDelta": 3360, "iatPageDelta": 4096, "iatOffset": 2984},
            {"operation": "bind", "offset": 304, "stubDelta": 3336, "iatPageDelta": 4096, "iatOffset": 2960},
            {"operation": "getsockname", "offset": 332, "stubDelta": 3320, "iatPageDelta": 4096, "iatOffset": 2976},
            {"operation": "WSAGetLastError", "offset": 360, "stubDelta": 3304, "iatPageDelta": 4096, "iatOffset": 2936},
            {"operation": "closesocket", "offset": 372, "stubDelta": 3304, "iatPageDelta": 4096, "iatOffset": 2968},
            {"operation": "WSAGetLastError", "offset": 396, "stubDelta": 3268, "iatPageDelta": 4096, "iatOffset": 2936},
            {"operation": "WSACleanup", "offset": 404, "stubDelta": 3284, "iatPageDelta": 4096, "iatOffset": 2928},
        ],
        "library": "WS2_32.dll", "apiAbi": "windows-arm64",
    }),
    SHELL_WINDOWS_X86_OPEN: (("discv5_shell_open", "x86_64", "windows"), {
        "operations": [
            {"operation": "WSAStartup", "offset": 136, "stubDelta": 3784, "iatDelta": 5144},
            {"operation": "socket", "offset": 208, "stubDelta": 3728, "iatDelta": 5192},
            {"operation": "setsockopt", "offset": 275, "stubDelta": 3677, "iatDelta": 5168},
            {"operation": "ioctlsocket", "offset": 315, "stubDelta": 3653, "iatDelta": 5128},
            {"operation": "bind", "offset": 352, "stubDelta": 3632, "iatDelta": 5088},
            {"operation": "getsockname", "offset": 388, "stubDelta": 3612, "iatDelta": 5088},
            {"operation": "WSAGetLastError", "offset": 418, "stubDelta": 3598, "iatDelta": 5032},
            {"operation": "closesocket", "offset": 429, "stubDelta": 3603, "iatDelta": 5048},
            {"operation": "WSAGetLastError", "offset": 452, "stubDelta": 3564, "iatDelta": 5032},
            {"operation": "WSACleanup", "offset": 460, "stubDelta": 3588, "iatDelta": 4992},
        ],
        "library": "WS2_32.dll", "apiAbi": "win64",
    }),
    SHELL_MACOS_ARM64_OPEN: (("discv5_shell_open", "arm64", "macos"), macos_open_boundary(True)),
    SHELL_MACOS_X86_OPEN: (("discv5_shell_open", "x86_64", "macos"), macos_open_boundary(False)),
    SHELL_MACOS_ARM64_RECEIVE: (("discv5_shell_receive", "arm64", "macos"), macos_receive_boundary(True)),
    SHELL_MACOS_X86_RECEIVE: (("discv5_shell_receive", "x86_64", "macos"), macos_receive_boundary(False)),
    SHELL_WINDOWS_ARM64_RECEIVE: (("discv5_shell_receive", "arm64", "windows"), WINDOWS_ARM64_RECEIVE),
    SHELL_WINDOWS_X86_RECEIVE: (("discv5_shell_receive", "x86_64", "windows"), WINDOWS_X86_RECEIVE),
    SHELL_WINDOWS_ARM64_CLOSE: (("discv5_shell_close", "arm64", "windows"), WINDOWS_ARM64_CLOSE),
    SHELL_WINDOWS_X86_CLOSE: (("discv5_shell_close", "x86_64", "windows"), WINDOWS_X86_CLOSE),
    SHELL_MACOS_ARM64_SEND: (("discv5_shell_send", "arm64", "macos"), MACOS_ARM64_SEND),
    SHELL_MACOS_X86_SEND: (("discv5_shell_send", "x86_64", "macos"), MACOS_X86_SEND),
    SHELL_WINDOWS_ARM64_SEND: (("discv5_shell_send", "arm64", "windows"), WINDOWS_ARM64_SEND),
    SHELL_WINDOWS_X86_SEND: (("discv5_shell_send", "x86_64", "windows"), WINDOWS_X86_SEND),
    SHELL_LINUX_RV64_SEND: (("discv5_shell_send", "riscv64", "linux"),
        {"operation": "sendto", "number": 206, "flags": 0, "offset": 88, "archiveOffset": 92}),
    SHELL_LINUX_ARM64_SEND: (("discv5_shell_send", "arm64", "linux"),
        {"operation": "sendto", "number": 206, "flags": 0, "offset": 120}),
    SHELL_LINUX_X86_SEND: (("discv5_shell_send", "x86_64", "linux"),
        {"operation": "sendto", "number": 44, "flags": 0, "offset": 117}),
    SHELL_LINUX_RV64_RECEIVE: (("discv5_shell_receive", "riscv64", "linux"), {
        "operations": [
            {"operation": "ppoll", "number": 73, "offset": 94, "archiveOffset": 98},
            {"operation": "recvfrom", "number": 207, "flags": 64, "offset": 160, "archiveOffset": 168},
        ],
    }),
    SHELL_LINUX_ARM64_RECEIVE: (("discv5_shell_receive", "arm64", "linux"), {
        "operations": [
            {"operation": "ppoll", "number": 73, "offset": 120},
            {"operation": "recvfrom", "number": 207, "flags": 64, "offset": 212},
        ],
    }),
    SHELL_LINUX_X86_RECEIVE: (("discv5_shell_receive", "x86_64", "linux"), {
        "operations": [
            {"operation": "ppoll", "number": 271, "offset": 137},
            {"operation": "recvfrom", "number": 45, "flags": 64, "offset": 236},
        ],
    }),
    SHELL_MACOS_ARM64_CLOSE: (("discv5_shell_close", "arm64", "macos"),
        {"operation": "close$NOCANCEL", "library": "libSystem", "apiAbi": "aapcs64", "offset": 36,
         "stubDelta": 17488, "helperDelta": 420, "commonDelta": -96, "lazyBindIndex": 98,
         "slotDelta": 53856, "cookieDelta": 54072, "binderSlotDelta": 37480}),
    SHELL_MACOS_X86_CLOSE: (("discv5_shell_close", "x86_64", "macos"),
        {"operation": "close$NOCANCEL", "library": "libSystem", "apiAbi": "sysv", "offset": 35,
         "stubDelta": 22102, "helperDelta": 226, "commonDelta": -76, "lazyBindIndex": 98,
         "slotDelta": 38432, "cookieDelta": 38632, "binderSlotDelta": 34344}),
    SHELL_RV64_CLOCK: (("discv5_shell_now", "riscv64", "linux"), LINUX_RV64_CLOCK),
    SHELL_ARM64_CLOCK: (("discv5_shell_now", "arm64", "linux"), LINUX_ARM64_CLOCK),
    "position-independent-shell-linux-arm64-close":
        (("discv5_shell_close", "arm64", "linux"), {"operation": "close", "number": 57, "offset": 28}),
    "position-independent-shell-linux-x86-64-close":
        (("discv5_shell_close", "x86_64", "linux"), {"operation": "close", "number": 3, "offset": 24}),
    "position-independent-shell-linux-rv64-close":
        (("discv5_shell_close", "riscv64", "linux"), {"operation": "close", "number": 57, "offset": 20}),
    SHELL_RV64_CLOCK_ENTROPY: (("discv5_shell_clock", "riscv64", "linux"), LINUX_RV64_ENTROPY),
    SHELL_ARM64_CLOCK_ENTROPY: (("discv5_shell_clock", "arm64", "linux"), LINUX_ARM64_ENTROPY),
    SHELL_X86_CLOCK: (("discv5_shell_now", "x86_64", "linux"), LINUX_X86_CLOCK),
    SHELL_X86_CLOCK_ENTROPY: (("discv5_shell_clock", "x86_64", "linux"), LINUX_X86_ENTROPY),
    SHELL_MACOS_X86_RNG: (("discv5_shell_clock", "x86_64", "macos"), MACOS_X86_RNG),
    SHELL_MACOS_ARM64_RNG: (("discv5_shell_clock", "arm64", "macos"), MACOS_ARM64_RNG),
    SHELL_WINDOWS_ARM64_RNG: (("discv5_shell_clock", "arm64", "windows"), WINDOWS_ARM64_RNG),
    SHELL_WINDOWS_X86_RNG: (("discv5_shell_clock", "x86_64", "windows"), WINDOWS_X86_RNG),
    SHELL_WINDOWS_X86_CLOCK: (("discv5_shell_now", "x86_64", "windows"), WINDOWS_X86_CLOCK),
    SHELL_WINDOWS_ARM64_CLOCK: (("discv5_shell_now", "arm64", "windows"), WINDOWS_ARM64_CLOCK),
    SHELL_MACOS_X86_CLOCK: (("discv5_shell_now", "x86_64", "macos"), MACOS_X86_CLOCK),
    SHELL_MACOS_ARM64_CLOCK: (("discv5_shell_now", "arm64", "macos"), MACOS_ARM64_CLOCK),
}
SYSTEM_CLOCK_IMPORTS = {
    SHELL_WINDOWS_X86_CLOCK: {"symbol": "QueryInterruptTimePrecise", "type": "IMAGE_REL_AMD64_REL32"},
    SHELL_WINDOWS_ARM64_CLOCK: {"symbol": "QueryInterruptTimePrecise", "type": "IMAGE_REL_ARM64_BRANCH26"},
    SHELL_MACOS_X86_CLOCK: {"symbol": "_clock_gettime_nsec_np", "type": "X86_64_RELOC_GOT"},
    SHELL_MACOS_ARM64_CLOCK: {"symbol": "_clock_gettime_nsec_np", "type": "ARM64_GOT_PAIR"},
}
SHELL_PROFILES = {SHELL_LEAF, *SHELL_ENVIRONMENT_TARGETS}
PLATFORM_NAMESPACES = {"linux": "Linux", "windows": "Windows", "macos": "MacOS"}


def claim_key(claim):
    return claim["function"], claim["isa"], claim.get("os")


def callee_key(claim, function):
    return function, claim["isa"], claim.get("os")


def load_only_proofs(claim):
    # ShellOpen reuses syscall, loader and peer lemmas. Keep every incidental
    # Equal import unreachable from the two platform-specific helper calls.
    if claim["profile"] in SHELL_OPEN_LAYOUTS and claim["isa"] != "riscv64":
        isa, platform = claim["isa"], claim["os"]
        prefix = TARGETS[isa][0]
        helpers = [("now", "linux")]
        if platform != "linux":
            helpers.append(("endpoint", "linux"))
            if isa == "arm64":
                helpers.extend([("sockaddr", "linux"), ("now", "windows")])
                if platform == "macos":
                    helpers.extend([("now", "macos"), ("endpoint", "windows")])
        return {
            ("discv5_shell_" + name, isa, system):
                f"Equal.Discv5Shell{name.title()}{prefix}{PLATFORM_NAMESPACES[system]}"
            for name, system in helpers
        }
    # Mac receive shares Linux event models and the ARM proof imports
    # Intel service types. CheckEqual excludes these theorems from its proof.
    if claim["profile"] in (SHELL_MACOS_ARM64_RECEIVE, SHELL_MACOS_X86_RECEIVE):
        isa = claim["isa"]
        prefix = TARGETS[isa][0]
        result = {
            ("discv5_shell_now", isa, "linux"): f"Equal.Discv5ShellNow{prefix}Linux",
            ("discv5_shell_endpoint", isa, "linux"): f"Equal.Discv5ShellEndpoint{prefix}Linux",
        }
        if isa == "arm64":
            result.update({
                ("discv5_shell_now", "x86_64", "macos"): "Equal.Discv5ShellNowX86_64MacOS",
                ("discv5_shell_endpoint", "x86_64", "macos"): "Equal.Discv5ShellEndpointX86_64MacOS",
            })
        return result
    # The RISC-V encoder reuses NodeAdd's Copy boundary, which imports Zero.
    # CheckEqual must reject any use of the Zero proof by the encoder.
    if claim_key(claim) == ("discv5_packet_encode", "riscv64", None):
        return {("discv5_zero", "riscv64", None): "Equal.Discv5ZeroRISCV64"}
    # Shared bucket and frame imports bring in both unrelated proofs.
    if claim_key(claim) == ("discv5_enr_decode", "arm64", None):
        return {("discv5_equal", "arm64", None): "Equal.Discv5ByteEqualARM64",
                ("discv5_session_find", "arm64", None): "Equal.Discv5SessionFindARM64"}
    if claim["function"] == "discv5_init" and claim.get("os") is None:
        isa = claim["isa"]
        prefix = TARGETS[isa][0]
        return {
            ("discv5_action", isa, None): f"Equal.Discv5Action{prefix}",
            ("discv5_emit_record", isa, None): f"Equal.Discv5EmitRecord{prefix}",
        }
    if claim["function"] == "discv5_on_whoareyou" and claim.get("os") is None:
        isa = claim["isa"]
        prefix = TARGETS[isa][0]
        return {
            ("discv5_emit_record", isa, None): f"Equal.Discv5EmitRecord{prefix}",
            ("discv5_entry_set", isa, None): f"Equal.Discv5EntrySet{prefix}",
            ("discv5_rlp_bytes", isa, None): f"Equal.Discv5RLPBytes{prefix}",
            ("discv5_reseed", isa, None): f"Equal.Discv5Reseed{prefix}",
            ("discv5_set_endpoint", isa, None): f"Equal.Discv5SetEndpoint{prefix}",
        }
    if claim["function"] == "discv5_on_handshake" and claim.get("os") is None:
        isa = claim["isa"]
        prefix = TARGETS[isa][0]
        return {
            ("discv5_challenge_new", isa, None): f"Equal.Discv5ChallengeNew{prefix}",
            ("discv5_send_whoareyou", isa, None): f"Equal.Discv5SendWhoareyou{prefix}",
        }
    # The macOS peer evaluator imports WindowsPatch, which loads WindowsChild.
    # Its Windows Sockaddr proof must be loadable but unreachable from Mac Send.
    if (claim_key(claim) == ("discv5_shell_send", "arm64", "macos")
        and claim["proofModule"] == "Equal.Discv5ShellSendARM64MacOS"):
        return {("discv5_shell_sockaddr", "arm64", "windows"): "Equal.Discv5ShellSockaddrARM64Windows"}
    # Shared x86 ambient and peer lemmas load LinuxChild. The Intel Mac proof
    # must use the macOS Sockaddr theorem for its actual child call.
    if (claim_key(claim) == ("discv5_shell_send", "x86_64", "macos")
        and claim["proofModule"] == "Equal.Discv5ShellSendX86_64MacOS"):
        return {("discv5_shell_sockaddr", "x86_64", "linux"): "Equal.Discv5ShellSockaddrX86_64Linux"}
    # Windows reuses Linux ambient and memory lemmas. The closure check
    # forbids any dependency on the Linux child theorem.
    if (claim_key(claim) == ("discv5_shell_send", "x86_64", "windows")
        and claim["proofModule"] == "Equal.Discv5ShellSendX86_64Windows"):
        return {("discv5_shell_sockaddr", "x86_64", "linux"): "Equal.Discv5ShellSockaddrX86_64Linux"}
    # Receive reuses instruction and memory lemmas from the Linux proof modules.
    # Its physical calls still have to use the registered Windows child theorems.
    if (claim_key(claim) == ("discv5_shell_receive", "arm64", "windows")
        and claim["proofModule"] == "Equal.Discv5ShellReceiveARM64Windows"):
        return {
            ("discv5_shell_now", "arm64", "linux"): "Equal.Discv5ShellNowARM64Linux",
            ("discv5_shell_endpoint", "arm64", "linux"): "Equal.Discv5ShellEndpointARM64Linux",
        }
    if (claim_key(claim) == ("discv5_shell_receive", "x86_64", "windows")
        and claim["proofModule"] == "Equal.Discv5ShellReceiveX86_64Windows"):
        return {
            ("discv5_shell_sockaddr", "x86_64", "linux"): "Equal.Discv5ShellSockaddrX86_64Linux",
            ("discv5_shell_now", "x86_64", "linux"): "Equal.Discv5ShellNowX86_64Linux",
            ("discv5_shell_endpoint", "x86_64", "linux"): "Equal.Discv5ShellEndpointX86_64Linux",
        }
    return {}


def claim_systems(claim):
    return (claim["os"],) if "os" in claim else TARGETS[claim["isa"]][2]


def image_isa(claim):
    isa = claim["isa"]
    return f"{isa}:{claim['os']}" if "os" in claim else isa


def environment_boundary(claim):
    """Return the named environment operation for this recorded target."""
    target = SHELL_ENVIRONMENT_TARGETS.get(claim["profile"])
    if target is None:
        if "environment" in claim:
            raise ValueError("an environment boundary requires a dedicated shell profile")
        return None
    key, operation = target
    if claim_key(claim) != key or claim.get("environment") != operation:
        raise ValueError("invalid shell environment boundary")
    return operation


def system_clock_import(claim):
    binding = SYSTEM_CLOCK_IMPORTS.get(claim["profile"])
    if binding is None:
        return None
    return {**binding, "offset": environment_boundary(claim)["offset"]}


def system_macos_close_import(claim):
    binding = SYSTEM_MACOS_CLOSE_IMPORTS.get(claim["profile"])
    return None if binding is None else {**binding, "offset": environment_boundary(claim)["offset"]}


def system_rng_import(claim):
    """Return the exact named RNG relocation for its reviewed profiles."""
    binding = {SHELL_MACOS_X86_RNG: {"symbol": "_getentropy", "type": "X86_64_RELOC_GOT"},
               SHELL_MACOS_ARM64_RNG: {"symbol": "_getentropy", "type": "ARM64_GOT_PAIR"},
               SHELL_WINDOWS_ARM64_RNG: {"symbol": "BCryptGenRandom", "type": "IMAGE_REL_ARM64_BRANCH26"},
               SHELL_WINDOWS_X86_RNG: {"symbol": "BCryptGenRandom", "type": "IMAGE_REL_AMD64_REL32"}}.get(claim["profile"])
    return None if binding is None else {**binding, "offset": environment_boundary(claim)["offset"]}


def system_windows_close_imports(claim):
    typ = {
        SHELL_WINDOWS_ARM64_CLOSE: "IMAGE_REL_ARM64_BRANCH26",
        SHELL_WINDOWS_X86_CLOSE: "IMAGE_REL_AMD64_REL32",
    }.get(claim["profile"])
    if typ is None:
        return []
    return [{"symbol": call["operation"], "type": typ, "offset": call["offset"]}
            for call in environment_boundary(claim)["operations"]]


def system_windows_receive_imports(claim):
    if claim["profile"] in (SHELL_WINDOWS_ARM64_RECEIVE, SHELL_WINDOWS_X86_RECEIVE):
        return system_windows_socket_imports(claim)
    return []


def system_windows_socket_imports(claim):
    typ = {
        SHELL_WINDOWS_ARM64_OPEN: "IMAGE_REL_ARM64_BRANCH26",
        SHELL_WINDOWS_X86_OPEN: "IMAGE_REL_AMD64_REL32",
        SHELL_WINDOWS_ARM64_RECEIVE: "IMAGE_REL_ARM64_BRANCH26",
        SHELL_WINDOWS_X86_RECEIVE: "IMAGE_REL_AMD64_REL32",
    }.get(claim["profile"])
    if typ is None:
        return []
    return [{"symbol": call["operation"], "type": typ, "offset": call["offset"]}
            for call in environment_boundary(claim)["operations"]]


def system_windows_send_imports(claim):
    if claim["profile"] == SHELL_WINDOWS_X86_SEND:
        return [{"symbol": call["operation"], "type": "IMAGE_REL_AMD64_REL32", "offset": call["offset"]}
                for call in environment_boundary(claim)["operations"]]
    if claim["profile"] != SHELL_WINDOWS_ARM64_SEND:
        return []
    boundary = environment_boundary(claim)
    return [{"symbol": call["operation"], "type": "IMAGE_REL_ARM64_BRANCH26", "offset": call["offset"]}
            for call in (boundary, boundary["error"])]


def system_macos_send_imports(claim):
    if claim["profile"] not in (SHELL_MACOS_ARM64_SEND, SHELL_MACOS_X86_SEND):
        return []
    return environment_boundary(claim)["operations"]


def shell_calls(claim):
    """Return the checked local calls for the selected shell profile."""
    offsets = {SHELL_RV64_CLOCK_ENTROPY: 20, SHELL_ARM64_CLOCK_ENTROPY: 28, SHELL_X86_CLOCK_ENTROPY: 22,
               SHELL_WINDOWS_ARM64_RNG: 28, SHELL_WINDOWS_X86_RNG: 22, SHELL_MACOS_ARM64_RNG: 28, SHELL_MACOS_X86_RNG: 22}
    offset = offsets.get(claim["profile"])
    expected = [] if offset is None else [{"offset": offset, "function": "discv5_shell_now"}]
    send_offset = {SHELL_LINUX_X86_SEND: 76, SHELL_LINUX_ARM64_SEND: 80,
                   SHELL_LINUX_RV64_SEND: 58, SHELL_WINDOWS_ARM64_SEND: 84, SHELL_MACOS_ARM64_SEND: 80,
                   SHELL_MACOS_X86_SEND: 76, SHELL_WINDOWS_X86_SEND: 78}.get(claim["profile"])
    if send_offset is not None:
        expected = [{"offset": send_offset, "function": "discv5_shell_sockaddr"}]
    if claim["profile"] == SHELL_LINUX_RV64_RECEIVE:
        expected = [
            {"offset": 22, "function": "discv5_shell_now"},
            {"offset": 114, "function": "discv5_shell_now"},
            {"offset": 180, "function": "discv5_shell_endpoint"},
        ]
    if claim["profile"] == SHELL_LINUX_ARM64_RECEIVE:
        expected = [
            {"offset": 32, "function": "discv5_shell_now"},
            {"offset": 144, "function": "discv5_shell_now"},
            {"offset": 236, "function": "discv5_shell_endpoint"},
        ]
    if claim["profile"] == SHELL_LINUX_X86_RECEIVE:
        expected = [
            {"offset": 26, "function": "discv5_shell_now"},
            {"offset": 168, "function": "discv5_shell_now"},
            {"offset": 257, "function": "discv5_shell_endpoint"},
        ]
    if claim["profile"] in (SHELL_MACOS_ARM64_RECEIVE, SHELL_MACOS_X86_RECEIVE):
        arm = claim["isa"] == "arm64"
        expected = [{"offset": 32 if arm else 26, "function": "discv5_shell_now"},
                    {"offset": 772 if arm else 806, "function": "discv5_shell_endpoint"}]
        if (claim.get("entryAlignment"), claim.get("executableExtent"), claim.get("macosSymbol")) != (
                4 if arm else 1, 928 if arm else 942, "_discv5_shell_receive"):
            raise ValueError("invalid macOS receive symbol geometry")
    windows_receive_offsets = {
        SHELL_WINDOWS_ARM64_RECEIVE: (36, 168, 236),
        SHELL_WINDOWS_X86_RECEIVE: (26, 195, 260),
    }.get(claim["profile"])
    if windows_receive_offsets is not None:
        expected = [{"offset": offset, "function": name}
                    for offset, name in zip(windows_receive_offsets,
                        ("discv5_shell_now", "discv5_shell_endpoint", "discv5_shell_now"), strict=True)]
    if claim["profile"] in SHELL_OPEN_LAYOUTS:
        align, extent, sockaddr, endpoint = SHELL_OPEN_LAYOUTS[claim["profile"]]
        expected = [{"offset": sockaddr, "function": "discv5_shell_sockaddr"},
                    {"offset": endpoint, "function": "discv5_shell_endpoint"}]
        symbol = "_discv5_shell_open" if claim["os"] == "macos" else None
        if (claim.get("entryAlignment"), claim.get("executableExtent"), claim.get("macosSymbol")) != (
                align, extent, symbol):
            raise ValueError("invalid open symbol geometry")
    if claim.get("localCalls", []) != expected:
        raise ValueError("invalid local calls for the shell boundary profile")
    return expected


def environment_locations(record, environment):
    """Locate a checked operation in linked code and the original archive."""
    offset = environment["offset"]
    archive_offset = offset + 4 * sum(
        relocation["offset"] < offset and relocation["type"] == "R_RISCV_CALL_PLT+R_RISCV_RELAX"
        for relocation in record["archive"]["localRelocations"]
    )
    if archive_offset != environment.get("archiveOffset", archive_offset):
        raise ValueError("archive operation offset does not match the checked relaxation")
    return {
        kind: hex(int(record[kind]["address"], 16) + (archive_offset if kind == "archive" else offset))
        for kind in ("archive", "node", "runner") if kind in record
    }


def environment_evidence(record, environment):
    """Attach the native locations of each registered operation to a receipt."""
    if record.get("symbol") == "discv5_shell_open" and (
            "library" in environment or "runtime" in environment):
        key = "macosOpenImports" if "runtime" in environment else "winsockOpenImports"
        for kind in ("node", "runner"):
            if kind not in record:
                continue
            linked = record[kind]
            base = int(linked["address"], 16)
            for op, entry in zip(environment["operations"], linked.get(key, []), strict=True):
                if (entry.get("instruction") != hex(base + op["offset"]) or
                    entry.get("symbol") != op.get("symbol", op["operation"]) or
                    entry.get("artifactSha256") != linked["sha256"]):
                    raise ValueError(f"{kind}: wrong socket setup import record")
    if "operations" in environment:
        return {**environment, "operations": [
            {**operation, "locations": environment_locations(record, operation)}
            for operation in environment["operations"]
        ]}
    return {**environment, "locations": environment_locations(record, environment)}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def module_path(name, extension=".lean"):
    return Path(*name.split(".")).with_suffix(extension)


def read_claims(trusted):
    claims = json.loads((trusted / REGISTRY).read_text())["claims"]
    keys = set()
    for claim in claims:
        fn, isa = claim["function"], claim["isa"]
        profile = claim["profile"]
        key = claim_key(claim)
        if not re.fullmatch(r"discv5_[a-z0-9_]+", fn) or isa not in TARGETS or key in keys:
            raise ValueError(f"invalid or duplicate equal claim for {isa}.{fn}")
        environment_boundary(claim)
        imported_call(claim)
        shell = "os" in claim
        if shell:
            if (claim["os"] not in TARGETS[isa][2] or profile not in SHELL_PROFILES or
                not fn.startswith("discv5_shell_") or claim.get("localData")):
                raise ValueError(f"{fn}: invalid shell target or boundary profile")
            shell_calls(claim)
        elif profile not in {LEAF, DIRECT_CALL, IMPORTED_PROFILE} or fn.startswith("discv5_shell_"):
            raise ValueError(f"{fn}: invalid core profile for {isa}")
        keys.add(key)
        calls = claim.get("localCalls", [])
        if (profile == LEAF and calls) or (profile == DIRECT_CALL and not calls):
            raise ValueError(f"{fn}: invalid call profile for {isa}")
        offsets = set()
        call_alignment = {"arm64": 4, "x86_64": 1, "riscv64": 2}[isa]
        for call in calls:
            offset = call["offset"]
            if (type(offset) is not int or offset < 0 or offset % call_alignment or offset in offsets
                or not re.fullmatch(r"discv5_[a-z0-9_]+", call["function"])):
                raise ValueError(f"{fn}: invalid or duplicate call binding")
            offsets.add(offset)
        if not re.fullmatch(r"[a-z0-9-]+\.md", claim["document"]):
            raise ValueError(f"{fn}: invalid reference document")
        for name in (claim["expectedModule"], claim["requirements"], claim["proofModule"],
                     *claim.get("supportModules", [])):
            if not IDENTIFIER.fullmatch(name):
                raise ValueError(f"{fn}: invalid Lean identifier {name!r}")
        if (not claim["expectedModule"].startswith("Requirements.") or
            not claim["proofModule"].startswith("Equal.") or
            any(name.split(".")[0] not in LOCAL_ROOTS for name in claim.get("supportModules", []))):
            raise ValueError(f"{fn}: expected, candidate, and supporting module roots overlap")
        alignment = claim.get("entryAlignment", 1)
        if type(alignment) is not int or alignment <= 0 or alignment & (alignment - 1):
            raise ValueError(f"{fn}: expected a power-of-two entry alignment")
        if "executableExtent" in claim and (type(claim["executableExtent"]) is not int or claim["executableExtent"] <= 0):
            raise ValueError(f"{fn}: invalid executable extent")
        if "macosSymbol" in claim and ("macos" not in claim_systems(claim) or claim["macosSymbol"] != f"_{fn}"):
            raise ValueError(f"{fn}: invalid exported Mach-O symbol")
        data_names = set()
        data_sites = set()
        namespace = claim["requirements"].rsplit(".", 1)[0]
        for binding in claim.get("localData", []):
            name, site, view = binding["name"], binding["site"], binding["view"]
            if (not re.fullmatch(r"[a-z][a-z0-9_]*", name) or name in data_names or
                type(site) is not int or site < 0 or site % call_alignment or site in data_sites or
                not IDENTIFIER.fullmatch(view) or view.rsplit(".", 1)[0] != namespace):
                raise ValueError(f"{fn}: invalid or duplicate local data binding")
            data_names.add(name)
            data_sites.add(site)
    return claims


def proof_order(claims):
    """Require registered callee proofs and order them before their callers."""
    by_key = {claim_key(claim): claim for claim in claims}
    ordered = {}
    active = set()

    def visit(key):
        if key in active:
            raise ValueError(f"circular equal dependency for {key[1]}.{key[0]}")
        if key in ordered:
            return ordered[key][1]
        if key not in by_key:
            raise ValueError(f"no registered equal proof for {key[1]}.{key[0]}")
        claim = by_key[key]
        active.add(key)
        dependencies = set()
        for call in claim.get("localCalls", []):
            callee = callee_key(claim, call["function"])
            dependencies.update(visit(callee))
            dependencies.add(callee)
        for support, module in load_only_proofs(claim).items():
            if support not in by_key or by_key[support]["proofModule"] != module:
                raise ValueError(f"missing exact registered load-only proof {module}")
            dependencies.update(visit(support))
            dependencies.add(support)
        ordered[key] = claim, dependencies
        active.remove(key)
        return dependencies

    for key in by_key:
        visit(key)
    return [(claim, [by_key[key] for key in sorted(deps)]) for claim, deps in ordered.values()]


IDENTITY_SCOPES = {"id-verify": "arm64", "id-verify-x86_64": "x86_64", "id-verify-riscv64": "riscv64"}
ENR_SCOPES = {"enr-decode": "arm64", "enr-decode-x86_64": "x86_64",
              "enr-decode-riscv64": "riscv64"}
ENCODE_SCOPES = {f"packet-encode-{isa}": isa for isa in TARGETS}
EQUAL_SCOPES = ("arm64", "x86_64", "riscv64", *IDENTITY_SCOPES, *ENR_SCOPES, *ENCODE_SCOPES)


def packet_encoder(claim):
    return claim["function"] == "discv5_packet_encode"


def encoder_caller(claim):
    return claim["function"] in {"discv5_send_message", "discv5_reply", "discv5_on_talkreq",
                                 "discv5_on_ping", "discv5_nodes_send", "discv5_nodes_pack",
                                 "discv5_request_start", "discv5_requests_resend", "discv5_lookup_advance",
                                 "discv5_lookup_start", "discv5_request_end", "discv5_on_findnode",
                                 "discv5_on_pong", "discv5_on_nodes", "discv5_timers", "discv5_handle_message",
                                 "discv5_on_message_packet", "discv5_on_handshake"}


def enr_caller(claim):
    return claim["function"] in ("discv5_on_add_node", "discv5_nodes_record")


def identity_caller(claim):
    return enr_caller(claim) or claim["function"] in ("discv5_record_change", "discv5_on_whoareyou", "discv5_on_datagram", "discv5_step")


def owned_claims(claims, scope):
    if scope == "all":
        return claims
    if scope in ENCODE_SCOPES:
        return [claim for claim in claims if claim["isa"] == ENCODE_SCOPES[scope]
                and (packet_encoder(claim) or encoder_caller(claim)) and claim["function"] not in
                ("discv5_on_nodes", "discv5_handle_message", "discv5_on_message_packet", "discv5_on_handshake")]
    if scope in ENR_SCOPES:
        return [claim for claim in claims if claim["isa"] == ENR_SCOPES[scope]
                and (claim["function"] in ("discv5_enr_decode", "discv5_on_nodes", "discv5_handle_message", "discv5_on_message_packet", "discv5_on_handshake") or enr_caller(claim))]
    if scope in IDENTITY_SCOPES:
        return [claim for claim in claims if claim["function"] in ("discv5_id_verify", "discv5_id_sign", "discv5_record_build", "discv5_record_change", "discv5_init", "discv5_on_whoareyou", "discv5_on_datagram", "discv5_step", "discv5_derive_keys")
                and claim["isa"] == IDENTITY_SCOPES[scope]]
    if scope not in EQUAL_SCOPES:
        raise ValueError(f"unknown equal scope {scope}")
    return [claim for claim in claims if claim["isa"] == scope and claim["function"] not in ("discv5_id_verify", "discv5_id_sign", "discv5_record_build", "discv5_record_change", "discv5_init", "discv5_on_whoareyou", "discv5_on_datagram", "discv5_step", "discv5_derive_keys")
            and claim["function"] != "discv5_enr_decode" and not enr_caller(claim)
            and not packet_encoder(claim) and not encoder_caller(claim)]


def scoped_claims(claims, scope):
    """Check all owned claims and their complete dependency closure."""
    own = {claim_key(claim) for claim in owned_claims(claims, scope)}
    required = set(own)
    for claim, dependencies in proof_order(claims):
        if claim_key(claim) in own:
            required.update(claim_key(child) for child in dependencies)
    return [claim for claim in claims if claim_key(claim) in required]


def function_section(contents, name):
    match = re.search(rf"^## Function `{re.escape(name)}`\n(.*?)(?=^## |\Z)", contents, re.M | re.S)
    if not match:
        raise ValueError(f"reference document has no contract for {name}")
    return match[1]


def contract_text(text, *, reviewed=False):
    """Include shared type, layout, spec and OS sections. Exempt only generated tick values."""
    before, marker, results = text.partition("\n## Results\n")
    table, end, after = results.partition("\n## ")
    if reviewed:
        # Older wire tables placed copies of the Proofs links in the equal column.
        # Permit the generator to remove those copies, never new requirements.
        table = re.sub(r"(?<=\| )\[Requirements\]\(\.\./\.\./lean/Requirements/\w+\.lean\)(?= \|$)",
                       lambda m: "" if m[0].split("]", 1)[1] in before else m[0], table, flags=re.M)
    rows = re.compile(r"^\| (x86-64|ARM64|RISC-V) \|(?: (?:✅)? \|){4}$", re.M)
    return before + marker + rows.sub(lambda match: match[0].replace("✅", ""), table) + end + after


def reviewed_documents(args):
    def read(repo, rev, path):
        return git(repo, "show", f"{rev}:{path}").decode()

    def standard(repo, rev):
        header = read(repo, rev, "README.md")
        pins = re.findall(r"^Standard: .*?/asm-standard/blob/([0-9a-f]{40})/ARCHITECTURE\.md\)$", header, re.M)
        if len(pins) != 1:
            raise ValueError("missing or ambiguous assembly standard pin")
        return pins[0]

    if standard(args.trusted, args.revision) != standard(args.candidate, args.commit):
        raise ValueError("assembly standard differs from the reviewed revision")
    paths = git(args.trusted, "ls-tree", "-r", "--name-only", args.revision, "--", "docs/reference").decode()
    reviewed = {}
    for path in paths.splitlines():
        if path.endswith(".md"):
            pinned = read(args.trusted, args.revision, path)
            current = read(args.candidate, args.commit, path)
            if pinned != current and contract_text(pinned, reviewed=True) != contract_text(current):
                raise ValueError(f"{path}: changed specification, layout or function requirements")
            reviewed[path] = pinned
    return reviewed


def check_context(args, claims):
    for repo, commit in ((args.candidate, args.commit), (args.trusted, args.revision)):
        if not HASH.fullmatch(commit) or git(repo, "rev-parse", "HEAD").decode().strip() != commit:
            raise ValueError(f"{repo}: expected the full recorded revision")
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise ValueError("the expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / "tests/runner/check_equal.py":
        raise ValueError("run the verifier from the independently pinned checkout")
    if git(args.trusted, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("the expected source checkout must be clean")
    fixed = [WORKFLOW, REGISTRY, ".gitmodules", "lean/Imports", "lean/Models/SailPlatform", "lakefile.toml",
             "lake-manifest.json", "lean-toolchain", "platform", "tests/runner/macos.sh",
             "include", "docs/models", "tests/runner/heatmap.py", "tests/runner/panels.py",
             "tests/runner/check_ethlib.py",
             "tests/runner/check_enr_decode_arm64_image.py", "tests/runner/check_enr_decode_x86_image.py",
             "tests/runner/check_enr_decode_riscv64_image.py", "tests/runner/check_handle_message_images.py",
             "lean/ImportedProofs/Discv5RLPDecode/validation/loader.py",
             "tests/runner/check_imported_equal.py", "tests/runner/check_hash_import.py",
             "tests/runner/check_id_verify_arm64.py", "tests/runner/check_id_verify_nonarm.py",
             "tests/runner/build_ethlib_identity_provider.py", "tests/runner/lean/CheckIdentityProvider.lean",
             "tests/runner/check_secp256k1_verify_native.py", "tests/runner/check_derive_keys.py",
             ":(glob)lean/ImportedProofs/Secp256k1*/check_native.py",
             "lean/ImportedProofs/Discv5HKDFExtract/check-linked.py",
             ":(glob)lean/Proofs/Discv5DeriveKeys*.lean",
             "tests/runner/check_step_stack.py", "tests/runner/check_signing_images.py", "tests/runner/lean/SigningImages.lean",
             "lean/Models/Discv5IDSign.lean", "lean/Models/Discv5IDSignArchive.lean",
             "lean/Models/Discv5RecordBuild.lean", "lean/Models/Discv5RecordChange.lean", "lean/Models/Discv5Init.lean",
             "lean/Models/Discv5OnWhoareyouImage.lean", "lean/Models/Discv5OnDatagramImage.lean",
             "lean/Models/Discv5StepImage.lean", "lean/Reference/Discv5OnWhoareyou.lean",
             "lean/Reference/Discv5OnDatagram.lean", "lean/Reference/Discv5StepEvents.lean",
             "lean/Reference/Discv5StepValidation.lean", "lean/Proofs/Discv5StepCapacity.lean",
             "lean/Reference/Discv5StepDispatch.lean", "lean/Reference/Discv5StepCommit.lean",
             "tests/runner/lean/StepVectors.lean",
             "tests/runner/step_vectors.c", "tests/runner/run_step_linux_vectors.py",
             "tests/runner/lean/DatagramVectors.lean",
             "tests/runner/datagram_vectors.c", "tests/runner/run_datagram_linux_vectors.py",
             "tests/runner/lean/WhoareyouVectors.lean", "tests/runner/whoareyou_vectors.c",
             "tests/runner/run_whoareyou_linux_vectors.py",
             "lean/Models/Discv5OnWhoareyou.lean", ":(glob)lean/Proofs/Discv5OnWhoareyou*Draw.lean",
             "lean/Reference/Discv5IDSign.lean", "lean/ImportedProofs/Secp256k1Sign",
             "lean/ImportedProofs/Secp256k1PublicKey", "lean/ImportedProofs/Secp256k1PointAffine",
             "lean/ImportedProofs/Secp256k1Decompress", "lean/ImportedProofs/Discv5ReseedARM64",
             "lean/Reference/Discv5RecordBuild.lean", "lean/Reference/Discv5RecordChange.lean",
             "lean/Reference/Discv5Init.lean",
             "lean/Proofs/Discv5RecordBuild.lean",
             "tests/runner/check_message_decrypt_arm64.py", "tests/runner/check_message_decrypt_x86.py",
             "tests/runner/check_send_whoareyou_arm64_images.py", "tests/runner/check_send_whoareyou_x86_images.py",
             "tests/runner/lean/CheckCtrOrdinaryCallees.lean",
             "tests/runner/check_packet_encode_images.py", "tests/runner/check_packet_decode_arm64_images.py",
             "tests/runner/check_packet_decode_x86_images.py", "tests/runner/check_packet_decode_riscv64_images.py",
             "tests/runner/check_message_decrypt_riscv64.py",
             "tests/runner/check_send_whoareyou_riscv64_images.py",
             "tests/runner/check_reseed_x86_equal.py", "tests/runner/check_hash_x86_equal.py",
             "tests/runner/check_reseed_riscv64_equal.py", "tests/runner/check_hash_riscv64_equal.py",
             "tests/runner/lean/CheckImportedOverlay.lean",
             "tests/runner/lean/CheckEqual.lean", "tests/runner/lean/ReplayEqual.lean",
             "tests/runner/lean/IDVerifyVectors.lean", ":(glob)lean/Proofs/Discv5IDVerify*.lean",
             "tests/runner/check_equal.py", "tests/runner/check_equal_images.py",
             "tests/runner/merge_equal_receipts.py", "tests/runner/test_reporting.py",
             "tests/runner/check_byte_helper_images.py", "tests/runner/tick_tables.py"]
    subprocess.run(["git", "-C", str(args.candidate), "diff", "--quiet",
                    args.revision, args.commit, "--", *fixed], check=True)
    subprocess.run([sys.executable, "-I", str(args.trusted / "tests/runner/check_ethlib.py")], check=True)
    if (args.trusted / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("unexpected pinned Lean toolchain")
    documents = reviewed_documents(args)
    for claim in claims:
        fn = claim["function"]
        doc = "docs/reference/" + claim["document"]
        pinned = function_section(documents[doc], fn)
        headings = ("Caller must", "Function does", "Function never", "Proofs")
        proof_link = f"(../../lean/{module_path(claim['expectedModule'])})"
        if (not re.search(r"^- Role: L[0-3]\.$", pinned, re.M)
            or not all(f"### {heading}\n" in pinned for heading in headings)
            or proof_link not in pinned):
            raise ValueError(f"{fn}: the documented requirements must match the reviewed statement")


def docker(image, directory, mounts, *, stack_bytes=None):
    command = ["docker", "run", "--rm", "--network", "none", "--read-only", "--tmpfs", "/tmp:mode=1777",
               "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--workdir", str(directory)]
    if stack_bytes is not None:
        command += ["--ulimit", f"stack={stack_bytes}:{stack_bytes}"]
    for path, mode in mounts:
        command += ["-v", f"{path}:{path}:{mode}"]
    return command + [image]


def build_expected(trusted, claims):
    has_imported_calls = any(imported_call(claim) for claim in claims)
    has_hash = any(imported_call(claim) == IMPORTED["HASH_ARM64"] for claim in claims)
    has_x86_hash = any(imported_call(claim) in (IMPORTED["HASH_X86"], IMPORTED["RANDOM_X86"])
                       for claim in claims)
    has_riscv = any(IMPORTED["riscv_import"](imported_call(claim)) for claim in claims)
    imported_claims = [claim for claim in claims if imported_call(claim)]
    challenge_isas = {claim["isa"] for claim in claims if challenge_new(claim)}
    send_isas = {claim["isa"] for claim in claims if encoder_caller(claim)}
    handshake_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_handshake"}
    packet_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_message_packet"}
    dispatch_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_handle_message"}
    timer_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_timers"}
    on_nodes_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_nodes"}
    on_pong_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_pong"}
    on_findnode_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_findnode"}
    request_end_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_request_end"}
    lookup_start_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_lookup_start"}
    lookup_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_lookup_advance"}
    request_isas = {claim["isa"] for claim in claims if claim["function"] in
                    {"discv5_request_start", "discv5_requests_resend"}}
    pack_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_nodes_pack"}
    nodes_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_nodes_send"}
    ping_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_ping"}
    talk_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_on_talkreq"}
    reply_isas = {claim["isa"] for claim in claims if claim["function"] == "discv5_reply"}
    callers = [claim for claim in claims if enr_caller(claim)]
    claims = [claim for claim in claims if imported_call(claim) is None
              and not challenge_new(claim) and not identity_caller(claim) and not encoder_caller(claim)]
    targets = {claim["expectedModule"] for claim in claims}
    for encoder in filter(packet_encoder, imported_claims):
        native, _, _ = IMPORTED["encode_plan"](
            trusted, encoder["isa"], message=encoder["isa"] in send_isas, reply=encoder["isa"] in reply_isas,
            talk=encoder["isa"] in talk_isas, ping=encoder["isa"] in ping_isas,
            nodes=encoder["isa"] in nodes_isas, pack=encoder["isa"] in pack_isas,
            requests=encoder["isa"] in request_isas, lookup=encoder["isa"] in lookup_isas,
            lookup_start=encoder["isa"] in lookup_start_isas, request_end=encoder["isa"] in request_end_isas,
            on_findnode=encoder["isa"] in on_findnode_isas, on_pong=encoder["isa"] in on_pong_isas,
            on_nodes=encoder["isa"] in on_nodes_isas, timers=encoder["isa"] in timer_isas,
            dispatch=encoder["isa"] in dispatch_isas, on_packet=encoder["isa"] in packet_isas,
            handshake=encoder["isa"] in handshake_isas)
        targets.update(native)
    for caller in callers:
        # Prepare the native wrapper and its local callees with Lake. Only
        # the joint ENR environment can build the authenticated call proof.
        suffix = TARGETS[caller["isa"]][0]
        if caller["function"] == "discv5_nodes_record":
            # Build the scalar wrapper, access lemmas and ordinary callees
            # before the mixed decoder proof. The joint environment supplies
            # the authenticated ENR result and rechecks NodeAdd provenance.
            targets.update(f"Proofs.{path.stem}" for path in
                           (trusted / "lean/Proofs").glob(f"Discv5NodesRecord{suffix}*.lean"))
            targets.update(f"Proofs.Discv5NodesRecord{part}" for part in
                           ("Fixed", "EmitLoan", "PublicRow", "Return", "Post"))
            targets.update(f"Equal.Discv5{child}{suffix}" for child in
                           ("CandidateFind", "CandidateInsert", "EmitFound", "Action", "Zero",
                            "ByteEqual", "Copy", "LogDistance", "ENREndpoint"))
        root = f"Proofs.Discv5OnAddNode{suffix}"
        targets.update((f"Equal.Discv5NodeAdd{suffix}", "Proofs.Discv5OnAddNodeCapacity",
                        "Proofs.Discv5OnAddNodePublication", "Proofs.Discv5OnAddNodeSnapshot",
                        "Proofs.Discv5OnAddNodeProvenance", root + "Prelude", root + "Return",
                        root + "Run", root + ("NodeArgs" if suffix == "RISCV64" else "NodeLoad")))
    targets.update(name for claim in claims for name in claim.get("supportModules", []))
    parser = trusted / "tests/runner/lean/EqualImports.lean"
    pinned_proofs = [trusted / "lean" / module_path(claim["proofModule"]) for claim in claims]
    imports = subprocess.check_output(["lean", "--run", str(parser), *map(str, pinned_proofs)],
                                      cwd=trusted, text=True).splitlines()
    for name in imports:
        if not IDENTIFIER.fullmatch(name):
            raise ValueError(f"invalid pinned import {name!r}")
        if name.split(".")[0] in PINNED_SOURCE_ROOTS:
            targets.add(name)
    if "arm64" in challenge_isas:
        targets.update(("Equal.Discv5CopyARM64", "Equal.Discv5NodeFindARM64", "Equal.Discv5StoreBEARM64",
                        "Proofs.Discv5CloserARM64", "Proofs.Discv5NodeAddARM64LoanRetire",
                        "Proofs.Discv5NodeAddARM64Ambient", "Proofs.Discv5NodeFindReference"))
    if "riscv64" in challenge_isas:
        targets.update(("Equal.Discv5CopyRISCV64", "Equal.Discv5NodeFindRISCV64", "Equal.Discv5StoreBERISCV64",
                        "Proofs.Discv5ByteEqualRISCV64Fetch", "Proofs.Discv5NodeAddRISCV64PeerRAM",
                        "Proofs.Discv5NodeAddRISCV64PeerRegister", "Proofs.Discv5NodeAddRISCV64ScalarRetirement",
                        "Proofs.Discv5NodeFindRISCV64Run", "Proofs.Discv5SetEndpointRISCV64DataStep",
                        "Proofs.Discv5SetEndpointRISCV64SitePeer", "Proofs.Discv5StoreBEEthLib"))
    if "x86_64" in challenge_isas:
        targets.update(("Equal.Discv5CopyX86_64", "Equal.Discv5NodeFindX86_64", "Equal.Discv5StoreBEX86_64",
                        "Proofs.Discv5NodeAddX86_64Platform", "Proofs.Discv5NodeFindReference",
                        "Proofs.Discv5StoreBEEthLib"))
    if has_imported_calls:
        targets.update(("Proofs.Baseline", "EthLib.Base.Bytes"))
    identity_isas = {c["isa"] for c in imported_claims if IMPORTED["identity_import"](imported_call(c))}
    # Identity checks replay the local record signing reference even when
    # the native ENR decoder is in a separate proof job.
    if identity_isas or any(imported_call(c) in IMPORTED["ENR"].values() for c in imported_claims):
        targets.update(("EthLib.Networking.Enr.Record", "EthLib.Networking.Enr.Address"))
    if identity_isas:
        targets.add("EthLib.Networking.Discv5.Message")
    # The isolated non-ARM verifier also imports the LogDistance reference.
    if identity_isas & {"riscv64", "x86_64"}:
        targets.add("EthLib.Networking.Discv5.Distance")
    # The x86 lift proof imports X86.Effects. Neither Copy nor the two
    # digest providers necessarily builds it from a clean x86lean checkout.
    if "x86_64" in identity_isas:
        targets.add("X86.Effects")
    if has_riscv:
        targets.update((
            "Equal.Discv5CopyRISCV64", "Models.Discv5LoadBERISCV64",
            "Models.Discv5ShellSendRISCV64LinuxImage", "Models.RISCV64LinuxRAM",
            "Models.RISCV64RAMFrame", "Models.RISCV64MetadataFrame",
            "Proofs.Discv5CopyRISCV64Mapped", "Proofs.Discv5StoreBERISCV64Mapped",
            "Proofs.Discv5ENREndpointRISCV64Memory", "Proofs.Discv5ENREndpointRISCV64RAM",
            "Proofs.Discv5StoreBERISCV64RAM", "Proofs.RISCV64LinuxRAM",
        ))
    if any(claim["expectedModule"] == "Requirements.Discv5HashRISCV64" for claim in imported_claims):
        targets.update((
            "Models.Discv5MsgFinishRISCV64", "Proofs.Discv5MsgFinishRISCV64Scalar",
            "Proofs.Discv5BucketRISCV64Adjust", "Proofs.Discv5BucketRISCV64Execute",
            "Proofs.Discv5BucketRISCV64RAM", "Proofs.Discv5BucketRISCV64Restore",
            "Proofs.Discv5BucketRISCV64Spills", "Proofs.Discv5CopyRISCV64RAM",
        ))
    has_arm_gcm = any(imported_call(claim) == IMPORTED["GCM_ARM64"] for claim in imported_claims)
    has_x86_gcm = any(imported_call(claim) == IMPORTED["GCM_X86"] for claim in imported_claims)
    has_rv_gcm = any(imported_call(claim) == IMPORTED["GCM_RISCV64"] for claim in imported_claims)
    if any(imported_call(claim) == IMPORTED["CTR_PACKET_RISCV64"] for claim in imported_claims):
        targets.update(("Equal.Discv5LoadBERISCV64", "Equal.Discv5CopyRISCV64", "EthLib.Base.ByteOrder",
                        "Models.Discv5LogDistanceRISCV64"))
    if any(imported_call(claim) in IMPORTED["RV_CTR"] for claim in imported_claims):
        targets.update(("Equal.Discv5SendPacketRISCV64", "EthLib.Base.ByteOrder",
                        "Proofs.Discv5CandidateInsertRISCV64Start", "Proofs.Discv5NodeAddRISCV64PeerData",
                        "Proofs.Discv5NodeAddRISCV64PeerRegister", "Proofs.Discv5SendPacketRISCV64Grants",
                        "Proofs.Discv5SendPacketRISCV64Run", "Reference.Discv5SendPacket"))
    if has_rv_gcm:
        targets.update(("Proofs.Discv5CopyRISCV64Contract", "Models.Discv5MsgFinishRISCV64",
                        "Proofs.Discv5MsgFinishRISCV64Scalar", "Proofs.Discv5BucketRISCV64Adjust",
                        "Proofs.Discv5BucketRISCV64Execute", "Proofs.Discv5BucketRISCV64RAM",
                        "Proofs.Discv5BucketRISCV64Restore", "Proofs.Discv5BucketRISCV64Spills",
                        "Proofs.Discv5CopyRISCV64RAM"))
    if has_x86_gcm:
        targets.add("Equal.Discv5CopyX86_64")
    if has_hash or has_arm_gcm:
        targets.add("Equal.Discv5CopyARM64")
    if has_arm_gcm or has_x86_gcm or has_rv_gcm:
        targets.update(("Models.Discv5MessageDecryptImage", "Reference.Discv5MessageDecrypt"))
    if any(imported_call(claim) == IMPORTED["CTR_PACKET_ARM64"] for claim in imported_claims):
        targets.update((
            "Equal.Discv5LoadBEARM64", "Models.Discv5PacketDecodeARM64",
            "Models.Discv5MessageDecryptImage", "Reference.Discv5MessageDecrypt",
            "Proofs.Discv5ActionARM64Scalar", "Proofs.Discv5BucketARM64Memory",
            "Proofs.Discv5CopyARM64Memory", "Proofs.Discv5NodeRemoveARM64Step",
        ))
    if any(imported_call(claim) in (IMPORTED["CTR_ARM64"], IMPORTED["CTR_PACKET_ARM64"]) for claim in imported_claims):
        targets.update(("Equal.Discv5CopyARM64", "Equal.Discv5SendPacketARM64",
                        "Proofs.Discv5SessionPutARM64CopyEntryTransfer"))
    if any(imported_call(claim) in (IMPORTED["CTR_X86"], IMPORTED["CTR_PACKET_X86"]) for claim in imported_claims):
        targets.update(("Equal.Discv5CopyX86_64", "Equal.Discv5SendPacketX86_64",
                        "EthLib.Cryptography.Hash.Keccak"))
    if any(imported_call(claim) == IMPORTED["CTR_PACKET_X86"] for claim in imported_claims):
        targets.update(("Equal.Discv5LoadBEX86_64", "Proofs.Discv5BucketX86_64Memory"))
    if has_x86_hash:
        targets.add("Proofs.Discv5CopyX86_64")
    subprocess.run(["lake", "build", *(f"+{name}:olean" for name in sorted(targets))],
                   cwd=trusted, check=True)
    return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=trusted, text=True).strip()


def check_pinned_dependencies(args, output, allowed_proofs, imported_sources=()):
    paths = []
    for line in output.splitlines():
        if line.startswith("DEPENDENCY "):
            name = line.removeprefix("DEPENDENCY ")
            root = name.split(".")[0]
            if root == "Equal" and name not in allowed_proofs:
                raise ValueError(f"proof imported an unregistered equal module: {name}")
            if root in IMPORTED["RLP_ROOTS"]:
                if (not allowed_proofs.intersection({"Equal.Discv5ENRDecodeARM64", "Equal.Discv5ENRDecodeX86_64",
                                                     "Equal.Discv5ENRDecodeRISCV64"})
                    or not IDENTIFIER.fullmatch(name)
                    or not IMPORTED["rlp_source"](args.trusted, name).is_file()):
                    raise ValueError(f"unexpected RLP dependency {name}")
            if root in PINNED_SOURCE_ROOTS:
                if not IDENTIFIER.fullmatch(name):
                    raise ValueError(f"invalid Lean dependency {name!r}")
                path = PINNED_SOURCE_ROOTS[root] / module_path(name)
                new_keccak = (len(imported_sources) == 2 or "Equal.Discv5HashRISCV64" in allowed_proofs
                              or "Equal.Discv5SendMessageX86_64" in allowed_proofs)
                if root == "EthLibIdentity":
                    upstream = name.replace("EthLibIdentity.", "EthLib.", 1)
                    identity_path = PINNED_SOURCE_ROOTS[root] / module_path(upstream)
                    if not (args.trusted / identity_path).is_file():
                        raise ValueError(f"missing reviewed Identity source for {name}")
                    paths.extend((str(identity_path), "lean/Imports/ethlib-identity.lock.json",
                                  "tests/runner/build_ethlib_identity_provider.py"))
                elif root == "EthLibRouting":
                    if (name != "EthLibRouting.Cryptography.Hash.Keccak"
                        or not allowed_proofs.intersection({"Equal.Discv5PacketEncodeX86_64",
                                                            "Equal.Discv5SendMessageX86_64"})):
                        raise ValueError(f"unexpected ordinary routing provider {name}")
                    paths.extend(("lean/Imports/ethlib/EthLib/Cryptography/Hash/Keccak.lean",
                                  "lean/Imports/ethlib.lock.json", "tests/runner/check_imported_equal.py",
                                  "lean/Reference/Discv5ENRDecodeEthLib.lean",
                                  "lean/Reference/Discv5NodeAddProvenance.lean"))
                elif root == "EthLibPacket":
                    packet_path = PINNED_SOURCE_ROOTS[root] / module_path(name.replace("EthLibPacket.", "EthLib.", 1))
                    if not (args.trusted / packet_path).is_file():
                        raise ValueError(f"missing reviewed Packet source for {name}")
                    paths.extend((str(packet_path), "lean/Imports/ethlib-packet.lock.json",
                                  "tests/runner/build_ethlib_packet_provider.py",
                                  "tests/runner/lean/CheckEthLibPacketProvider.lean"))
                elif (allowed_proofs & {"Equal.Discv5SendWhoareyouARM64", "Equal.Discv5SendWhoareyouX86_64",
                                        "Equal.Discv5PacketDecodeARM64", "Equal.Discv5PacketDecodeX86_64",
                                        "Equal.Discv5PacketEncodeARM64", "Equal.Discv5PacketEncodeX86_64",
                                        "Equal.Discv5PacketEncodeRISCV64"} and
                      name in {"EthLib.Base.ByteOrder", "EthLib.Base.Bytes"}):
                    provider = imported_sources[-1]
                    if not (provider / path).is_file() or not git(provider, "ls-tree", "HEAD", "--", str(path)):
                        raise ValueError(f"missing native CTR byte helper source for {name}")
                elif new_keccak and name == IMPORTED["KECCAK_REFERENCE_MODULE"]:
                    provider = imported_sources[-1]
                    if not (provider / path).is_file() or not git(provider, "ls-tree", "HEAD", "--", str(path)):
                        raise ValueError(f"missing pinned Keccak declaration provider for {name}")
                elif (args.trusted / path).is_file():
                    paths.append(str(path))
                else:
                    imported_paths = (
                        (path, Path("lean/Imports/ethlib-sha512") / module_path(name),
                         Path("lean/Reference/ethlib429") / module_path(name))
                        if root == "EthLib" else (path,)
                    )
                    if not any((source / candidate).is_file() and git(source, "ls-tree", "HEAD", "--", str(candidate))
                               for source in imported_sources for candidate in imported_paths):
                        raise ValueError(f"missing exact reviewed source for {name}")
    if not paths:
        raise ValueError("expected a Lean source dependency closure")
    subprocess.run(["git", "-C", str(args.candidate), "diff", "--quiet",
                    args.revision, args.commit, "--", *paths], check=True)


def theorem_name(claim):
    namespace = TARGETS[claim["isa"]][0]
    if "os" in claim:
        namespace += "." + PLATFORM_NAMESPACES[claim["os"]]
    return f"{namespace}.{claim['function']}.equal"


def check_theorem(args, claim, image, lean, lean_path, scratch, audits, dependencies, imported_sources=()):
    proof_module, expected_module = claim["proofModule"], claim["expectedModule"]
    theorem = theorem_name(claim)
    dependency_paths = sorted({audits[item["proofModule"]] for item in dependencies})
    pinned_mounts = ((args.trusted, "ro"), (lean.parent.parent, "ro"))
    callee_dir = scratch / "callees"
    if dependency_paths:
        callee_dir.mkdir(parents=True)
        for path in dependency_paths:
            shutil.copytree(path, callee_dir, dirs_exist_ok=True, copy_function=IMPORTED["link_or_copy"])
    audit_dir = audits.get(proof_module)
    if audit_dir is None:
        compile_dir = scratch / "compile"
        audit_dir = scratch / "audit"
        source = compile_dir / module_path(proof_module)
        source.parent.mkdir(parents=True)
        source.write_bytes(git(args.candidate, "show", f"{args.commit}:lean/{module_path(proof_module)}"))
        output = source.with_suffix(".olean")
        mounts = (*pinned_mounts, (compile_dir, "rw"))
        compile_path = lean_path
        if dependency_paths:
            mounts += ((callee_dir, "ro"),)
            compile_path = f"{callee_dir}:{lean_path}"
        command = docker(image, compile_dir, mounts, stack_bytes=REPLAY_STACK_BYTES)
        subprocess.run(command + ["env", "LEAN_NUM_THREADS=1", f"LEAN_PATH={compile_path}", str(lean), "-DwarningAsError=true", STACK,
                                  "-R", str(compile_dir), "-o", str(output), str(source)], check=True)
        replay = audit_dir / module_path(proof_module, ".olean")
        replay.parent.mkdir(parents=True)
        for suffix in ("", ".server", ".private"):
            artifact = output.with_name(output.name + suffix)
            if suffix and not artifact.exists():
                continue
            if artifact.resolve() != artifact or not artifact.is_file():
                raise ValueError(f"missing or redirected Lean object {artifact}")
            shutil.copyfile(artifact, replay.with_name(replay.name + suffix))
    audit_view = audit_dir
    if dependency_paths:
        # Lean resolves the top-level module directory in a single search root.
        audit_view = scratch / "audit-with-callees"
        shutil.copytree(callee_dir, audit_view, copy_function=IMPORTED["link_or_copy"])
        shutil.copytree(audit_dir, audit_view, dirs_exist_ok=True, copy_function=IMPORTED["link_or_copy"])
    command = docker(image, audit_view, (*pinned_mounts, (audit_view, "ro")), stack_bytes=REPLAY_STACK_BYTES)
    command += ["env", "LEAN_NUM_THREADS=1", f"LEAN_PATH={audit_view}:{lean_path}", f"PATH={lean.parent}:/usr/bin:/bin"]
    checker = args.trusted / "tests/runner/lean/CheckEqual.lean"
    direct = {callee_key(claim, call["function"]) for call in claim.get("localCalls", [])}
    callee_theorems = sorted(theorem_name(child) for child in dependencies if claim_key(child) in direct)
    load_only = sorted(load_only_proofs(claim).values())
    if load_only:
        subprocess.run(["git", "-C", str(args.candidate), "diff", "--quiet", args.revision,
                        args.commit, "--", *(f"lean/{module_path(module)}" for module in load_only)], check=True)
    if challenge_new(claim) and claim["isa"] == "riscv64":
        callee_theorems.append("Discv5.ChallengeNew.packet_agrees")
    if spec := imported_call(claim):
        if spec == IMPORTED["CTR_PACKET_RISCV64"]:
            callee_theorems.extend(("Crypto.AES128CTR.RISCV64.wrapper_success_access_of_regions",
                                    "Crypto.AES128CTR.RISCV64.wrapper_success_of_regions",
                                    "Discv5.PacketDecode.unmasked_agrees"))
        if spec == IMPORTED["CTR_RISCV64"]:
            callee_theorems.extend(("Crypto.AES128CTR.RISCV64.wrapper_success_access_of_regions",
                                    "Crypto.AES128CTR.RISCV64.wrapper_success_replay_of_regions"))
        callee_theorems.extend(leaf["theorem"] for leaf in IMPORTED["import_leaves"](spec))
        for leaf in IMPORTED["import_leaves"](spec):
            callee_theorems.extend(leaf[key] for key in ("referenceTheorem", "publicTheorem") if key in leaf)
    output = subprocess.check_output(command + [str(lean), STACK, "--run", str(checker), proof_module,
                                               expected_module, theorem, claim["requirements"],
                                               *callee_theorems, *(f"!{module}" for module in load_only)], text=True)
    check_pinned_dependencies(args, output, {proof_module, *(item["proofModule"] for item in dependencies)}, imported_sources)
    print(next(line for line in output.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
    return audit_dir


def replay_target(args, claims, image, lean, lean_path, audits, work, ordered, supporting=()):
    # Compilation saw only pinned definitions and already audited callee proofs.
    # The replay checks the union of the named proofs and their transitive declarations.
    for isa in TARGETS:
        target_claims = sorted((claim for claim in claims if claim["isa"] == isa),
                               key=lambda claim: claim["proofModule"])
        if not target_claims:
            continue
        directory = work / f"replay-{isa}"
        directory.mkdir()
        members = {claim["proofModule"] for claim in target_claims}
        support = {child["proofModule"] for claim, dependencies in ordered
                   if claim["proofModule"] in members for child in dependencies}
        for module in sorted(members | support):
            shutil.copytree(audits[module], directory, dirs_exist_ok=True, copy_function=IMPORTED["link_or_copy"])
        # Deep terms in macOS Receive and identity proofs need room on the
        # kernel process stack independently of Lean's worker stack.
        command = docker(image, directory, ((args.trusted, "ro"), (lean.parent.parent, "ro"),
                                            (directory, "ro")),
                         stack_bytes=REPLAY_STACK_BYTES)
        checker = args.trusted / "tests/runner/lean/ReplayEqual.lean"
        # The checker invokes Lean to resolve the pinned toolchain's sysroot.
        targets = [part for claim in target_claims for part in (claim["proofModule"], theorem_name(claim))]
        # Replay the signing bridge and the shared record and identity reference roots.
        if "Reference.Discv5IDSign" in supporting:
            targets.extend(("ImportedProofs.Secp256k1Sign.Changes", "Discv5.RecordBuild.built",
                            "ImportedProofs.Secp256k1Sign.Selection",
                            "Discv5.Imported.Secp256k1Sign.initial_contents"))
            targets.extend(("Reference.Discv5Init", "Discv5.Init.failure"))
            for part, theorems in INIT_SHARED.items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}", f"Discv5.Init.{theorem}"))
            for part, theorems in INIT_CALLS[isa].items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}{isa.upper()}",
                                    f"Discv5.Init.{isa.upper()}.{theorem}"))
            for part, theorems in RECORD_SHARED.items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}", f"Discv5.RecordBuild.{theorem}"))
            for part, theorems in RECORD_CALLS[isa].items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}{isa.upper()}",
                                    f"Discv5.RecordBuild.{isa.upper()}.{theorem}"))
            for part, theorems in CHANGE_CALLS[isa].items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}{isa.upper()}",
                                    f"Discv5.RecordChange.{isa.upper()}.{theorem}"))
            for part, theorems in SIGNING_CALLS[isa].items():
                for theorem in theorems:
                    targets.extend((f"ImportedProofs.Secp256k1Sign.{part}{isa.upper()}",
                                    f"Discv5.IDSign.{isa.upper()}.{theorem}"))
            draw = f"Proofs.Discv5OnWhoareyou{isa.upper()}Draw"
            targets.extend(("ImportedProofs.Secp256k1Sign.WhoEmptySpace", "Discv5.OnWhoareyou.Empty.conditions"))
            targets.extend((f"ImportedProofs.Secp256k1Sign.WhoEmptyInvocation{isa.upper()}",
                            f"Discv5.OnWhoareyou.{isa.upper()}.Example.witness"))
            targets.extend((f"ImportedProofs.Secp256k1Sign.DatagramEmptyInvocation{isa.upper()}",
                            f"Discv5.OnDatagram.{isa.upper()}.Example.witness"))
            targets.extend((f"Equal.Discv5Step{isa.upper()}",
                            f"Discv5.Step.{isa.upper()}.Example.paired_witness"))
            for theorem in ("decoded", "effect", "one_draw"):
                targets.extend((draw, f"Discv5.OnWhoareyou.{isa.upper()}.{theorem}"))
            if isa == "riscv64":
                for part, names in (
                    ("Access", ("Entry.code_within", "CallableEntry.in_view")),
                    ("Bounds", ("image_address", "image_fits", "code_within", "fetch_inside")),
                    ("Certificates", ("user_certificates",)),
                    ("Entry", ("CallableEntry.scalar", "Entry.saved_clear", "Entry.saved_outside", "CallableEntry.enter")),
                    ("Family", ("images_loaded", "embed_main", "embed_lift", "embed_multiply", "embed_affine")),
                    ("Geometry", ("Entry.space", "Entry.window", "Entry.clear", "Entry.frame_window", "Entry.frame_inside", "Entry.initial", "Entry.launch", "Entry.liftStack", "Entry.liftOutput")),
                    ("Grants", ("Entry.read_digest", "Entry.grants")),
                    ("Lift", ("CallableEntry.lift_entry",)),
                    ("Native", ("Entry.fetch_inside", "replay_in_user_mode")),
                    ("Permissions", ("Entry.lift_mem", "Entry.read", "Entry.write", "Entry.stack_slice", "Entry.image_slice", "Entry.code_valid", "Entry.exec", "Entry.loaded_lift", "Entry.image_saved")),
                    ("Point", ("CallableEntry.point",)),
                    ("PointAccess", ("Entry.native", "Entry.pool_read", "Entry.retained", "Entry.code", "Entry.padded_clear", "Entry.code_clear", "Entry.mul_geometry", "CallableEntry.exec")),
                    ("Replay", ("embed_field", "scalarPath", "scalarRun", "pointPath", "calculation", "computation", "decision", "verifyPath")),
                    ("Result", ("Bytes.value_eq", "CallableEntry.invocation", "CurveConstants.in_view", "SamePublic.in_view", "CallableEntry.publish", "SamePublic.serial")),
                    ("Serial", ("CallableEntry.serial_owned", "CallableEntry.peer_result")),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5IDVerifyRISCV64Supplier{part}",
                                        f"Discv5.IDVerify.Supplier.RISCV64.{name}"))
                targets.extend((draw, "Discv5.OnWhoareyou.RISCV64.projected",
                                "ImportedProofs.Secp256k1Sign.LoanSail",
                                "Discv5.IDSign.RISCV64.Loan.sail",
                                "ImportedProofs.Secp256k1Sign.LinuxRetire",
                                "Discv5.IDSign.RISCV64.Linux.retire_signer",
                                "ImportedProofs.Secp256k1Sign.LinuxMacRun",
                                "Discv5.IDSign.RISCV64.Linux.retire_mac"))
                for part, theorems in (
                    ("Unique", ("Checked.decode_at", "Checked.fetch_unique", "Checked.unique")),
                    ("Curve", ("multiply", "affine", "lift_x")),
                    ("Field", ("field_checked", "field_schedule")),
                    ("Consumers", ("ecdh", "public_key", "decompress", "verify")),
                    ("Text", ("Live.after",)),
                    ("Trace", ("Trace.path", "Trace.length", "Live.field_loaded")),
                    ("Transfer", ("retire",)),
                    ("Pair", ("Context.retired", "launch_linux_pair")),
                ):
                    for theorem in theorems:
                        targets.extend((f"ImportedProofs.Secp256k1Sign.Linux{part}",
                                        f"Discv5.IDSign.RISCV64.Linux.{theorem}"))
                for part, ns, names in (
                    ("SupplierSerial", "Supplier.RISCV64", ("Nested.serial", "Returned.agrees")),
                    ("SupplierPlacement", "Supplier.RISCV64", ("routineBound_of_valid",)),
                    ("SupplierFirst", "Supplier.RISCV64", ("Boundary.done", "paired_returns")),
                    ("SupplierAdmission", "RISCV64", ("AtECDH.boundary", "AtECDH.initial")),
                    ("SupplierLift", "RISCV64", ("AtECDH.lift", "AtECDH.nested")),
                    ("Admission", "RISCV64", ("ECDHCall.platform", "Entered.call")),
                    ("KeyRun", "RISCV64", ("key_run",)),
                    ("Public", "RISCV64", ("Sequence.publicECDH",)),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5DeriveKeysRISCV64{part}",
                                        f"Discv5.DeriveKeys.{ns}.{name}"))
            if isa != "arm64":
                targets.extend((f"ImportedProofs.Secp256k1Sign.Return{isa.upper()}",
                                f"Discv5.IDSign.{isa.upper()}.exit_ops"))
            if isa == "arm64":
                for part, names in (
                    ("Access", ("stack_window", "Access.projected", "child_access", "prepared_access")),
                    ("Borrow", ("Loan.schedule", "scheduled_pair")),
                    ("Fetch", ("linked_fetch", "fetch", "native", "Native.first", "native_pair")),
                    ("Geometry", ("geometry", "frame_window", "Access.initial", "Access.frame_in", "Access.work_in")),
                    ("Grants", ("Literals.transfer", "Access.clear", "Access.digest", "framed_reads", "Access.grants")),
                    ("Linked", ("flatten", "linked")),
                    ("Loaded", ("image_held", "Loaded.projected", "prepared_loaded")),
                    ("Pair", ("prepared_inputs", "project_registers", "Prepared.data", "Prepared.regs", "Prepared.loan", "Prepared.pair")),
                    ("Region", ("table_inside", "text_inside")),
                    ("Scope", ("caller_borrow", "projected_scope", "projected_loan")),
                    ("Site", ("prepared_site", "Site.invocation")),
                    ("Spills", ("Geometry.spills_clear", "Geometry.spills_out", "Access.writable", "Access.invocation")),
                    ("Frame", ("Site.text_valid", "Site.text_apart", "Site.code_clear", "Site.framed_code", "Site.pool_apart", "Site.pool_kept", "Site.pool_read", "Site.pool_clear", "Site.stack_access", "Site.lift_memory")),
                    ("LiftTable", ("LiftTable.transfer", "lift_modulus", "lift_seven", "lift_power", "lift_power_text", "lift_mul_text", "Site.lift_stack", "Site.lift_output", "Site.lift_input")),
                    ("Lift", ("Site.lift",)),
                    ("Mapping", ("instruction_mapping", "serial_mapping", "cell_of_mapping")),
                    ("Serial", ("serial_permission", "Serial.outside", "actual_serial")),
                    ("First", ("Site.text_extent", "Site.boundary", "Serial.unique", "serial_pair")),
                    ("Points", ("product_table", "affine_table", "affine_power", "affine_power_text", "affine_mul_text", "Site.multiply", "Site.affine", "Site.points")),
                    ("Scalar", ("order_window", "exponent_window", "Site.scalar", "Site.ready", "at_call", "materialized")),
                    ("Table", ("Table.transfer", "Site.window", "Table.projected")),
                    ("Platform", ("serial_platform", "liftScalarSchedule", "ScalarSchedule.preservesFPCR")),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5IDVerifyARM64Supplier{part}",
                                        f"Discv5.IDVerify.Supplier.ARM64.{name}"))
                targets.extend(("Proofs.Discv5IDVerifyARM64VerifyCall",
                                "Discv5.IDVerify.ARM64.prepareVerify"))
                targets.extend(("Proofs.Discv5IDVerifyARM64Input",
                                "Discv5.IDVerify.Supplier.ARM64.Serial.frame"))
                targets.extend(("Proofs.Discv5IDVerifyARM64Verify",
                                "Discv5.IDVerify.ARM64.verify_serial"))
                targets.extend(("Proofs.Discv5IDVerifyARM64VerifyAccess",
                                "Discv5.IDVerify.ARM64.verifier_access"))
                targets.extend(("Proofs.Discv5IDVerifyARM64VerifyAccess",
                                "Discv5.IDVerify.ARM64.verifier_public"))
                targets.extend(("Proofs.Discv5IDVerifyARM64VerifySetup",
                                "Discv5.IDVerify.ARM64.VerifyLinked.loader"))
                targets.extend(("Proofs.Discv5IDVerifyARM64Complete",
                                "Discv5.IDVerify.ARM64.runVerify"))
                for part, names in (
                    ("Serial", ("Nested.serial", "Returned.agrees")),
                    ("First", ("Boundary.first", "Boundary.unique", "paired_returns")),
                    ("Loader", ("Mapped.entry", "Mapped.lift", "Mapped.nested")),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5DeriveKeysARM64Supplier{part}",
                                        f"Discv5.DeriveKeys.Supplier.ARM64.{name}"))
                for name in ("accepted_returns", "key_events_same", "peer_paths"):
                    module = "PeerTrace" if name == "peer_paths" else "SupplierPair"
                    targets.extend((f"Proofs.Discv5DeriveKeysARM64{module}",
                                    f"Crypto.Secp256k1.ECDH.ARM64.Discv5Peer.{name}"))
            if isa == "x86_64":
                for part, names in (
                    ("Access", ("Access.code_inside", "Access.code_within", "Access.code_authority", "Access.target", "Access.space", "Access.window", "Access.clear", "Access.frame_window", "Access.frame_inside", "Access.frame_valid", "Access.initial", "Access.launch")),
                    ("Bounds", ("inside", "Fits.inside_image", "Inside.held", "protect", "text_inside", "fetch_inside")),
                    ("Entry", ("Mounted.transfer", "Access.saved_clear", "Access.saved_outside", "Access.decode", "Access.enter")),
                    ("Family", ("Replay.main", "Replay.lift", "Replay.product", "Replay.affine", "full_fits", "full_inside")),
                    ("Fetch", ("fetch",)),
                    ("Geometry", ("Access.liftStack", "Access.liftOutput", "Access.liftLink", "Access.stack_slice", "Access.image_slice", "Access.liftPrime", "Access.liftSeven", "Access.liftExponent", "Access.lifted_memory", "Access.framed_memory", "Access.lifted_code", "Access.lift_rights")),
                    ("Grants", ("Access.read_digest", "Access.grants")),
                    ("Layout", ("parent_fits", "lift_fits", "mul_fits", "inverse_fits", "scalar_fits")),
                    ("Lift", ("Access.lift_site", "Access.lift_entry")),
                    ("Loan", ("Loan.schedule",)),
                    ("Pair", ("Data.value_eq", "SamePublic.serial")),
                    ("Ranges", ("image_address", "image_fits", "representative_image", "spans_separate", "decoder_fixed", "image_fixed")),
                    ("Replay", ("scalar_path", "scalar_run", "points", "calculation", "computation", "decision", "replay")),
                    ("Result", ("Access.before_return", "Entry.native", "Entry.serial")),
                    ("Unique", ("verifier_fetch_unique",)),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5IDVerifyX86Supplier{part}",
                                        f"Discv5.IDVerify.Supplier.X86_64.{name}"))
                for part, ns, names in (
                    ("Pair", "Crypto.Secp256k1.ECDH.X86_64.Discv5Peer", ("accepted_returns", "peer_paths")),
                    ("Unique", "Crypto.Secp256k1.ECDH.X86_64.Discv5Peer", ("checked_fetch", "key_fetch_unique")),
                    ("First", "Discv5.DeriveKeys.Supplier.X86_64", ("unique", "paired_returns")),
                    ("Serial", "Discv5.DeriveKeys.Supplier.X86_64", ("native_agrees",)),
                    ("Admission", "Discv5.DeriveKeys.X86_64", ("AtECDH.initial", "AtECDH.placement", "AtECDH.tables")),
                    ("Lift", "Discv5.DeriveKeys.X86_64", ("AtECDH.lift",)),
                ):
                    for name in names:
                        targets.extend((f"Proofs.Discv5DeriveKeysX86_64Supplier{part}", f"{ns}.{name}"))
            signing = "ImportedProofs.Secp256k1Sign.Supplier"
            for name in ("published_wire", "failure_no_write", "invalid_record_call"):
                targets.extend((signing + "Publish", f"Discv5.Imported.Secp256k1Sign.Supplier.{name}"))
            targets.extend((f"Proofs.{IDENTITY_SUPPORT_PREFIX[isa]}Supplier",
                            f"Discv5.IDVerify.Supplier.{isa.upper()}.paired",
                            f"Proofs.{IDENTITY_SUPPORT_PREFIX[isa]}SupplierTrace",
                            f"Discv5.IDVerify.Supplier.{isa.upper()}.at_verifier",
                            f"Proofs.Discv5DeriveKeys{isa.upper()}Supplier",
                            f"Discv5.DeriveKeys.Supplier.{isa.upper()}.entered",
                            f"Proofs.Discv5DeriveKeys{isa.upper()}PeerTrace",
                            f"Discv5.DeriveKeys.Supplier.{isa.upper()}.entered_pair",
                            f"ImportedProofs.Secp256k1Sign.Keep{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.Scheduled.frame",
                            f"ImportedProofs.Secp256k1Sign.Loan{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.Loan.schedule",
                            f"ImportedProofs.Secp256k1Sign.Return{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.Resumed.returned",
                            f"ImportedProofs.Secp256k1Sign.Launch{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.launch_pair",
                            f"ImportedProofs.Secp256k1Sign.Setup{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}." + ("scheduled" if isa == "riscv64" else "dispatch"),
                            f"ImportedProofs.Secp256k1Sign.Entry{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}." + ("open_frame" if isa == "arm64" else "entry_effect"),
                            f"ImportedProofs.Secp256k1Sign.Hash{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.hashed",
                            f"ImportedProofs.Secp256k1Sign.Status{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.translated_answer",
                            f"ImportedProofs.Secp256k1Sign." + ("WrapperARM64" if isa == "arm64" else f"Status{isa.upper()}"),
                            f"Discv5.IDSign.{isa.upper()}." + ("decoded" if isa == "arm64" else "status_decoded"),
                            f"ImportedProofs.Secp256k1Sign.Status{isa.upper()}",
                            f"Discv5.IDSign.{isa.upper()}.status_effect",
                            f"ImportedProofs.Secp256k1Sign.Path{isa.upper()}",
                            f"Discv5.Imported.Secp256k1Sign.Supplier.{isa.upper()}.same_path"))
            for name in ("paired", "record_pair"):
                targets.extend((signing + isa.upper(),
                                f"Discv5.Imported.Secp256k1Sign.Supplier.{isa.upper()}.{name}"))
        for claim in target_claims:
            if packet_encoder(claim) or claim["function"] == "discv5_handle_message":
                for leaf in IMPORTED["import_leaves"](imported_call(claim)):
                    targets.extend((leaf["module"], leaf.get("checkedRoot", leaf["theorem"])))
        subprocess.run(command + ["env", f"LEAN_PATH={directory}:{lean_path}",
                                  f"PATH={lean.parent}:/usr/bin:/bin", str(lean), STACK,
                                  "--run", str(checker), *targets,
                                  *(f"!{module}" for module in supporting)], check=True)


def export_images(args, claims, image, lean, lean_path, work):
    imports = "\n".join(f"import {name}" for name in sorted({claim["expectedModule"] for claim in claims}))
    rows = []
    for claim in claims:
        view = claim["requirements"] + ".image"
        header = f"{image_isa(claim)} {claim['function']}"
        rows.append(f'  IO.println ("{header} " ++ String.intercalate " " ({view}.map toString))')
        for binding in claim.get("localData", []):
            name, data_view = binding["name"], binding["view"]
            rows.append(f'  IO.println ("DATA {header} {name} " ++ toString (({data_view}).1) ++ " " ++ '
                        f'String.intercalate " " (({data_view}).2.map toString))')
    # Elaborating a single do block eventually exceeds Lean's recursion limit.
    lines = [imports]
    groups = []
    batch_size = 32
    for start in range(0, len(rows), batch_size):
        group = f"exportImages{start // batch_size}"
        groups.append(group)
        lines.extend([f"private def {group} : IO Unit := do", *rows[start:start + batch_size]])
    lines.extend(["def main : IO Unit := do", *(f"  {group}" for group in groups)])
    report = work / "EqualImages.lean"
    report.write_text("\n".join(lines) + "\n")
    command = docker(image, work, ((args.trusted, "ro"), (work, "ro"), (lean.parent.parent, "ro")), stack_bytes=REPLAY_STACK_BYTES)
    try:
        result = subprocess.check_output(command + ["env", f"LEAN_PATH={lean_path}", str(lean), STACK,
                                                    "--run", str(report)])
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output.decode(errors="replace"))
        raise
    path = work / "equal-images.txt"
    data_path = work / "equal-data.txt"
    rows = result.splitlines(keepends=True)
    path.write_bytes(b"".join(row for row in rows if not row.startswith(b"DATA ")))
    data_path.write_bytes(b"".join(row.removeprefix(b"DATA ") for row in rows if row.startswith(b"DATA ")))
    return path, data_path


INIT_SHARED = {
    "InitKey": ("scalar_some", "scalar_none", "finite", "sizes", "public_key"),
    "InitWitness": ("Public.entropy", "invalid_examples",),
    "InitEntries": ("Small.valid", "writes_small", "insert_id", "insert_public", "base_small", "ordered"),
    "InitCapacity": ("room",),
    "InitStatus": ("signing_valid", "sign_outcomes", "link", "outcomes"),
    "InitEncoded": ("Public.same_point", "lifted", "Encoded.values"),
    "InitHash": ("expanded", "Expanded.keep", "Expanded.input", "Expanded.digest", "initial_id"),
    "InitPoint": ("coordinate", "raw"),
    "InitSupplierPoint": ("SupplierPoint.decoded", "SupplierPoint.recovered_bytes",
                          "SupplierPoint.same_input", "SupplierPoint.read_output"),
    "InitSupplierKey": ("SupplierKey.compressed", "SupplierKey.key_value", "SupplierKey.valid_key",
                        "SupplierKey.reference_key", "SupplierKey.read_key"),
    "InitDecompress": ("affine_decompress", "identity"),
    "InitState": ("rollback", "table_exact", "committed"),
    "InitPublic": ("Public.refl", "SameConfig.writes", "Public.validity", "Public.key_bytes",
                   "Public.inputs", "Public.records", "Public.fields", "Public.bytes", "Public.output"),
    "InitSeed": ("octet_get", "Slice.config_entropy", "Slice.config_key", "Slice.vector", "Slice.octets", "SeedInput.zeros"),
    "InitTable": ("SameSlots.update", "from_staged", "Update.apply"),
    "InitStaging": ("fold_table", "Blank.initial", "first_stage", "second_stage", "staged"),
    "InitBuildInput": ("stage_wire", "stage_key", "stage_sequence", "stage_count", "build_input"),
    "InitPublish": ("built", "Effect.rollback", "invalid_key", "Built.publish"),
    "InitTransfer": ("offset_bounds", "Cleared.of_result", "Transfer.secret", "Cleared.publish"),
    "InitControl": ("path_calls", "path_inside", "all_blocks", "route_public", "route_rejected", "route_build"),
    "InitConfig": ("Slice.word", "Slice.loaded", "clamp_eq", "flag_eq",),
    "InitFields": ("unseeded", "install_seed", "all_fields", "before_entries",),
    "InitStores": ("store", "store_limits", "store_timers", "flag_short",),
    "InitLimitInput": ("LimitInput.step", "LimitInput.afterSeq", "LimitInput.afterBucket", "LimitInput.afterTable", "LimitInput.afterIPv4", "LimitInput.afterIPv6", "LimitInput.afterFlag",),
    "InitPacked": ("compress_octets", "octets_slice", "Slice.privateKey", "Encoded.slice", "Encoded.keep", "keys_at", "hashed",),
    "InitProgress": ("read_offset", "transferred", "hashed_bytes", "seed_bytes", "timers_ready",),
    "InitPartial": ("partial_table", "Blank.table", "PartialTable.extend", "identity_order", "public_order",),
    "InitApplied": ("applied", "Applied.advance", "Applied.identity", "Applied.publicKey", "Applied.endpoint",),
    "InitLabels": ("Pool.slice", "Pool.id", "PartialTable.compressed", "Pool.secp",),
    "InitEndpoint": ("Slice.endpoint", "Endpoint.ipv6", "Endpoint.ipv4", "Endpoint.entries",),
    "InitCommit": ("Built.relocate", "Transfer.commit", "apart_tail", "Cleared.complete",),
    "InitKeySpace": ("key_space", "packed_keys",),
    "InitPrivate": ("separate_key", "Transfer.pack",),
    "InitSpace": ("Workspace.outside", "Workspace.below", "Workspace.away", "Workspace.off_link",),
    "InitOutsideStores": ("ApartStage.word", "ApartStage.limits", "ApartStage.flagged", "ApartStage.timers",),
    "InitVisit": ("code_zero", "selected", "Public.codes", "beforeKey_iff", "body_excludes", "publication_excludes",),
}

INIT_CALLS = {
    "arm64": {"InitBadAccess": ("Example.can_read", "Example.Mounted.read", "Example.Mounted.write", "Example.separated",),
              "InitBadConstants": ("Example.order", "Example.tables", "Example.constant_data",),
              "InitBadExit": ("Example.saved_cells", "Example.saved_read", "Example.exit_access",),
              "InitBadInvocation": ("Example.impossible", "Example.front_access", "Example.stage_access", "Example.resources", "Example.text", "Example.rights", "Example.inhabited", "Example.witness",),
              "InitBadLaunch": ("Example.saved", "Example.launch", "Example.pool", "Example.off_table", "Example.extent_eq", "Example.rx", "Example.image", "Example.open_text",),
              "InitBadMapped": ("Example.Mounted.loaded", "Example.Mounted.constant", "Example.Mounted.back",),
              "InitBadMemory": ("Example.invalid", "Example.placed", "Example.location",),
              "InitBadReady": ("Example.Mounted.ready", "Example.start_access",),
              "InitBadRegions": ("Example.outside_key", "Example.outside_save", "Example.isolation", "Example.outside_output",),
              "InitBadSegments": ("Example.present",),
              "InitBadStart": ("Example.apart", "Example.mounted",),
              "InitBadZero": ("Example.stage_mem", "Example.stage_ptr", "Example.stage_size", "Example.entry_cells", "Example.entry_perm", "Example.code_word", "Example.zero_loaded", "Example.zero_ptr", "Example.zero_size", "Example.entry_back", "Example.zero_loan",),
              "InitCode": ("linked", "decoded"), "InitCall": ("call_decoded", "call_effect"),
              "InitFetch": ("fetch_shape", "Installed.retained", "Installed.fetch",),
              "InitChildren": ("Setters.safe", "Tail.safe", "ChildRun.safe",),
              "InitChildAccess": ("ZeroRun.safe", "CopyRun.safe", "Started.safe", "PointRun.safe", "EntropyRun.safe",),
              "InitSpan": ("frame_enter", "frame_return", "entry_range", "exit_range", "event_range",),
              "InitScope": ("FrameRights.byte", "FrameRights.allowed", "Recorded.protected",),
              "InitCharges": ("Started.cost", "PointRun.cost", "Setters.cost", "Tail.cost", "SignRun.cost",),
              "InitEntropyCost": ("DigestRun.cost", "SeedRun.cost", "EntropyRun.cost",),
              "InitCost": ("ChildRun.bound",),
              "InitPermissions": ("KeepsX.cells", "KeepsX.same", "KeepsX.trans", "Launch.permissions", "ZeroRun.permissions", "CopyRun.permissions", "Started.permissions", "PointRun.permissions", "DigestRun.permissions", "SeedRun.permissions",),
              "InitText": ("Text.same", "Text.forward", "Text.kept", "Loaded.get", "Loaded.append", "Loaded.changeView", "Started.loaded", "Refused.loaded",),
              "InitStagePermissions": ("stored_permission", "Front.limits_permissions", "Front.timer_permissions", "SignRun.permissions",),
              "InitBodyText": ("Transaction.body_text",),
              "InitLoaded": ("Tail.permissions", "Ended.text", "Transaction.loaded", "Recorded.loaded",),
              "InitInstalled": ("Recorded.installed", "Recorded.fetch",),
              "InitTestEvents": ("key_events", "status_events",),
              "InitReport": ("Recorded.events_eq", "Recorded.observations_public",),
              "InitObserve": ("Located.local_events",),
              "InitEvents": ("prepare_events", "leave_events", "call_events", "keyArgs_events", "copyArgs_events", "decompressArgs_events", "hashArgs_events", "identityArgs_events", "publicArgs_events", "endpointArgs_events", "buildArgs_events", "publishArgs_events", "clearArgs_events", "ok_events",),
              "InitLimitEvents": ("setup_events", "subnets_events", "lan_events",),
              "InitMemoryEvents": ("limits_events", "timers_events",),
              "InitJourney": ("Tail.states", "ChildRun.record", "Recorded.children", "Resources.recorded",),
              "InitLocated": ("Positions.get", "ZeroRun.resume", "CopyRun.resume", "Started.key_status", "Started.located",),
              "InitMiddle": ("Positions.append", "Refused.positions", "Transaction.middle",),
              "InitPositions": ("Ended.publish", "Positions.changeView", "Transaction.positions", "Recorded.located",),
              "InitTailKeep": ("Committing.outside", "Clearing.outside", "Tail.kept",),
              "InitComplete": ("Transaction.saved", "Transaction.result", "ChildRun.result", "Resources.pair", "Resources.run",),
              "InitFrontKeep": ("Front.limits", "Front.timers", "Front.kept", "Front.pool",),
              "InitSetterSpace": ("EndpointRun.outside", "EndpointRun.resume", "Setters.kept",),
              "InitSignKeep": ("SignRun.kept", "StagedRun.output", "StagedRun.slots",),
              "InitTransaction": ("StageAccess.pair",),
              "InitEntropyRun": ("PointRun.entropy_pair",),
              "InitFront": ("FrontAccess.pair",),
              "InitTablePlan": ("EntryRun.outside",),
              "InitTableSteps": ("IdentitySite.next_pair", "PublicSite.next_pair", "EndpointSite.next_pair",),
              "InitTableKeep": ("EntryRun.resume", "EntryRun.config", "EntryRun.pool", "EntryRun.labels", "EntryRun.endpoint",),
              "InitSetters": ("IdentitySite.setters",),
              "InitSignRun": ("BuildSite.sign_pair",),
              "InitPointRun": ("Started.valid", "Started.points",),
              "InitDigestRun": ("HashSite.digest_pair",),
              "InitPointKeep": ("SecretSite.outside", "PointRun.kept",),
              "InitDigestKeep": ("DigestRun.kept", "OutsideStage.separate", "PointRun.ready_limits", "PointRun.seed",),
              "InitSeedRun": ("PointRun.seed_config", "SeedSite.seed_pair",),
              "InitSeedKeep": ("SeedRun.kept", "SeedRun.identity",),
              "InitTail": ("Signed.tails",),
              "InitPreserve": ("Staging.outside", "Staging.config",),
              "InitLaunch": ("Launch.stage", "Launch.outside", "Launch.data", "Launch.key",),
              "InitStart": ("Launch.pair",),
              "InitKeyKeep": ("Started.kept", "Started.config", "Started.untouched",),
              "InitDenied": ("Started.rejected", "Started.invalid",),
              "InitKeyAccess": ("KeySite.loan", "KeySite.pair",),
              "InitExpandAccess": ("ExpandSite.pair",),
              "InitLeafPlan": ("CopyLoan.entry", "ZeroLoan.entry",),
              "InitLeafPair": ("Staging.advance_pair", "SecretSite.advance_pair", "Committing.advance_pair", "Clearing.advance_pair",),
              "InitLeafAccess": ("At.zero_entry", "At.copy_entry",),
              "InitHashEntry": ("hash_address", "HashSite.loan",),
              "InitSeedEntry": ("SeedSite.loan",),
              "InitAdmission": ("IdentitySite.loan", "PublicSite.loan", "EndpointSite.loan",),
              "InitSignPair": ("BuildSite.signed", "BuildSite.pair",),
              "InitMount": ("BuildSite.ip", "BuildSite.state",),
              "InitHashArgs": ("HashSite.args", "HashSite.together", "HashSite.buffer", "HashSite.regions",),
              "InitSeedSite": ("HashSite.hashed", "Hashed.install",),
              "InitSeedArgs": ("SeedSite.args", "SeedSite.together", "SeedSite.payload", "SeedSite.stable",),
              "InitSequence": ("SeedSite.identity", "IdentitySite.advance", "PublicSite.advance", "EndpointSite.advance",),
              "InitTableAccess": ("Space.fits", "At.entry_apart", "At.endpoint_apart",),
              "InitTableReady": ("IdentitySite.enter", "PublicSite.enter", "EndpointSite.read", "EndpointSite.enter",),
              "InitTableReturn": ("IdentitySite.returned", "PublicSite.returned", "EndpointSite.returned",),
              "InitTableLayout": ("IdentitySite.positions", "PublicSite.positions", "EndpointSite.positions",),
              "InitTablePair": ("IdentitySite.pair", "PublicSite.pair", "EndpointSite.pair",),
              "InitPublishPair": ("At.public_copy", "Committing.pair", "At.public_zero", "Clearing.pair",),
              "InitFirst": ("first", "Staging.pair", "Staging.cleared", "KeySite.bytes", "KeySite.together",),
              "InitKeyFrame": ("KeySite.returned", "Keyed.valid",),
              "InitSecret": ("SecretSite.pair", "SecretSite.copy",),
              "InitHashSite": ("ExpandSite.key", "ExpandSite.together", "ExpandSite.regions", "ExpandSite.expanded",),
              "InitDecision": ("rejected", "rolled_back", "committing",),
              "InitExit": ("Settled.finish", "Result.agree",),
              "InitCommitted": ("Committing.copy", "Clearing.zero",),
              "InitFinish": ("finish_frame",),
              "InitExpandAfter": ("Expand.Return.resume",),
              "InitSeedAfter": ("Reseeding.Return.resume",),
              "InitHashPair": ("HashCall.pair", "HashCall.Return.resume",),
              "InitSetterAfter": ("entry_after", "endpoint_after",),
              "InitBuildAfter": ("Build.Call.Scheduled.resume",),
              "InitLeaf": ("Zeroed.after", "Copied.after",),
              "InitKeyAfter": ("KeyCall.Return.resume",),
              "InitFork": ("key_valid", "key_invalid", "build_check", "successful",),
              "InitFrame": ("At.advance", "opening_at", "At.branch", "At.link",),
              "InitSites": ("At.key_call", "At.copy_call", "At.decompress_call", "At.hash_call", "At.identity_call", "At.public_call", "At.endpoint_call", "At.build_call", "At.publish_call", "At.clear_call",),
              "InitInstall": ("At.reseed_call", "At.clock",),
              "InitRuns": ("EntryCall.pair", "EndpointCall.pair",),
              "InitSetter": ("field_read", "incoming", "entry_applied", "endpoint_applied",),
              "InitPayload": ("id_payload", "secp_payload", "endpoint_payload",),
              "InitArgs": ("key_args", "copy_args", "decompress_args", "hash_args", "identity_args", "public_args", "endpoint_args", "build_args", "publish_args", "clear_args",),
              "InitSelect": ("pair_load", "compare_select", "compare_flag",),
              "InitLimits": ("Access.store", "setup_effect", "subnets_effect", "lan_effect", "layout_limits", "limits_effect",),
              "InitReturn": ("pop_effect", "exit_effect",),
              "InitClock": ("store_word", "clock_effect",),
              "InitBranch": ("key_check", "status_check", "success",),
              "InitBlocks": ("path_bound", "layout_exact", "block_decoded"),
              "InitOpen": ("open_frame",),
              "InitCopy": ("copy_completed", "copy_run", "copy_pair"),
              "InitZero": ("zero_completed", "zero_run", "zero_pair"),
              "InitNested": ("Build.Call.protect", "Build.pair", "Build.Published.result"),
              "InitSeed": ("seed_run", "Reseeding.run", "Reseeding.pair"),
              "InitSupplier": ("Expand.paired_valid",),
              "InitExpand": ("Expand.Input.finish", "Expand.Input.run", "Expand.pair"),
              "InitHash": ("Expand.Return.expanded", "digest_run"),
              "InitKeyPair": ("KeyCall.Supplier.accept_bounded", "KeyCall.Supplier.reject_bounded"),
              "InitPublicKey": ("KeyCall.Entry.scalar", "KeyCall.Entry.same", "KeyCall.serial_pair"),
              "InitPublicReturn": ("KeyCall.restore", "KeyCall.pair")},
    "x86_64": {"InitBadBack": ("Example.decode_outside", "Example.outside",),
               "InitBadConstants": ("Example.constant_data",),
               "InitBadInvocation": ("Example.impossible", "Example.front_access", "Example.stage_access", "Example.resources", "Example.text", "Example.shared", "Example.exclusive", "Example.rights", "Example.image", "Example.inhabited", "Example.witness",),
               "InitBadLaunch": ("Example.canonical_low", "Example.launch", "Example.pool", "Example.off_table", "Example.extent_eq", "Example.initial", "Example.open_text", "Example.return_pc",),
               "InitBadMapped": ("Example.mounted", "Example.Mounted.constant", "Example.Mounted.loaded",),
               "InitBadMemory": ("Example.invalid", "Example.placed", "Example.location", "Example.stored", "Example.inside", "Example.high",),
               "InitBadReady": ("Example.Mounted.placement", "Example.Mounted.ready",),
               "InitBadRegions": ("Example.off_link", "Example.outside_stage", "Example.outside_save", "Example.isolation", "Example.outside_output",),
               "InitBadRights": ("Example.protected_byte", "Example.scoped_auth", "Example.read_area", "Example.write_area", "Example.separated", "Example.code_authority",),
               "InitBadSegments": ("Example.present",),
               "InitBadStart": ("Example.held", "Example.fence", "Example.start_access",),
               "InitBadZero": ("Example.zero_loaded", "Example.stage_accessible",),
               "InitCode": ("linked",), "InitCall": ("assembled", "call_decoded", "call_effect"),
               "InitFetch": ("fetch_shape", "Installed.retained", "Installed.fetch",),
               "InitChildren": ("Setters.safe", "Tail.safe", "ChildRun.safe",),
               "InitChildAccess": ("ZeroRun.safe", "CopyRun.safe", "Started.safe", "PointRun.safe", "EntropyRun.safe",),
               "InitCoverage": ("Located.covered",),
               "InitSpan": ("pushed_view", "stack_view", "leave_view", "entry_range", "exit_range",),
               "InitScope": ("FrameRights.byte", "FrameRights.allowed", "Recorded.protected",),
               "InitCharges": ("Started.cost", "PointRun.cost", "Setters.cost", "Tail.cost", "SignRun.cost",),
               "InitEntropyCost": ("DigestRun.cost", "SeedRun.cost", "EntropyRun.cost",),
               "InitCost": ("ChildRun.bound",),
               "InitText": ("Text.same", "Text.kept", "Loaded.get", "Loaded.append", "Loaded.changeView", "Started.loaded", "Refused.loaded",),
               "InitBodyText": ("Transaction.body_text",),
               "InitLoaded": ("Ended.text", "Transaction.loaded", "Recorded.loaded",),
               "InitInstalled": ("Recorded.installed", "Recorded.fetch",),
               "InitFrameEvents": ("exit_public", "reserve_public", "arguments_events", "prepare_public",),
               "InitEvents": ("keyArgs_events", "copyArgs_events", "decompressArgs_events", "hashArgs_events", "identityArgs_events", "publicArgs_events", "endpointArgs_events", "buildArgs_events", "publishArgs_events", "clearArgs_events", "call_events", "keyTest_events", "status_events", "rejection_events", "ok_events",),
               "InitMemoryEvents": ("setup_events", "capOps_events", "trace_append", "lan_events", "timers_events",),
               "InitLimitEvents": ("limits_events", "identity_events",),
               "InitReport": ("Recorded.observations_public",),
               "InitObserve": ("Located.local_events",),
               "InitJourney": ("Tail.states", "ChildRun.record", "Recorded.children", "Resources.recorded",),
               "InitLocated": ("Positions.get", "ZeroRun.resume", "CopyRun.resume", "Started.key_status", "Started.located",),
               "InitMiddle": ("Positions.append", "Refused.positions", "Transaction.middle",),
               "InitPositions": ("Ended.publish", "Positions.changeView", "Transaction.positions", "Recorded.located",),
               "InitTailKeep": ("Committing.outside", "Clearing.outside", "Tail.kept",),
               "InitComplete": ("Transaction.saved", "Transaction.result", "ChildRun.result", "Resources.pair", "Resources.run",),
               "InitFrontKeep": ("Front.limits", "Front.timers", "Front.kept", "Front.pool",),
               "InitSetterSpace": ("EndpointRun.outside", "EndpointRun.resume", "Setters.kept",),
               "InitSignKeep": ("SignRun.kept", "StagedRun.output", "StagedRun.slots",),
               "InitTransaction": ("StageAccess.pair",),
               "InitEntropyRun": ("PointRun.entropy_pair",),
               "InitFront": ("FrontAccess.pair",),
               "InitTablePlan": ("EntryRun.outside",),
               "InitTableSteps": ("IdentitySite.next_pair", "PublicSite.next_pair", "EndpointSite.next_pair",),
               "InitTableKeep": ("EntryRun.resume", "EntryRun.config", "EntryRun.pool", "EntryRun.labels", "EntryRun.endpoint",),
               "InitSetters": ("IdentitySite.setters",),
               "InitSignRun": ("BuildSite.sign_pair",),
               "InitPointRun": ("Started.valid", "Started.points",),
               "InitDigestRun": ("HashSite.digest_pair",),
               "InitPointKeep": ("SecretSite.outside", "PointRun.kept",),
               "InitDigestKeep": ("DigestRun.kept", "OutsideStage.separate", "PointRun.ready_limits", "PointRun.seed",),
               "InitSeedRun": ("PointRun.seed_config", "SeedSite.seed_pair",),
               "InitSeedKeep": ("SeedRun.kept", "SeedRun.identity",),
               "InitTail": ("Signed.tails",),
               "InitPreserve": ("Staging.outside", "Staging.config",),
               "InitLaunch": ("Launch.stage", "Launch.outside", "Launch.data", "Launch.key",),
               "InitStart": ("Launch.pair",),
               "InitKeyKeep": ("Started.kept", "Started.config", "Started.untouched",),
               "InitDenied": ("Started.rejected", "Started.invalid",),
               "InitKeyAccess": ("KeySite.pair",),
               "InitExpandAccess": ("ExpandSite.pair",),
               "InitLeafPlan": ("CopyLoan.entry", "ZeroLoan.entry",),
               "InitLeafPair": ("Staging.advance_pair", "SecretSite.advance_pair", "Committing.advance_pair", "Clearing.advance_pair",),
               "InitLeafAccess": ("At.zero_entry", "At.copy_entry",),
               "InitHashEntry": ("hash_address", "HashSite.loan",),
               "InitSeedEntry": ("SeedSite.loan",),
               "InitAdmission": ("IdentitySite.loan", "PublicSite.loan", "EndpointSite.loan",),
               "InitSignPair": ("BuildSite.signed", "BuildSite.pair",),
               "InitMount": ("BuildSite.ip", "BuildSite.state",),
               "InitHashArgs": ("HashSite.args", "HashSite.together", "HashSite.buffer", "HashSite.regions",),
               "InitSeedSite": ("HashSite.hashed", "Hashed.install",),
               "InitSeedArgs": ("SeedSite.args", "SeedSite.together", "SeedSite.payload", "SeedSite.stable",),
               "InitSequence": ("SeedSite.identity", "IdentitySite.advance", "PublicSite.advance", "EndpointSite.advance",),
               "InitTableAccess": ("Space.fits", "At.entry_apart", "At.endpoint_apart", "At.table_kept", "At.pool_kept", "At.config_kept",),
               "InitTableReady": ("IdentitySite.enter", "PublicSite.enter", "EndpointSite.read", "EndpointSite.enter",),
               "InitTableReturn": ("IdentitySite.returned", "PublicSite.returned", "EndpointSite.returned",),
               "InitTableLayout": ("IdentitySite.positions", "PublicSite.positions", "EndpointSite.positions",),
               "InitTablePair": ("IdentitySite.pair", "PublicSite.pair", "EndpointSite.pair",),
               "InitPublishPair": ("At.public_copy", "Committing.pair", "At.public_zero", "Clearing.pair",),
               "InitFirst": ("first", "Staging.pair", "Staging.cleared", "KeySite.bytes", "KeySite.together",),
               "InitKeyFrame": ("KeySite.returned", "Keyed.valid",),
               "InitSecret": ("SecretSite.pair", "SecretSite.copy",),
               "InitHashSite": ("Space.stage", "ExpandSite.key", "ExpandSite.together", "ExpandSite.regions", "ExpandSite.expanded",),
               "InitDecision": ("rejected", "rolled_back", "committing",),
               "InitExit": ("Settled.finish", "Result.agree",),
               "InitCommitted": ("At.push_keeps", "Committing.copy", "Clearing.zero",),
               "InitFinish": ("finish_frame",),
               "InitExpandAfter": ("Expand.Return.resume",),
               "InitSeedAfter": ("Reseeding.Return.resume",),
               "InitHashPair": ("HashCall.pair", "HashCall.Return.resume",),
               "InitSetterAfter": ("entry_after", "endpoint_after",),
               "InitBuildAfter": ("Build.Call.Scheduled.resume",),
               "InitLeaf": ("pushed", "Zeroed.after", "Copied.after",),
               "InitKeyAfter": ("KeyCall.Return.resume",),
               "InitFork": ("key_valid", "key_invalid", "build_check", "successful",),
               "InitFrame": ("At.advance", "opening_at", "At.branch",),
               "InitSites": ("At.key_call", "At.copy_call", "At.decompress_call", "At.hash_call", "At.identity_call", "At.public_call", "At.endpoint_call", "At.build_call", "At.publish_call", "At.clear_call",),
               "InitInstall": ("config_after_short", "At.reseed_call", "At.clock",),
               "InitRuns": ("EntryCall.pair", "EndpointCall.pair",),
               "InitSetter": ("incoming", "entry_applied", "endpoint_applied",),
               "InitPayload": ("id_payload", "secp_payload", "endpoint_payload",),
               "InitArgs": ("key_args", "copy_args", "decompress_args", "hash_args", "identity_args", "public_args", "endpoint_args", "build_args", "publish_args", "clear_args",),
               "InitSelect": ("above", "nonzero", "cmov_effect", "clamp_effect",),
               "InitSetup": ("setup_effect",),
               "InitCap": ("cap_effect",),
               "InitFlag": ("write_byte", "lan_effect",),
               "InitLimits": ("layout_limits", "limits_effect",),
               "InitPadding": ("padding",),
               "InitReturn": ("leave_shape", "leave_effect",),
               "InitClock": ("clock_effect",),
               "InitBranch": ("key_check", "status_check", "reject", "success",),
               "InitBlocks": ("path_bound", "layout_exact", "block_decoded"),
               "InitOpen": ("prepare_shape", "open_frame"),
               "InitCopy": ("copy_completed", "copy_run", "copy_pair"),
               "InitZero": ("zero_completed", "zero_run", "zero_pair"),
               "InitNested": ("Build.Call.protect", "Build.pair", "Build.Published.result"),
               "InitSeed": ("seed_message", "seed_run", "Reseeding.run", "Reseeding.pair"),
               "InitSupplier": ("Expand.paired_valid",),
               "InitExpand": ("Expand.Input.finish", "Expand.Input.run", "Expand.pair"),
               "InitHash": ("Expand.Return.expanded", "digest_run"),
               "InitKeyPair": ("KeyCall.Supplier.accept_bounded", "KeyCall.Supplier.reject_bounded"),
               "InitPublicKey": ("KeyCall.Entry.scalar", "KeyCall.Entry.validity",
                                 "KeyCall.Entry.finish", "KeyCall.pair")},
    "riscv64": {"InitBadBoundary": ("Example.zero_board", "Example.zero_exec", "Example.zero_boundary",),
                "InitBadBytes": ("Example.extent", "Example.aligned_image", "Example.geometry", "Example.span_address", "Example.Mounted.loaded", "Example.Mounted.execute", "Example.Mounted.outside",),
                "InitBadChild": ("Example.Track.returned", "Example.Track.call", "Example.tracked",),
                "InitBadCode": ("Example.extent_eq", "Example.encoding", "Example.addr", "Example.code", "Example.byte", "Example.instruction", "Example.installed", "Example.initial_text",),
                "InitBadConstants": ("Example.Mounted.table_cells", "Example.Mounted.stack_region", "Example.Mounted.input_region", "Example.Mounted.output_region", "Example.Mounted.body",),
                "InitBadFront": ("Example.impossible", "Example.front_access", "Example.stage_access", "Example.resources", "Example.text_loans",),
                "InitBadInvocation": ("Example.ready", "Example.gate_info", "Example.possible", "Example.inhabited", "Example.witness",),
                "InitBadLaunch": ("Example.launch", "Example.pool", "Example.off_table", "Example.open_text", "Example.aligned", "Example.zero_bytes",),
                "InitBadLocal": ("Example.local_cases", "Example.Track.data", "Example.Track.step",),
                "InitBadMapped": ("Example.unchanged", "Example.mounted",),
                "InitBadMemory": ("Example.invalid", "Example.initial", "Example.cpu_byte", "Example.text", "Example.placed", "Example.location",),
                "InitBadPlan": ("Example.visible", "Example.distinct", "Example.apart", "Example.outside_stage", "Example.common",),
                "InitBadPolicy": ("Example.protect", "Example.backing", "Example.Mounted.grants", "Example.Mounted.shared", "Example.Mounted.exclusive", "Example.Mounted.separate", "Example.Mounted.included",),
                "InitBadRegions": ("Example.outside_save", "Example.outside_key", "Example.isolation", "Example.outside_output",),
                "InitBadRights": ("Example.Mounted.cells", "Example.Mounted.read", "Example.Mounted.write", "Example.separated",),
                "InitBadSave": ("Example.saved_cells", "Example.opened", "Example.raw_after",),
                "InitBadSegments": ("Example.present",),
                "InitBadSlots": ("Example.slots", "Example.Slots.byte", "Example.Slots.word", "Example.saved", "Example.Slots.region", "Example.stage_data", "Example.exit_data",),
                "InitBadStart": ("Example.start_access",),
                "InitBadTrack": ("Example.track_initial", "Example.track_open", "Example.track_zero", "Example.Track.key_args", "Example.track_end", "Example.Track.tail", "Example.Track.edge",),
                "InitBadZero": ("Example.zero_output", "Example.zero_code", "Example.zero_access",),
                "InitCode": ("image_bytes", "encoding_at", "decoded"),
                "InitLocal": ("virtual_local", "ScheduledLocal.nativeEffects", "LogicalLocalPath.scheduled",),
                "InitCharges": ("Started.cost", "PointRun.cost", "Setters.cost", "Tail.cost", "SignRun.cost",),
                "InitEntropyCost": ("DigestRun.cost", "EntropyRun.cost",),
                "InitCost": ("ChildRun.bound",),
                "InitChildren": ("Child.safe", "Trail.safe",),
                "InitNativeEffects": ("scalar_effects", "Preserved.trans", "Child.preserved", "Trail.preserved",),
                "InitCoverage": ("ScheduledLocal.within", "Trail.within", "Followed.within",),
                "InitGateEntry": ("Gate.entry", "Gate.network", "Seeded.identity",),
                "InitGateTable": ("Seeded.pair",),
                "InitGateSign": ("Gate.signed",),
                "InitGateBuild": ("Inserted.gate", "Inserted.pair",),
                "InitGateOutput": ("Gate.publish", "Gate.clear", "Gate.clearing",),
                "InitGateCheck": ("Staged.checked", "Staged.commit", "Transaction.leave", "initial_history", "failed_history", "Staged.rollback",),
                "InitGatePublish": ("published_history", "Staged.published", "Staged.pair",),
                "InitNativePair": ("Hardware.pair", "Followed.result", "Hardware.traces",),
                "InitLoader": ("Installed.after", "Installed.single", "follow_path",),
                "InitSegments": ("ending_path", "LogicalLocalPath.append", "LogicalLocalPath.resident", "ending_block", "common_path",),
                "InitCapPath": ("read_ready", "store_ready", "cap_follows",),
                "InitSubnetPath": ("cap_member", "cap_path", "layout4", "layout6",),
                "InitFlagPath": ("flag_follow", "slice_inside", "flag_path", "cleared_ops", "cleared_end", "clear_path",),
                "InitSetupPath": ("eval_permit", "LimitRights.next", "setup_data", "setup_path",),
                "InitLimitsPath": ("limits_path",),
                "InitOperand": ("operand_trace", "Located.pc", "Located.execute",),
                "InitTrail": ("Trail.state", "Gate.finish",),
                "InitHardware": ("Hardware.staging",),
                "InitTravel": ("Reached.start", "Reached.step", "Reached.jump", "Gate.loaded", "Gate.release",),
                "InitBegin": ("Hardware.derive", "Hardware.checked", "Hardware.begin_pair",),
                "InitGatePoint": ("Begun.secret", "Gate.secret", "Gate.expanded",),
                "InitPoints": ("Begun.points",),
                "InitRefusal": ("Begun.denied",),
                "InitGateHash": ("Derived.hash", "Derived.done", "Derived.pair",),
                "InitGateSeed": ("Digested.seed", "Digested.done", "Digested.pair",),
                "InitChild": (),
                "InitFetch": ("site_fetch_bytes", "Installed.retained", "Installed.active",),
                "InitPermissions": ("KeepsX.cells", "KeepsX.same", "KeepsX.trans", "KeepsX.invoke", "Launch.permissions", "ZeroRun.permissions", "CopyRun.permissions", "EntryRun.permissions", "EndpointRun.permissions", "Started.permissions", "PointRun.permissions", "DigestRun.permissions", "SeedRun.permissions",),
                "InitText": ("Text.same", "Text.forward", "Text.kept", "Loaded.get", "Loaded.append", "Loaded.changeView", "Started.loaded", "Refused.loaded",),
                "InitStagePermissions": ("stored_permission", "Front.limits_permissions", "Front.timer_permissions", "SignRun.permissions",),
                "InitBodyText": ("Transaction.body_text",),
                "InitLoaded": ("Tail.permissions", "Ended.text", "Transaction.loaded", "Recorded.loaded",),
                "InitInstalled": ("Recorded.installed", "Recorded.fetch",),
                "InitCapEvents": ("cap_events", "copy_public", "scalar_prefix", "lan_events", "limits_trace",),
                "InitEvents": ("standard_ops", "local_events",),
                "InitMemoryEvents": ("scalar_public",),
                "InitLimitEvents": ("limits_events", "caps_public",),
                "InitReport": ("Recorded.observations_public",),
                "InitObserve": ("Located.call_events", "Located.same", "Located.local_events",),
                "InitJourney": ("Tail.states", "ChildRun.record", "Recorded.children", "Resources.recorded",),
                "InitLocated": ("Positions.get", "ZeroRun.resume", "CopyRun.resume", "Started.key_status", "Started.located",),
                "InitMiddle": ("Positions.append", "Refused.positions", "Transaction.middle",),
                "InitPositions": ("Ended.publish", "Positions.changeView", "Transaction.positions", "Recorded.located",),
                "InitTailKeep": ("Committing.outside", "Clearing.outside", "Tail.kept",),
                "InitGlobalFront": ("Globals.trans", "invoke_globals", "projected_globals", "CopyRun.globals", "ZeroRun.globals", "Globals.localOps", "PointRun.globals", "DigestRun.globals", "SeedRun.globals", "Front.globals",),
                "InitGlobalTail": ("EntryRun.globals", "EndpointRun.globals", "Setters.globals", "SignRun.globals", "Tail.globals", "Transaction.globals",),
                "InitComplete": ("Transaction.saved", "Transaction.result", "ChildRun.result", "Resources.pair", "Resources.run",),
                "InitFrontKeep": ("Front.limits", "Front.timers", "Front.kept", "Front.pool",),
                "InitSetterSpace": ("EndpointRun.outside", "EndpointRun.resume", "Setters.kept",),
                "InitSignKeep": ("SignRun.kept", "StagedRun.output", "StagedRun.slots",),
                "InitTransaction": ("StageAccess.pair",),
                "InitPlatform": ("step_keeps", "block_keeps",),
                "InitSeedNative": ("init_registers", "initReseed_scheduled",),
                "InitEntropyRun": ("PointRun.entropy_pair",),
                "InitFront": ("FrontAccess.pair",),
                "InitTablePlan": ("EntryRun.outside",),
                "InitTableSteps": ("IdentitySite.next_pair", "PublicSite.next_pair", "EndpointSite.next_pair",),
                "InitTableKeep": ("EntryRun.resume", "EntryRun.config", "EntryRun.pool", "EntryRun.labels", "EntryRun.endpoint",),
                "InitSetters": ("IdentitySite.setters",),
                "InitSignRun": ("BuildSite.sign_pair",),
                "InitPointRun": ("Started.valid", "Started.points",),
                "InitDigestRun": ("HashSite.digest_pair",),
                "InitPointKeep": ("SecretSite.outside", "PointRun.kept",),
                "InitDigestKeep": ("DigestRun.kept", "OutsideStage.separate", "PointRun.ready_limits", "PointRun.seed",),
                "InitSeedRun": ("PointRun.seed_config", "SeedSite.seed_pair",),
                "InitSeedKeep": ("SeedRun.kept", "SeedRun.identity",),
                "InitTail": ("Signed.tails",),
                "InitPreserve": ("Staging.outside", "Staging.config",),
                "InitLaunch": ("preserved", "Launch.stage", "Launch.outside", "Launch.data", "Launch.key",),
                "InitStart": ("Launch.pair",),
                "InitKeyKeep": ("Started.kept", "Started.config", "Started.untouched",),
                "InitDenied": ("Started.globals", "Started.rejected", "Started.invalid",),
                "InitKeyAccess": ("KeySite.loan", "KeySite.pair",),
                "InitExpandAccess": ("ExpandSite.pair",),
                "InitLeafPlan": ("LeafPlan.front", "CopyLoan.entry", "ZeroLoan.entry",),
                "InitLeafPair": ("Staging.advance_pair", "SecretSite.advance_pair", "Committing.advance_pair", "Clearing.advance_pair",),
                "InitLeafAccess": ("At.zero_entry", "At.copy_entry",),
                "InitHashEntry": ("hash_address", "HashSite.loan",),
                "InitSeedEntry": ("reseed_copy", "SeedSite.loan",),
                "InitAdmission": ("IdentitySite.loan", "PublicSite.loan", "EndpointSite.loan",),
                "InitSignPair": ("BuildSite.signed", "BuildSite.pair",),
                "InitMount": ("build_address", "BuildSite.ip", "BuildSite.state",),
                "InitHashArgs": ("HashSite.args", "HashSite.together", "invoke_memory", "HashSite.buffer", "HashSite.regions",),
                "InitSeedSite": ("HashSite.hashed", "Hashed.install",),
                "InitSeedArgs": ("SeedSite.args", "SeedSite.together", "SeedSite.payload", "Reseeding.Return.stable",),
                "InitSequence": ("SeedSite.identity", "IdentitySite.advance", "PublicSite.advance", "EndpointSite.advance",),
                "InitTableAccess": ("TableMap.bytes", "TableMap.word", "TableMap.agrees", "TableMap.prior", "TableMap.labels", "incoming_value",),
                "InitTableReady": ("IdentitySite.enter", "PublicSite.enter", "EndpointSite.read", "EndpointSite.enter",),
                "InitTableReturn": ("IdentitySite.returned", "PublicSite.returned", "EndpointSite.returned",),
                "InitTableLayout": ("IdentitySite.positions", "PublicSite.positions", "EndpointSite.positions",),
                "InitTablePair": ("IdentitySite.pair", "PublicSite.pair", "EndpointSite.pair",),
                "InitPublishPair": ("incoming_len", "At.native_stack", "At.public_copy", "Committing.pair", "At.public_zero", "Clearing.pair",),
                "InitFirst": ("first", "Staging.pair", "Staging.cleared", "KeySite.bytes", "KeySite.together",),
                "InitKeyFrame": ("KeySite.returned", "Keyed.valid",),
                "InitSecret": ("SecretSite.pair", "SecretSite.copy",),
                "InitHashSite": ("ExpandSite.key", "ExpandSite.together", "ExpandSite.regions", "ExpandSite.expanded",),
                "InitDecision": ("rejected", "rolled_back", "committing",),
                "InitExit": ("Settled.finish", "Result.agree",),
                "InitCommitted": ("incoming_dst", "incoming_src", "incoming_memory", "copy_data", "zero_data", "Committing.copy", "Clearing.zero",),
                "InitFinish": ("saved_slot", "restored_abi", "StackSaved.slots", "finish_frame",),
                "InitExpandAfter": ("Expand.Post.resume",),
                "InitSeedAfter": ("Reseeding.Return.resume",),
                "InitHashPair": ("HashCall.pair", "HashCall.resume",),
                "InitSetterAfter": ("entry_after", "endpoint_after",),
                "InitBuildAfter": ("Build.Call.Scheduled.resume",),
                "InitLeaf": ("zero_projection", "At.invoke_fixed", "resume", "Zeroed.after", "Copied.after",),
                "InitKeyAfter": ("KeyCall.Return.resume",),
                "InitFork": ("key_valid", "key_invalid", "build_check", "successful",),
                "InitFrame": ("At.advance", "opening_at", "At.link",),
                "InitSites": ("At.key_call", "At.copy_call", "At.decompress_call", "At.hash_call", "At.identity_call", "At.public_call", "At.endpoint_call", "At.build_call", "At.publish_call", "At.clear_call",),
                "InitInstall": ("At.reseed_call", "At.clock",),
                "InitRuns": ("EntryCall.pair", "EndpointCall.pair",),
                "InitSetter": ("incoming", "entry_applied", "endpoint_applied",),
                "InitPayload": ("id_payload", "secp_payload", "endpoint_payload",),
                "InitArgs": ("key_args", "copy_args", "decompress_args", "hash_args", "identity_args", "public_args", "endpoint_args", "build_args", "publish_args", "clear_args", "clear_projected", "args_decoded",),
                "InitCap": ("limits_decoded", "copy_limits", "cap_effect",),
                "InitFlag": ("run_prefix", "flag_effect",),
                "InitLimits": ("limits_effect",),
                "InitReturn": ("exit_ops", "exit_effect",),
                "InitClock": ("timers_decoded", "clock_effect",),
                "InitBranch": ("checks_decoded", "key_check", "status_check", "success",),
                "InitBlocks": ("path_bound", "layout_exact", "block_member"),
                "InitOpen": ("supported", "open_decoded", "open_frame"),
                "InitCopy": ("copy_completed", "copy_run", "copy_pair"),
                "InitZero": ("zero_completed", "zero_run", "zero_pair"),
                "InitNested": ("Build.Call.entry", "Build.Call.protect", "Build.pair", "Build.Published.result"),
                "InitSeed": ("seed_message", "seed_run", "Reseeding.run", "Reseeding.pair"),
                "InitCall": ("member", "location", "shape", "retired", "scheduled"),
                "InitSupplier": ("Expand.paired_valid",),
                "InitExpand": ("Expand.Input.finish", "Expand.Input.run", "Expand.pair"),
                **{f"InitDecode{routine}{part}": (f"Expand.user{routine}{part}",)
                   for routine, count in (("Main", 6), ("Lift", 8), ("Power", 3), ("Multiply", 13),
                                          ("Add", 3), ("Subtract", 2), ("Affine", 2))
                   for part in range(count)},
                "InitCertificates": ("Expand.user_certificates",),
                "InitLinkedStep": ("Expand.family_address_even", "Expand.linked_user_window", "Expand.linked_user_step"),
                "InitUserReplay": ("Expand.replay_in_user_mode_invariant", "Expand.replay_in_user_mode"),
                "InitExpandNative": ("Expand.Post.agree", "Expand.Return.native"),
                "InitHash": ("Expand.Post.expanded", "digest_reference", "digest_run", "digest_native"),
                **{f"InitKeyDecode{routine}{part}": (f"KeyCall.key{routine}{part}",)
                   for routine, count in (("Main", 9), ("Mul", 4), ("Add", 9), ("Double", 6))
                   for part in range(count)},
                "InitKeyCertificates": ("KeyCall.user_certificates", "KeyCall.family_address_even"),
                "InitKeyNative": ("KeyCall.CallIn.native",),
                "InitKeyPair": ("KeyCall.Supplier.accept_bounded", "KeyCall.Supplier.rejected_bound"),
                "InitPublicKey": ("KeyCall.Input.scalar", "KeyCall.Input.same", "KeyCall.Input.run", "KeyCall.pair")},
}

RECORD_SHARED = {
    "RecordChangeAction": ("Change.Outcome.emitted", "Change.appended", "Change.Appended.public"),
    "RecordChangeInvariant": ("Change.input_frame", "Change.Outcome.next_input", "Change.Resume.branch",
                              "Change.Outcome.public"),
    "RecordChangeSchedule": ("Change.nested_bound", "Change.Release.route_eq", "Change.Release.wire_eq",
                             "Change.Release.status", "Change.EventData.kind"),
    "RecordChangeRetain": ("Change.Retained.trans", "Change.Retained.restrict", "Change.Retained.word",
                           "Change.Retained.snapshot", "Change.Retained.state", "Change.Transfer.retains",
                           "Change.Retained.store"),
    "RecordChangePhases": ("Change.phase_order",),
    "RecordChangeJourney": ("Change.all_positions",),
    "RecordChangeControl": ("Change.path_calls", "Change.path_public", "Change.path_in_order"),
    "RecordChangeHeader": ("Change.EndpointFields.header",),
    "RecordChangeEffect": ("Change.Effect.rejected", "Change.Effect.committed", "Change.Effect.agree"),
    "RecordChangeContext": ("Change.Header.transfer", "Change.Header.retain"),
    "RecordChangeEventFrame": ("Change.EventFrame.word", "Change.EventData.move"),
    "RecordChangeEvent": ("Change.EventData.valid", "Change.EventData.tag", "Change.EntryFields.item",
                          "Change.EndpointFields.writes", "Change.EntryFields.move",
                          "Change.EndpointFields.move", "Change.EventFrame.word_at"),
    "RecordChangeOriginal": ("Change.original_sequence", "Change.original_count", "Change.original_rows",
                             "Change.original_table", "Change.original_decision"),
    "RecordChangeDecision": ("Change.Decision.status", "Change.Decision.ready", "Change.Decision.reject",
                             "Change.Decision.agree"),
    "RecordChangeRecover": ("Change.Update.reject", "Change.Resume.move", "Change.Rejection.move",
                            "Change.Outcome.move"),
    "RecordChangeStart": ("Change.Accepted.sequence", "Change.Accepted.start"),
    "RecordChangeRows": ("Change.rows", "Change.rows_enr", "Change.field_eq", "Change.Rows.table_slot",
                         "Change.encoded_count", "Change.Staged.to_input"),
    "RecordChangeHandoff": ("Change.Same.slots_eq", "Change.Update.sequence", "Change.Update.stage",
                            "Change.Update.declined", "Change.Same.sequence", "Change.Same.snapshot",
                            "Change.Same.secret", "Change.TablesAgree.step", "Change.TablesAgree.fold",
                            "Change.Same.prepared_eq", "Change.Same.trans", "Change.Update.ready"),
    "RecordChangeStaging": ("Change.read_count", "Change.off_table", "Change.Staged.incremented", "Change.Staged.rejected"),
    "RecordChangeSequence": ("Change.Sequence.word", "Change.Sequence.kept", "Change.sequence_written",
                             "Change.store_sequence", "Change.adjust_sequence"),
    "RecordChangeTransaction": ("Change.no_action", "Change.Setter.rollback", "Change.Resume.undo",
                                "Change.Resume.commit", "Change.Rejection.finish"),
    "RecordChangeTransfer": ("Change.Transfer.snapshot", "Change.Transfer.restore", "Change.direct_unique"),
    "RecordChangeCache": ("Change.cached", "Change.Cached.word", "Change.Cached.byte", "Change.Cached.size"),
    "RecordChangeCommit": ("Change.plan_public", "Change.reference_result", "Change.build_bytes", "Change.resume"),
    "RecordChangeSetter": ("Change.Setter.single", "Change.Setter.table", "Change.Setter.accepted", "Change.Setter.rejected"),
    "RecordChangeJournal": ("Change.Snapshot.restore", "Change.reject_table", "Change.reject_signature", "Change.publication", "Change.failure"),
    "RecordChangeResult": ("Change.ethlib_change", "Change.full_rollback", "Change.failed_rollback", "Change.signed_record", "Change.action_fits"),
    "RecordChangeTable": ("Change.singleton", "Change.table_preserved", "Change.byte_table", "Change.Request.valid_writes", "Change.increment", "Change.undo"),
    "RecordOutcome": ("outcomes", "EndResult.published"),
    "RecordDigestSpace": ("SignSpace.hash_space", "SignSpace.slice_below", "content_length", "SignSpace.content_slice"),
    "RecordStable": ("storage_slice", "widen_local", "TableKept.word", "TableKept.source"),
    "RecordSignSpace": ("SignSpace.valid", "SignSpace.workspace_valid", "SignSpace.key_valid", "SignSpace.message_valid", "SignSpace.result_valid", "SignSpace.message_inside", "SignSpace.result_inside", "SignSpace.key_result", "SignSpace.message_result", "SignSpace.lower_key", "SignSpace.lower_workspace", "SignSpace.lower_message", "SignSpace.lower_result", "SignSpace.lower_byte", "SignSpace.aligned_buffers"),
    "RecordOffset": ("contains_offset", "skip_digest"),
    "RecordWritten": ("Update.record", "length_write", "data_write", "record_write"),
    "RecordUpdate": ("Update.refl", "Update.trans", "Update.extend", "Update.bytes", "Update.writes", "Update.exec", "local_write", "local_outside"),
    "RecordSigned": ("Hashed.keep", "Hashed.signed"),
    "RecordHashed": ("Space.off_digest", "HashSpace.hashed", "Hashed.ready", "Hashed.before"),
    "RecordAppend": ("Envelope.Written.content", "SigWritten.record", "ToAppend.keep", "Envelope.BodyWritten.assemble", "Assembled.candidate"),
    "RecordCandidate": ("Envelope.BodyWritten.candidate", "Candidate.extent", "Candidate.decline", "Candidate.commit", "Candidate.disclosure"),
    "RecordSeal": ("Buffer.in_work", "SigInput.keep", "Envelope.Written.signature", "signed_extent"),
    "RecordSignature": ("sig_start", "sig_geometry", "SigInput.raw", "SigInput.size", "SigInput.encoded"),
    "RecordCopySpans": ("Envelope.copy_spans", "Space.publish_spans", "Space.stage_length"),
    "RecordBody": ("Envelope.split", "Envelope.body_bounds", "Envelope.body_slices", "Envelope.write_body"),
    "RecordEnvelope": ("Envelope.bounds", "Envelope.region", "Envelope.preserve_prefix", "Envelope.written"),
    "RecordSpace": ("offset_nat", "offset_in", "Space.away", "Space.kept", "window_slice", "part_source", "Space.field_regions"),
    "RecordResult": ("StateEffect.surround", "Buffer.of_bytes", "early_result", "signer_failed", "signer_output", "signed_result", "too_long", "commit_result"),
    "RecordPublication": ("Buffer.byte", "StateKept.failed", "published_effect"),
    "RecordDigest": ("Buffer.packed", "content_digest"),
    "RecordBuffer": ("Buffer.join", "Buffer.keep", "Buffer.append", "Buffer.as_octets", "Buffer.next", "Buffer.content", "Buffer.signed"),
    "RecordPart": ("TableSlot.part", "Iteration.part", "StateInput.part", "octets_cons"),
    "RecordTable": ("StateKept.trans", "StateKept.octets", "StateKept.word", "StateInput.keep", "location_step"),
    "RecordSigner": ("signature_agrees", "Ready.agrees", "Ready.publishes", "Ready.public", "Ready.remapped"),
    "RecordLoop": ("prefix_zero", "prefix_end", "prefix_rest", "prefix_bound", "prefix_next", "iteration", "encode_loop", "plan_public", "plan_bound"),
    "RecordState": ("reference_eq", "signature_width", "size_precedence", "no_signature", "unchanged", "success", "outside", "record_length", "record_byte"),
}
CHANGE_HELPERS = {
    "RecordChangeUnwind": ("Rejoined.unwind",),
    "RecordChangeOutput": ("Rejoined.at_emit",),
    "RecordChangeIssue": ("AtEmit.issue",),
    "RecordChangePrefix": ("SameCall.addresses_eq", "prefix_positions"),
    "RecordChangeSignTrace": ("Rejoined.sign_positions",),
    "RecordChangeTailTrace": ("Recovery.Failed.positions", "decrement_position", "publish_positions", "exit_position"),
    "RecordChangeJourney": ("journey_public",),
    "RecordChangeClosing": ("Issued.closing", "Recovery.Restored.closing", "Closing.finish"),
    "RecordChangeLastFrame": ("Issued.retains", "Recovery.Restored.retains"),
    "RecordChangeExit": ("Closing.returned",),
    "RecordChangeRolled": ("Recovery.Restored.rollback",),
    "RecordChangeAssets": ("PreparedCall.at_build",),
    "RecordChangeOutgoing": ("AtBuild.output",),
    "RecordChangeReceipt": ("RolledBack.receipt", "Delivered.receipt", "Receipt.public"),
    "RecordChangeReserve": ("AtBuild.issue",),
    "RecordChangeActive": ("AtBuild.installed", "AtBuild.pair"),
    "RecordChangeReclaim": ("AtBuild.failed",),
    "RecordChangeComplete": ("AtBuild.rolled", "AtBuild.published"),
    "RecordChangeBuildSite": ("Progress.build_site",),
    "RecordChangePreparedCall": ("Recovery.EntryFallback.prepare_call", "Recovery.EndpointFallback.prepare_call"),
    "RecordChangeResidency": ("Rejoined.installed",),
    "RecordChangeFinalPath": ("Rejoined.rollback_path", "Rejoined.publication_path"),
    "RecordChangeDelivered": ("Issued.deliver",),
    "RecordChangeDenied": ("Recovery.EntryFallback.returned", "Recovery.EndpointFallback.returned"),
    "RecordChangeTrail": ("EntryRound.started", "EndpointRound.started", "Started.full_path",
                          "Started.failed_path", "Started.published_path"),
    "RecordChangeIssued": ("Issued.finish", "Issued.pair"),
    "RecordChangeInvoke": ("Reached.journal", "reached_pair"),
    "RecordChangeReach": ("Progress.sign", "Recovery.EntryFallback.sign", "Recovery.EndpointFallback.sign"),
    "RecordChangeFull": ("Recovery.Fallback.establish", "Recovery.EntryFallback.establish",
                         "Recovery.EndpointFallback.establish", "Recovery.entry_full", "Recovery.endpoint_full"),
    "RecordChangeFailure": ("Recovery.failed_setter", "Recovery.Failed.grant", "Recovery.failed_pair"),
    "RecordChangeRescue": ("Recovery.Loan.grant",),
    "RecordChangeTravel": ("Progress.route",),
    "RecordChangeSetterFrame": ("EntryRound.frame", "EndpointRound.frame"),
    "RecordChangeLaunch": ("EntryRound.launch", "EndpointRound.launch"),
    "RecordChangeRound": ("entry_rounds", "endpoint_rounds"),
    "RecordChangeOpening": ("Opening.start", "EntryLoan.ready", "EndpointLoan.ready"),
    "RecordChangeGate": ("AfterSave.entry_from_caller", "AfterSave.endpoint_from_caller"),
    "RecordChangeAcross": ("Saved.resident",),
    "RecordChangeResident": ("EntryAccess.Grant.rebase", "EndpointAccess.Grant.rebase"),
    "RecordChangeAppend": ("Publication.Done.appended",),
    "RecordChangeResume": ("Rejoined.branch",),
    "RecordChangeKeep": ("Pointers.trans", "entry_pointers", "endpoint_pointers", "entry_keeps", "endpoint_keeps"),
    "RecordChangeReturned": ("entry_returned", "endpoint_returned"),
    "RecordChangeAdvance": ("SetterReturn.advance",),
    "RecordChangeReport": ("Positioned.agree", "observations_public", "steps_bound"),
    "RecordChangeBegin": ("Saved.begin",),
    "RecordChangeSetup": ("AfterSave.entry", "AfterSave.endpoint"),
    "RecordChangeCarry": ("entry_retains", "endpoint_retains", "publish_retains", "build_retains"),
    "RecordChangeStack": ("Saved.frame", "adjust_retains"),
    "RecordChangeMount": ("mount_journal",),
    "RecordChangeDock": ("dock", "Dock.public", "Dock.returned"),
    "RecordChangeRejoin": ("Dock.rejoin", "signing_pair"),
    "RecordChangeEmitAccess": ("emit_length", "EmitAccess.establish"),
    "RecordChangeEmitRuns": ("Publication.record_length", "Publication.public"),
    "RecordChangePreserve": ("Saved.registers", "Saved.event"),
    "RecordChangeRuns": ("entry_runs", "endpoint_runs"),
    "RecordChangeEntryAccess": ("EntryAccess.establish",),
    "RecordChangeEndpointAccess": ("EndpointAccess.establish",),
    "RecordChangePrepare": ("prepare_entry", "prepare_endpoint"),
    "RecordChangePayload": ("entry_event", "endpoint_event"),
    "RecordChangeIncoming": ("Incoming.count_eq", "Incoming.table", "Incoming.valid", "entry_decision",
                             "endpoint_decision"),
    "RecordChangeRoute": ("enter_entry", "enter_endpoint"),
    "RecordChangeChoose": ("choose",),
    "RecordChangeRestore": ("Recovery.ready", "Recovery.Ready.entry", "Recovery.restored",
                            "Recovery.restore_pair", "Recovery.Restored.finish"),
    "RecordChangeSuccess": ("enter_emit", "successful_build"),
    "RecordChangeUndo": ("failed_build", "enter_restore"),
    "RecordChangeBuild": ("enter_build", "start_build", "build_journal"),
    "RecordChangeLayout": ("read_row", "entry_rows", "endpoint_rows", "entry_update", "endpoint_update"),
    "RecordChangeStage": ("slot_view", "count_view", "entry_staged", "endpoint_staged"),
    "RecordChangeBranch": ("status_decoded", "status_effect"),
    "RecordChangeDispatch": ("entry_pair", "endpoint_pair"),
    "RecordChangePublish": ("Publication.run", "publish_pair"),
    "RecordChangeRollback": ("copy_run", "copy_pair", "Copied.rollback"),
    "RecordChangeCopy": ("copy_completed",),
    "RecordChangePair": ("build_pair",),
    "RecordChangeUpdate": ("entry_completed", "endpoint_completed"),
    "RecordChangeEmit": ("cache", "emit_completed"),
}
CHANGE_CALLS = {
    "arm64": {
        **CHANGE_HELPERS,
        "RecordChangeLoaded": ("Installed.same", "Ticket.opening", "Updated.loaded"),
        "RecordChangeProgressive": ("Updated.failed", "Ticket.adjusted", "Ticket.sign_loaded", "Ticket.checked_loaded", "Ticket.restore_loaded"),
        "RecordChangeFollowing": ("Ticket.emit_loaded", "SignedCompletion.loaded", "Transaction.loaded"),
        "RecordChangeSpan": ("frame_enter", "frame_return", "Positioned.opening", "Positioned.closing"),
        "RecordChangeCoverage": ("Positioned.covered",),
        "RecordChangeScope": ("FrameRights.byte", "FrameRights.allowed", "protect", "Receipt.protected"),
        "RecordChangeChildren": ("Copied.safe", "Updated.safe", "SignedCompletion.safe", "Transaction.safe"),
        "RecordChangeCost": ("Updated.bound", "LastCall.bound", "SignedCompletion.bound", "Transaction.bound"),
        "RecordChangeSettle": ("AtBuild.reverted",),
        "RecordChangeSettlePair": ("AtBuild.settle_pair",),
        "RecordChangeProvision": ("Provision.resources",),
        "RecordChangeTicket": ("Ticket.signed_pair",),
        "RecordChangeTransact": ("Ticket.early", "Ticket.late"),
        "RecordChangeBoth": ("Ticket.entry_pair", "Ticket.endpoint_pair", "Ticket.transactions"),
        "RecordChangeReborrow": ("NestedRights", "AtBuild.emit_rights"),
        "RecordChangeRights": ("AccessFrame.canWrite", "AccessFrame.canExec", "AccessFrame.store",
                               "AccessFrame.stack", "AccessFrame.fetch", "AtBuild.rights"),
        "RecordChangeReclaim": ("RecoverySpace.grant", "AtBuild.failed"),
        "RecordChangeDelivered": ("Closing.after_emit", "Issued.deliver"),
        "RecordChangeReads": ("Reads.trans", "step_reads"),
        "RecordChangeAccess": ("entry_reads", "endpoint_reads"),
        "RecordChangeLaunch": (*CHANGE_HELPERS["RecordChangeLaunch"], "WritableSeq.kept"),
        "RecordChangeAcross": (*CHANGE_HELPERS["RecordChangeAcross"], "copy_reads"),
        "RecordChangeResident": (*CHANGE_HELPERS["RecordChangeResident"], "Resident.fetch",
                                 "Resident.canRead", "Resident.canWrite", "Resident.canExec"),
        "RecordChangeFetch": ("fetch_shape", "Installed.retained", "Installed.fetch"),
        "RecordChangeFinish": ("frame_slots", "finish_frame"),
        "RecordChangeBlocks": ("path_bound", "layout_exact", "block_decoded"),
        "RecordChangeTrace": ("event_cons", "call_events", "adjust_events", "entry_events", "dispatch_events"),
        "RecordChangeObserve": ("linear_length", "linear_member", "prepare_events", "endpoint_events",
                                "restore_events", "status_events", "skip_events", "move_events", "leave_events"),
        "RecordChangePublic": ("block_public",),
        "RecordChangeSelect": ("dispatch_effect", "endpoint_args", "entry_args"),
        "RecordChangeReturn": ("leave_effect", "skip", "restore_args"),
        "RecordChangeOpen": ("open_frame",),
        "RecordChangeSave": ("Opened.at_save", "at_save", "AtSave.entry", "AtSave.snapshot", "saved", "save_pair"),
        "RecordChangeCode": ("decoded", "call_decoded", "call_effect"),
        "RecordChangeAdjust": ("adjust_reg", "adjust_store", "adjust_effect", "adjust_bytes"),
    },
    "x86_64": {
        **CHANGE_HELPERS,
        "RecordChangeLoaded": ("Installed.same", "Ticket.opening", "Updated.loaded"),
        "RecordChangeProgressive": ("Updated.failed", "Ticket.adjusted", "Ticket.sign_loaded", "Ticket.checked_loaded", "Ticket.restore_loaded"),
        "RecordChangeFollowing": ("Ticket.emit_loaded", "SignedCompletion.loaded", "Transaction.loaded"),
        "RecordChangeCanonical": ("Receipt.accessible",),
        "RecordChangeSpan": ("pushed_view", "stack_view", "leave_view", "Positioned.opening", "Positioned.closing"),
        "RecordChangeCoverage": ("Positioned.covered",),
        "RecordChangeScope": ("FrameRights.byte", "FrameRights.allowed", "protect", "Receipt.protected"),
        "RecordChangeChildren": ("Copied.safe", "Updated.safe", "SignedCompletion.safe", "Transaction.safe"),
        "RecordChangeCost": ("Updated.bound", "LastCall.bound", "SignedCompletion.bound", "Transaction.bound"),
        "RecordChangeSettle": ("AtBuild.reverted",),
        "RecordChangeSettlePair": ("AtBuild.settle_pair",),
        "RecordChangeProvision": ("Provision.resources",),
        "RecordChangeTicket": ("Ticket.signed_pair",),
        "RecordChangeTransact": ("Ticket.early", "Ticket.late"),
        "RecordChangeBoth": ("Ticket.entry_pair", "Ticket.endpoint_pair", "Ticket.transactions"),
        "RecordChangeFailure": (*CHANGE_HELPERS["RecordChangeFailure"],
                                "Recovery.entry_forward", "Recovery.endpoint_forward"),
        "RecordChangeResident": (*CHANGE_HELPERS["RecordChangeResident"], "text_bytes"),
        "RecordChangeFetch": ("fetch_shape", "Installed.retained", "Installed.fetch"),
        "RecordChangeFinish": ("finish_frame",),
        "RecordChangeBlocks": ("path_bound", "layout_exact", "block_decoded"),
        "RecordChangeTrace": ("call_events", "adjust_events", "dispatch_events", "status_events",
                              "endpoint_events", "restore_events", "entry_events", "arg_events"),
        "RecordChangeFrameTrace": ("exit_public", "reserve_public"),
        "RecordChangePublic": ("prepare_public", "block_public"),
        "RecordChangeBuild": (*CHANGE_HELPERS["RecordChangeBuild"], "outside_push"),
        "RecordChangeSelect": ("select_decoded", "compare_effect", "dispatch_effect", "endpoint_args", "entry_args"),
        "RecordChangeReturn": ("exit_ops", "tail_decoded", "leave_effect", "skip", "restore_args"),
        "RecordChangeOpen": ("open_decoded", "open_frame"),
        "RecordChangeSave": ("Opened.at_save", "at_save", "AtSave.entry", "AtSave.snapshot", "saved", "save_pair"),
        "RecordChangeCode": ("linked", "call_decoded", "call_effect"),
        "RecordChangeAdjust": ("adjust_decoded", "adjust_effect", "adjust_bytes"),
    },
    "riscv64": {
        **CHANGE_HELPERS,
        "RecordChangeEager": ("setter_eager", "PreparedCall.eager"),
        "RecordChangeChildren": ("Copied.safe", "Updated.safe", "CopyExit.safe", "Settled.safe", "Transaction.safe"),
        "RecordChangeScope": ("ScheduledLocal.within", "Runtime.localRun.within", "Runtime.callRun.within"),
        "RecordChangeCoverage": ("Updated.starting", "SignedPrefix.sign", "InvokeRun.rollback", "InvokeRun.published"),
        "RecordChangeConfined": ("confined_decrement", "confined_exit", "FailureRun.confined", "Settled.confined", "Transaction.confined", "Execution.safe"),
        "RecordChangeCost": ("Updated.bound", "CopyExit.bound", "Settled.bound", "SignedCompletion.bound", "Transaction.bound"),
        "RecordChangeProvision": ("Provision.restore_native", "Provision.emit_native"),
        "RecordChangeSettle": ("AtBuild.restore_grant", "AtBuild.reverted"),
        "RecordChangeEmitting": ("AtBuild.emitting", "AtBuild.emitted", "Issued.pair_at"),
        "RecordChangeSettlePair": ("AtBuild.settle_pair",),
        "RecordChangeTicket": ("Ticket.reopen", "Ticket.signed_pair"),
        "RecordChangeEarly": ("Ticket.early_steps", "Ticket.early"),
        "RecordChangeTransact": ("PrefixRun.signed", "PrefixRun.short"),
        "RecordChangeEntryPair": ("Ticket.entry_steps", "Ticket.entry_pair"),
        "RecordChangeEndpointPair": ("Ticket.endpoint_steps", "Ticket.endpoint_pair"),
        "RecordChangeBoth": ("Ticket.transactions", "Caller.execute_pair", "Execution.result"),
        "RecordChangePermit": ("Running.read", "Running.write", "Running.select_native"),
        "RecordChangeDispatchRun": ("Running.entry_native", "Running.endpoint_native"),
        "RecordChangeResumption": ("Running.frame", "EntryRound.resumed", "EndpointRound.resumed"),
        "RecordChangeMotion": ("Running.check", "Running.count", "Running.restore_native", "Running.build_native", "Running.emit_native"),
        "RecordChangeSignedNative": ("PreparedCall.invoke", "AtBuild.resume_native"),
        "RecordChangeNativeTail": ("Running.status_native", "AtBuild.continue_native", "Running.finish_native", "Running.done_native"),
        "RecordChangeNative": ("LogicalLocalPath.resident", "args_eager", "Segment.fixed", "Running.block", "Running.call", "Running.resume"),
        "RecordChangeInitial": ("Admitted.enter", "Entered.resume", "mapped_frame"),
        "RecordChangeProjection": ("registers_populated", "project", "copy_projection"),
        "RecordChangeMapped": ("entry_projection", "endpoint_projection", "emit_projection"),
        "RecordChangeRound": (*CHANGE_HELPERS["RecordChangeRound"], "SameCall.save",
                              "EntryRound.returned", "EndpointRound.returned"),
        "RecordChangeFetch": ("fetch_shape", "Installed.bits", "Installed.code"),
        "RecordChangeReturned": (*CHANGE_HELPERS["RecordChangeReturned"], "returned_registers"),
        "RecordChangeFinish": ("saved_slot", "restored_abi", "StackSaved.slots", "finish_frame"),
        "RecordChangeDock": (*CHANGE_HELPERS["RecordChangeDock"], "toBuild_saved"),
        "RecordChangeBlocks": ("path_bound", "layout_exact", "first_site"),
        "RecordChangeTrace": ("Segment.data", "Segment.public", "Segment.execution"),
        "RecordChangeLocal": ("virtual_local", "ScheduledLocal.nativeEffects", "LogicalLocalPath.scheduled"),
        "RecordChangeLoader": ("site_fetch_bytes", "CallerCode.retained", "CallerCode.after", "CallerCode.single",
                               "follow_path", "follow_slice"),
        "RecordChangeSegments": ("ending_path", "Segment.checked", "Segment.path", "Segment.observations",
                                 "sequence_execution"),
        "RecordChangePublic": ("block_public", "Segment.run", "call_run"),
        "RecordChangePrepare": (*CHANGE_HELPERS["RecordChangePrepare"], "saved_registers"),
        "RecordChangeSelect": ("select_decoded", "dispatch_effect", "endpoint_args", "entry_args"),
        "RecordChangeReturn": ("exit_ops", "tail_decoded", "exit_effect", "skip", "restore_args"),
        "RecordChangeOpen": ("supported", "open_decoded", "open_frame"),
        "RecordChangeSave": ("preserved", "at_save", "AtSave.entry", "AtSave.snapshot", "saved", "save_pair"),
        "RecordChangeAdjust": ("adjust_decoded", "adjust_ready", "adjust_effect", "adjust_bytes"),
        "RecordChangeCode": ("image_bytes", "encoding_at", "decoded"),
        "RecordChangePreparedCall": (*CHANGE_HELPERS["RecordChangePreparedCall"], "Opening.retains"),
        "RecordChangeCall": ("member", "location", "shape", "retired", "scheduled"),
    },
}


RECORD_CALLS = {
    "arm64": {
        "RecordChangeNested": ("NestedBuild.protect",),
        "RecordReport": ("tail_ticks_public", "report_public", "Observed.first_return"),
        "RecordSafety": ("Observed.safe", "Observed.race_free", "Observed.no_effects"),
        "RecordWrapperCoverage": ("Opening.covered", "Observed.covered"),
        "RecordFrameCoverage": ("incoming_covered", "ReturnPath.covered"),
        "RecordSiteCoverage": ("Front.covered", "Produced.covered", "SignRetired.covered", "Produced.release_covered", "Closing.covered"),
        "RecordRoundCoverage": ("FieldRun.setup_covered", "Round.covered", "Rounds.covered"),
        "RecordWrapperScope": ("Covered.byte", "LocalLoans.data_byte", "BlockCovered.allowed", "BlockCovered.append", "metadata_covered", "covered_add", "covered_self"),
        "RecordCryptoEvents": ("Front.digest_access", "Execution.crypto"),
        "RecordHelperEvents": ("Allowed.append", "EventsSafe.allowed", "Rounds.helpers", "PayloadRun.helpers", "RecordTail.helpers", "Execution.helpers"),
        "RecordLeafAccess": ("EncodedSequence.access", "EncodedHeader.access", "EncodedField.access", "Transfer.access"),
        "RecordLeafLoans": ("Started.access", "FieldRun.access", "ListRun.access", "Sealed.access", "AppendRun.access", "Produced.publish_access"),
        "RecordGuarantees": ("Observed.guarantees", "Resources.witness"),
        "RecordPlatform": ("ListRun.platform", "AppendRun.platform", "HashRun.platform", "Front.platform", "Produced.platform", "Publication.platform", "RecordTail.platform", "status_platform", "Execution.platform"),
        "RecordLeafPlatform": ("uint_platform", "header_platform", "bytes_platform", "Transfer.platform", "child_platform", "branch_platform", "FieldRun.platform", "Rounds.platform", "PayloadRun.platform"),
        "RecordConfidential": ("Resources.observed",),
        "RecordObserved": ("Observed.execution",),
        "RecordClosing": ("RecordTail.closing",),
        "RecordStoreEvents": ("zero_events", "store_sites_public", "Produced.store_point"),
        "RecordTailEvents": ("Produced.sites_public",),
        "RecordFrontEvents": ("Front.sites_public",),
        "RecordOpening": ("PayloadRun.opening", "Opening.public"),
        "RecordLoopEvents": ("table_events", "loop_start", "loop_view"),
        "RecordStartEvents": ("load_events", "jump_event", "prepared_effect", "incoming_view"),
        "RecordRunFrame": ("Execution.frame",),
        "RecordFootprint": ("SignPosition.writes", "record_footprint"),
        "RecordRunBound": ("tail_limit", "status_limit", "Execution.bound"),
        "RecordFrontBound": ("Front.bound",),
        "RecordTailBound": ("Publication.bound", "RecordTail.bound"),
        "RecordPayloadBound": ("PayloadRun.bound", "Enclosed.bound"),
        "RecordRun": ("Resources.paired", "Resources.run"),
        "RecordPath": ("pair_across", "Execution.exit_path", "Public.work"),
        "RecordFront": ("Resources.front", "Resources.decline", "Front.public"),
        "RecordBefore": ("BeforeAssets.separate", "BeforeAssets.seed", "BeforeAssets.payload"),
        "RecordSignerExit": ("AtSigner.returned", "AtSigner.readable_pair"),
        "RecordAfterRights": ("sign_buffer_rights", "sign_publication_rights", "AfterAssets.retained"),
        "RecordTextRights": ("TextRights.fetch", "ResidentCall.text", "sign_text_rights"),
        "RecordSignSchedule": ("schedule_readable", "sign_pair_readable"),
        "RecordSignSerial": ("rejected_rights", "serial_pair"),
        "RecordSignOutput": ("return_reads", "output_rights"),
        "RecordTailEntry": ("AfterAssets.updated", "AfterAssets.octet_entry", "AfterAssets.body_entry", "Resumption.tail"),
        "RecordPublishEntry": ("PublicationAssets.updated", "PublicationAssets.loan"),
        "RecordContentEntry": ("SignGrant.buffer_access", "PayloadRun.enclose"),
        "RecordLocalCalls": ("BufferAccess.updated", "BufferAccess.header", "BufferAccess.signature_window", "copy_admission", "BufferAccess.body"),
        "RecordResident": ("ResidentCall.transport", "ResidentCall.updated"),
        "RecordContentTrace": ("Enclosed.public", "Enclosed.hash_public"),
        "RecordToSigner": ("Enclosed.reach",),
        "RecordDigestAssets": ("DigestAssets.port", "DigestPosition.entry"),
        "RecordDigestPosition": ("Enclosed.digest_position", "DigestPosition.inside"),
        "RecordMountedEntry": ("Enclosed.mounted",),
        "RecordHashStorage": ("Enclosed.sign_storage",),
        "RecordStartStorage": ("Started.storage", "PayloadRun.storage"),
        "RecordMounted": ("SignPosition.local_address", "SignPosition.image_state", "Mounted.table", "Mounted.grants", "Mounted.images"),
        "RecordReturnPath": ("Saved.exit_access", "ExitPoint.return_path", "ReturnPath.public"),
        "RecordTailRun": ("Resumption.complete",),
        "RecordTail": ("RecordTail.public",),
        "RecordSignConnect": ("Enclosed.to_signer",),
        "RecordSignNative": ("AtSigner.retired", "SignRetired.public", "AtSigner.pair"),
        "RecordSignedRun": ("Resumption.produce", "Resumption.finish"),
        "RecordResumption": ("Issued.retire", "Resumption.failed", "Resumption.success"),
        "RecordSignHold": ("Held.live", "Held.protected", "HashRun.launch"),
        "RecordSignInvocation": ("SignPosition.front", "SignPosition.invocation"),
        "RecordSignLoader": ("SignGrant.constant_read", "SignPosition.literal_clear", "SignPosition.loader"),
        "RecordSignGrant": ("order_slice", "SignGrant.clear", "SignPosition.initial"),
        "RecordSignSite": ("HashRun.sign_position", "SignPosition.protect", "SignPosition.saved"),
        "RecordSignPosition": ("SignPosition.key_eq", "SignPosition.message_eq", "SignPosition.output_eq", "SignPosition.private_window", "SignPosition.frame_window", "SignPosition.work_window", "SignPosition.frame_inside", "SignPosition.work_inside", "SignPosition.area", "SignPosition.caller"),
        "RecordPayloadRun": ("Started.run_payload", "PayloadRun.public", "PayloadRun.outcome", "PayloadRun.reject"),
        "RecordSavedSign": ("Issued.saved",),
        "RecordSavedHash": ("skip_stack", "Enclosed.saved_hash"),
        "RecordSavedUpdate": ("saved_off", "Started.saved", "Saved.keep", "Saved.local_write", "Saved.record_write"),
        "RecordFinalUpdate": ("Produced.final_update",),
        "RecordBuiltUpdate": ("Enclosed.local_write", "Produced.local_write"),
        "RecordBodyUpdate": ("ListRun.local_write", "AppendRun.local_write", "Seal.local_write"),
        "RecordLoopUpdate": ("FieldRun.local_write", "Round.local_write", "Rounds.local_write"),
        "RecordEpilogue": ("exit_observations", "exit_public"),
        "RecordRestore": ("Saved.slots", "ExitPoint.restore"),
        "RecordRelease": ("Publication.public",),
        "RecordFinish": ("Produced.finish", "ExitPoint.sign_error", "ExitPoint.too_long", "Produced.publish_args"),
        "RecordProduced": ("produce", "Produced.public"),
        "RecordEnclosed": ("Measured.enclose", "Enclosed.digest", "Enclosed.issue"),
        "RecordStartRun": ("start_record", "Started.payload"),
        "RecordMeasure": ("encode_payload",),
        "RecordLoopFrame": ("FieldRun.state_kept", "Round.state_kept", "Rounds.state_kept"),
        "RecordSealed": ("ListRun.seal", "Sealed.assemble"),
        "RecordAfterSign": ("Issued.resume",),
        "RecordIssue": ("HashRun.issue", "Issued.public"),
        "RecordHashRun": ("hash_run", "HashRun.public"),
        "RecordContent": ("ListRun.append_content", "AppendRun.digest"),
        "RecordListRun": ("list_run", "ListRun.public"),
        "RecordAppend": ("append_run", "AppendRun.public"),
        "RecordExit": ("pop_effect", "exit_effect"),
        "RecordFinal": ("final_guard", "final_commit"),
        "RecordSeal": ("signature_position", "seal_run", "Seal.public"),
        "RecordSignature": ("SignaturePosition.bytes", "SignaturePosition.entry", "SignaturePosition.run"),
        "RecordPublishArgs": ("store_length", "publish_call", "publish_events"),
        "RecordStatus": ("normalized", "status_branch", "status_events"),
        "RecordCryptoArgs": ("digest_call", "digest_args", "digest_events", "sign_call", "sign_args", "sign_events", "signature_call", "signature_args", "signature_events"),
        "RecordCopies": ("CopyLoan.invoke", "CopyLoan.body", "CopyLoan.publish"),
        "RecordCopyLoan": ("CopyLoan.entry",),
        "RecordBodyArgs": ("body_args", "body_call", "body_events"),
        "RecordTransfer": ("transfer", "Transfer.public"),
        "RecordSeed": ("SeedGrant.entry", "seed_fields"),
        "RecordListArgs": ("list_args", "ListArgs.position", "list_call", "list_events"),
        "RecordList": ("HeaderPosition.extent", "HeaderPosition.entry", "HeaderPosition.run"),
        "RecordGuardTrace": ("payload_events", "record_events"),
        "RecordGuard": ("sub_reg", "payload_guard", "record_guard"),
        "RecordPublic": ("FieldRun.setup", "advance_observations", "FieldRun.advance", "Round.public", "Rounds.public"),
        "RecordRound": ("LoopHead.round", "Round.bound", "encode_fields", "Rounds.bound"),
        "RecordStage": ("field_execution", "FieldStage.run", "FieldRun.bound", "FieldRun.public"),
        "RecordGrant": ("LoopGrant.write", "LoopGrant.read_size", "LoopGrant.window"),
        "RecordAdvance": ("counter_zero", "forward_effect", "begin_head", "next_head"),
        "RecordWindow": ("FieldArgs.position", "FieldPosition.sizes", "FieldPosition.entry", "FieldPosition.run"),
        "RecordArgs": ("table_effect", "read_length", "field_args"),
        "RecordHash": ("digest_run",),
        "RecordWrite": ("EncodedSequence.project", "EncodedHeader.project", "EncodedField.project"),
        "RecordHeader": ("encode_header", "header_trace"),
        "RecordRead": ("octets_read", "part_bytes", "encode_part"),
        "RecordField": ("encode_field", "field_trace"),
        "RecordLink": ("at_sequence", "AtSequence.same", "AtSequence.encode"),
        "RecordSequence": ("encode_sequence", "sequence_trace"),
        "RecordEntry": ("open_frame", "read_word"),
        "RecordBytes": ("signature_encoding", "signature_access"),
        "RecordPair": ("response", "sign_pair"),
        "RecordCode": ("linked", "decoded"),
        "RecordCall": ("call_decoded", "call_effect"),
    },
    "x86_64": {
        "RecordChangeNested": ("NestedBuild.protect",),
        "RecordReport": ("tail_ticks_public", "report_public", "Observed.first_return"),
        "RecordSafety": ("Observed.safe", "Observed.race_free", "Observed.no_effects"),
        "RecordWrapperCoverage": ("Opening.covered", "Observed.covered"),
        "RecordFrameCoverage": ("pushed_view", "popped_view", "stack_view", "leave_view", "incoming_covered", "ReturnPath.covered"),
        "RecordSiteCoverage": ("Front.covered", "Produced.covered", "SignRetired.covered", "Produced.release_covered", "Closing.covered"),
        "RecordRoundCoverage": ("FieldRun.setup_covered", "Round.covered", "Rounds.covered"),
        "RecordWrapperScope": ("Covered.byte", "LocalLoans.data_byte", "BlockCovered.allowed", "BlockCovered.append", "metadata_covered", "covered_add", "covered_self"),
        "RecordCryptoEvents": ("Front.digest_access", "Execution.crypto"),
        "RecordHelperEvents": ("Allowed.append", "EventsSafe.allowed", "Rounds.helpers", "PayloadRun.helpers", "RecordTail.helpers", "Execution.helpers"),
        "RecordLeafAccess": ("EncodedSequence.access", "EncodedHeader.access", "EncodedField.access", "Transfer.access"),
        "RecordGuarantees": ("Observed.guarantees", "Resources.witness"),
        "RecordPlatform": ("ListRun.platform", "AppendRun.platform", "HashRun.platform", "Front.platform", "Produced.platform", "Publication.platform", "RecordTail.platform", "status_platform", "Execution.platform"),
        "RecordLeafPlatform": ("local_platform", "locate_platform", "branch_platform", "Transfer.platform", "FieldRun.platform", "Rounds.platform", "PayloadRun.platform"),
        "RecordConfidential": ("Resources.observed",),
        "RecordObserved": ("Observed.execution",),
        "RecordClosing": ("RecordTail.closing",),
        "RecordStoreEvents": ("zero_events", "store_sites_public", "Produced.store_point"),
        "RecordTailEvents": ("Produced.sites_public",),
        "RecordFrontEvents": ("Front.sites_public",),
        "RecordOpening": ("PayloadRun.opening", "Opening.public"),
        "RecordLoopEvents": ("incoming_public", "loop_end", "loop_view"),
        "RecordStartEvents": ("reserve_public", "parent_append", "arg_observations", "incoming_view"),
        "RecordRunFrame": ("Execution.frame",),
        "RecordFootprint": ("SignPosition.writes", "record_footprint"),
        "RecordRunBound": ("tail_limit", "status_limit", "Execution.bound"),
        "RecordFrontBound": ("Front.bound",),
        "RecordTailBound": ("Publication.bound", "RecordTail.bound"),
        "RecordPayloadBound": ("PayloadRun.bound", "Enclosed.bound"),
        "RecordRun": ("Resources.paired", "Resources.run"),
        "RecordPath": ("pair_across", "Execution.exit_path", "Public.work"),
        "RecordFront": ("Resources.front", "Resources.decline", "Front.public"),
        "RecordBefore": ("BeforeAssets.separate", "entry_direction", "BeforeAssets.loop", "BeforeAssets.seed", "BeforeAssets.payload"),
        "RecordAfterRights": ("ResidentCall.retained", "AfterAssets.retained", "AtSigner.returned"),
        "RecordTailEntry": ("AfterAssets.updated", "AfterAssets.octet_entry", "AfterAssets.body_entry", "Resumption.tail"),
        "RecordPublishEntry": ("PublicationAssets.updated", "PublicationAssets.loan"),
        "RecordContentEntry": ("list_direction", "body_direction", "ListRun.direction", "BufferAccess.list_entry", "BufferAccess.body_entry", "PayloadRun.enclose"),
        "RecordLocalCalls": ("SignGrant.buffer_access", "BufferAccess.header", "BufferAccess.signature_window", "copy_admission"),
        "RecordResident": ("ResidentCall.transport", "ResidentCall.updated", "ResidentCall.entered", "SignGrant.slot"),
        "RecordContentTrace": ("Enclosed.public", "Enclosed.hash_public"),
        "RecordToSigner": ("Enclosed.reach",),
        "RecordDigestAssets": ("DigestPosition.link_inside", "DigestPosition.entry"),
        "RecordDigestPosition": ("caller_slot", "Enclosed.digest_position", "DigestPosition.inside"),
        "RecordMountedEntry": ("Enclosed.mounted",),
        "RecordHashStorage": ("HashRun.stable_bytes", "stable_view", "Enclosed.sign_storage"),
        "RecordStartStorage": ("byteView_rights", "Started.storage", "PayloadRun.storage"),
        "RecordMounted": ("SignPosition.local_address", "SignPosition.image_state", "Mounted.table", "Mounted.grants", "Mounted.images"),
        "RecordReturnPath": ("ExitPoint.return_path", "ReturnPath.public"),
        "RecordTailRun": ("Resumption.complete",),
        "RecordTail": ("RecordTail.public",),
        "RecordSignConnect": ("Enclosed.to_signer",),
        "RecordSignNative": ("AtSigner.retired", "SignRetired.public", "AtSigner.pair"),
        "RecordSignedRun": ("Resumption.produce", "Resumption.finish"),
        "RecordResumption": ("Issued.retire", "Resumption.failed", "Resumption.success"),
        "RecordSignHold": ("Held.live", "Held.protected", "HashRun.launch"),
        "RecordSignInvocation": ("SignPosition.front", "SignPosition.invocation"),
        "RecordSignLoader": ("SignGrant.constant_read", "SignPosition.literal_clear", "SignPosition.loader"),
        "RecordSignGrant": ("order_slice", "SignGrant.clear", "SignPosition.initial"),
        "RecordSignSite": ("HashRun.sign_position", "SignPosition.protect", "SignPosition.saved"),
        "RecordSignPosition": ("SignPosition.key_eq", "SignPosition.message_eq", "SignPosition.output_eq", "SignPosition.private_window", "SignPosition.frame_window", "SignPosition.work_window", "SignPosition.frame_inside", "SignPosition.work_inside", "SignPosition.area", "SignPosition.caller"),
        "RecordPayloadRun": ("Started.run_payload", "PayloadRun.public", "PayloadRun.outcome", "PayloadRun.reject"),
        "RecordSavedSign": ("Issued.saved",),
        "RecordSavedHash": ("skip_stack", "Enclosed.saved_hash"),
        "RecordSavedUpdate": ("saved_off", "Started.saved", "Saved.keep", "Saved.local_write", "Saved.record_write"),
        "RecordFinalUpdate": ("Produced.final_update",),
        "RecordBuiltUpdate": ("Enclosed.local_write", "Produced.local_write"),
        "RecordBodyUpdate": ("ListRun.local_write", "AppendRun.local_write", "Seal.local_write"),
        "RecordLoopUpdate": ("return_write", "FieldRun.local_write", "Round.local_write", "Rounds.local_write"),
        "RecordEpilogue": ("exit_public",),
        "RecordRestore": ("Saved.slots", "ExitPoint.restore"),
        "RecordRelease": ("Publication.public",),
        "RecordFinish": ("Produced.finish", "ExitPoint.sign_error", "ExitPoint.too_long", "Produced.publish_args"),
        "RecordProduced": ("produce", "Produced.public"),
        "RecordEnclosed": ("Measured.enclose", "Enclosed.digest", "Enclosed.issue"),
        "RecordStartRun": ("start_record", "Started.payload"),
        "RecordMeasure": ("encode_payload",),
        "RecordLoopFrame": ("FieldRun.state_kept", "Round.state_kept", "Rounds.state_kept"),
        "RecordSealed": ("ListRun.seal", "Sealed.assemble"),
        "RecordAfterSign": ("Issued.resume",),
        "RecordIssue": ("HashRun.issue", "Issued.public"),
        "RecordHashRun": ("hash_link", "hash_run", "HashRun.public"),
        "RecordContent": ("ListRun.append_content", "AppendRun.digest"),
        "RecordListRun": ("list_return", "list_run", "ListRun.public"),
        "RecordAppend": ("append_return", "append_run", "AppendRun.public"),
        "RecordExit": ("leave_effect", "exit_ops"),
        "RecordFinal": ("success_decode", "success_step", "final_guard", "final_commit"),
        "RecordSeal": ("signature_position", "seal_run", "Seal.public"),
        "RecordSignature": ("SignaturePosition.bytes", "SignaturePosition.entry", "SignaturePosition.run"),
        "RecordCommit": ("record_saved", "copy_kept", "publish_run"),
        "RecordPublishArgs": ("publish_decode", "publish_args", "publish_call", "publish_events"),
        "RecordStatus": ("compact_status", "key_compare", "key_adjust", "normalized", "key_test", "status_branch", "status_events", "status_decode"),
        "RecordCryptoArgs": ("crypto_decode", "digest_call", "digest_args", "digest_events", "sign_call", "sign_args", "sign_events", "signature_call", "signature_args", "signature_events"),
        "RecordCopies": ("CopyLoan.invoke", "CopyLoan.body", "CopyLoan.publish"),
        "RecordCopyLoan": ("CopyLoan.entry",),
        "RecordBodyArgs": ("body_decode", "body_args", "body_call", "body_events"),
        "RecordTransfer": ("copy_read", "copy_write", "transfer", "Transfer.public"),
        "RecordSeed": ("SeedGrant.entry", "seed_fields"),
        "RecordListArgs": ("list_decode", "list_args", "ListArgs.position", "list_call", "list_events"),
        "RecordList": ("HeaderPosition.extent", "HeaderPosition.entry", "HeaderPosition.run"),
        "RecordGuardTrace": ("payload_events", "record_events"),
        "RecordGuard": ("guard_decode", "payload_guard", "record_guard"),
        "RecordPublic": ("gate_events", "locate_events", "advance_events", "FieldRun.setup", "Round.public", "Rounds.public"),
        "RecordRound": ("Head.round", "Round.bound", "encode_fields", "Rounds.bound"),
        "RecordStage": ("Head.keep", "Head.field", "FieldRun.bound", "FieldRun.public"),
        "RecordCall": ("scale_platform", "checked", "enter_effect", "replay"),
        "RecordGrant": ("keep_image", "LoopGrant.window", "LoopGrant.after", "args_direction"),
        "RecordAdvance": ("index_effect", "compare_effect", "gate_effect", "locate_effect", "advance_effect"),
        "RecordBranch": ("loop_decode", "product"),
        "RecordPush": ("push_preserves", "FieldArgs.position"),
        "RecordArgs": ("args_decode", "field_args"),
        "RecordWindow": ("FieldPosition.sizes", "FieldPosition.entry", "FieldPosition.run"),
        "RecordHash": ("digest_run",),
        "RecordWrite": ("write_projection", "EncodedSequence.project", "EncodedHeader.project", "EncodedField.project"),
        "RecordHeader": ("encode_header", "header_trace"),
        "RecordRead": ("octets_read", "part_bytes", "encode_part"),
        "RecordField": ("encode_field", "field_trace"),
        "RecordLink": ("at_sequence", "AtSequence.same", "AtSequence.encode"),
        "RecordSequence": ("encode_sequence", "sequence_trace"),
        "RecordEntry": ("entry_decode", "entry_effect"),
        "RecordBytes": ("signature_encoding", "signature_access"),
        "RecordPair": ("response", "sign_pair"),
        "RecordCode": ("linked",),
    },
    "riscv64": {
        "RecordChangeNested": ("Observed.nested_safe", "NestedBuild.entry", "NestedBuild.protect"),
        "RecordSafety": ("accesses_public", "Observed.safe", "Observed.race_free", "Observed.first_return"),
        "RecordTailCoverage": ("StoreSeen.covered", "ProductionSeen.covered", "Closing.covered", "closing_public"),
        "RecordCryptoEvents": ("HashRun.covered", "SignRetired.covered"),
        "RecordRoundCoverage": ("Dispatch.covered", "BeforeAssets.fetch", "FieldRun.covered", "Round.covered", "Rounds.covered", "Opening.covered"),
        "RecordLeafAccess": ("ScheduledLocal.within", "Covered.join", "Covered.flat", "Visible.granules", "EncodedSequence.covered", "EncodedHeader.covered", "EncodedField.covered", "Transfer.covered"),
        "RecordGuarantees": ("Observed.guarantees", "Resources.witness"),
        "RecordPlatform": ("Prefix.native", "Front.native", "Produced.native", "Publication.native", "RecordTail.native", "Execution.platform"),
        "RecordConfidential": ("Resources.observed",),
        "RecordObserved": ("Observed.execution",),
        "RecordClosing": ("RecordTail.closing",),
        "RecordStoreEvents": ("zero_events", "store_sites_public", "store_point"),
        "RecordTailEvents": ("tail_sites_public",),
        "RecordFrontEvents": ("Enclosed.sites_public",),
        "RecordOpening": ("PayloadRun.opening", "index_view", "Opening.public"),
        "RecordRunFrame": ("Front.retained", "Execution.frame"),
        "RecordFootprint": ("SignPosition.writes", "record_footprint"),
        "RecordRunBound": ("suffix_lengths", "tail_limit", "status_limit", "Execution.bound"),
        "RecordFrontBound": ("HashRun.ticks", "prefix_lengths", "Front.bound"),
        "RecordTailBound": ("Publication.bound", "RecordTail.bound"),
        "RecordPayloadBound": ("PayloadRun.bound", "Enclosed.bound"),
        "RecordRun": ("Resources.paired", "Resources.run"),
        "RecordPath": ("SignRetired.finish", "Finish.public", "Execution.exit_path"),
        "RecordFront": ("Resources.front", "Resources.decline", "Front.public"),
        "RecordBefore": ("BeforeAssets.separate", "BeforeAssets.seed", "BeforeAssets.payload"),
        "RecordContentEntry": ("PayloadRun.enclose", "Resumption.tail"),
        "RecordSignatureEntry": ("HelperPlatform.sig_loan", "signature_site", "HelperPlatform.signature"),
        "RecordCopyEntry": ("Exclusive.region", "HelperPlatform.copy", "HelperPlatform.body", "HelperPlatform.publish"),
        "RecordLocalCalls": ("Ready.registers", "HelperImages.head_seen", "HelperPlatform.header"),
        "RecordResident": ("helper_sites", "header_site", "copy_site", "HelperImages.read", "HelperImages.list", "HelperImages.code"),
        "RecordContentTrace": ("Enclosed.public", "Enclosed.hash_public"),
        "RecordToSigner": ("Enclosed.reach",),
        "RecordDigestAssets": ("DigestPosition.loans", "DigestPosition.entry"),
        "RecordDigestFrame": ("DigestPosition.layout_eq", "DigestCopy.port", "Ready.hash_platform", "DigestPosition.geometry", "DigestPosition.slots"),
        "RecordKeccakAssets": ("DigestPosition.project", "KeccakAssets.port", "KeccakAssets.access"),
        "RecordKeccakRegions": ("DigestPosition.frame", "DigestPosition.wrapper", "DigestPosition.memory", "keccak_stack_inside", "message_stored", "KeccakRegions.valid_call", "KeccakRegions.outer"),
        "RecordDigestPosition": ("Enclosed.digest_position", "DigestPosition.inside"),
        "RecordMountedEntry": ("retained_sail_text", "Enclosed.mounted"),
        "RecordHashStorage": ("Enclosed.sign_storage",),
        "RecordStartStorage": ("saved_bytes_readable", "Started.storage", "PayloadRun.storage"),
        "RecordMounted": ("SignPosition.local_address", "SignPosition.image_state", "Mounted.table", "Mounted.grants", "Mounted.images"),
        "RecordReturnPath": ("ExitPoint.return_path", "ReturnPath.public"),
        "RecordTailRun": ("Resumption.complete",),
        "RecordTail": ("RecordTail.public",),
        "RecordSignConnect": ("Enclosed.to_signer",),
        "RecordSignNative": ("SignRetired.public", "AtSigner.pair"),
        "RecordSignRetire": ("Issued.retired",),
        "RecordSignMachine": ("Issued.dispatch", "SignImages.live", "SignPosition.text", "Issued.position", "Issued.ready"),
        "RecordResumeHash": ("CallerCode.kept", "Ready.text", "HashRun.ready"),
        "RecordSignedRun": ("Resumption.produce", "Resumption.finish"),
        "RecordResumption": ("Issued.retire", "Resumption.failed", "Resumption.success"),
        "RecordSignHold": ("Held.live", "Held.protected", "HashRun.launch"),
        "RecordSignInvocation": ("SignPosition.front", "SignPosition.invocation", "SignImages.loaded"),
        "RecordSignLoader": ("SignGrant.constant_read", "SignPosition.literal_clear", "SignPosition.loader", "half_address"),
        "RecordSignGrant": ("order_slice", "SignGrant.clear", "SignPosition.initial"),
        "RecordSignSite": ("HashRun.sign_position", "SignPosition.protect", "SignPosition.saved"),
        "RecordSignPosition": ("SignPosition.key_eq", "SignPosition.message_eq", "SignPosition.output_eq", "SignPosition.private_window", "SignPosition.frame_window", "SignPosition.work_window", "SignPosition.frame_inside", "SignPosition.work_inside", "SignPosition.area", "SignPosition.caller"),
        "RecordPayloadRun": ("Started.run_payload", "PayloadRun.public", "PayloadRun.outcome", "PayloadRun.reject"),
        "RecordSavedSign": ("Issued.saved",),
        "RecordSavedHash": ("skip_stack", "Enclosed.saved_hash"),
        "RecordSavedUpdate": ("saved_off", "saved_start", "Saved.keep", "Saved.local_write", "Saved.record_write"),
        "RecordFinalUpdate": ("Produced.final_update",),
        "RecordBuiltUpdate": ("Enclosed.local_write", "Produced.local_write"),
        "RecordBodyUpdate": ("ListRun.local_write", "AppendRun.local_write", "Seal.local_write"),
        "RecordLoopUpdate": ("FieldRun.local_write", "Round.local_write", "Rounds.local_write"),
        "RecordPassive": ("InPlace.payload_guard", "InPlace.record_guard", "InPlace.status", "InPlace.publish", "InPlace.success", "Publication.registers", "Enclosed.registers"),
        "RecordCallRegisters": ("InPlace.opened", "EncodedSequence.registers", "ListRun.registers", "Transfer.registers", "AppendRun.registers", "HashRun.registers", "Issued.registers", "Sealed.registers", "Produced.registers"),
        "RecordRegisters": ("InPlace.lift", "InPlace.gate", "InPlace.locate", "InPlace.advance", "FieldRun.registers", "Round.registers", "Rounds.registers"),
        "RecordEpilogue": ("ending_path", "exit_ending", "exit_data", "exit_path", "exit_public", "ExitPoint.scheduled"),
        "RecordRestore": ("restored_abi", "Saved.slots", "ExitPoint.restore"),
        "RecordRelease": ("PublishArgs.regs", "Produced.stack", "Publication.public"),
        "RecordStore": ("Ready.update", "Ready.stored", "Ready.publish_dispatch", "Ready.copied"),
        "RecordFinish": ("Produced.finish", "ExitPoint.sign_error", "ExitPoint.too_long", "Writable.permitted", "ready_commit"),
        "RecordProduced": ("Sealed.ready", "produce", "Produced.public"),
        "RecordEnclosed": ("Measured.enclose", "Enclosed.digest", "Enclosed.issue"),
        "RecordRoute": ("Ready.header", "Ready.body"),
        "RecordDispatch": ("Ready.dispatch", "ListRun.ready", "AppendRun.ready"),
        "RecordStartRun": ("start_record", "Started.payload"),
        "RecordMeasure": ("encode_payload",),
        "RecordLoopFrame": ("FieldRun.state_kept", "Round.state_kept", "Rounds.state_kept"),
        "RecordSealed": ("ListRun.seal", "Sealed.assemble"),
        "RecordAfterSign": ("Issued.resume",),
        "RecordIssue": ("HashRun.issue", "Issued.public"),
        "RecordScopedHash": ("hashView_reads", "scoped_run", "hash_run", "HashRun.public"),
        "RecordKeccak": ("hash_target", "keccakSteps_actual", "keccakSteps_public", "keccak_contiguous", "keccak_public_runs"),
        "RecordHashRun": ("InPlace.trans", "keccak_registers", "keccak_frame", "hashView_bytes", "hashView_permissions", "hashView_result", "digest_loans", "keccak_run"),
        "RecordContent": ("ListRun.append_content", "AppendRun.digest"),
        "RecordListRun": ("HeaderPosition.authority", "list_run", "ListRun.public"),
        "RecordAppend": ("append_run", "AppendRun.public"),
        "RecordExit": ("exit_ops", "exit_effect"),
        "RecordFinal": ("Transfer.resume", "final_guard", "success_step", "jump_publish", "publish_setup", "final_commit"),
        "RecordSeal": ("signature_position", "SignaturePosition.authority", "seal_run", "Seal.public"),
        "RecordSignature": ("SignaturePosition.bytes", "SignaturePosition.entry", "SignaturePosition.run"),
        "RecordPublishArgs": ("publish_decode", "publish_call", "publish_events"),
        "RecordStatus": ("status_decode", "normalized", "status_path", "status_branch", "status_events"),
        "RecordCryptoArgs": ("digest_decode", "digest_args", "digest_events", "sign_decode", "sign_args", "sign_events", "signature_decode", "signature_args", "signature_events"),
        "RecordCopies": ("CopyLoan.invoke", "CopyLoan.body", "CopyLoan.publish"),
        "RecordCopyLoan": ("CopyLoan.entry", "CopyLoan.run"),
        "RecordBodyArgs": ("body_decode", "body_args", "body_path", "body_events"),
        "RecordTransfer": ("copy_read", "transfer", "Transfer.public"),
        "RecordSeed": ("SeedGrant.entry", "seed_fields"),
        "RecordReturn": ("virtual_return", "EncodedSequence.resume", "EncodedHeader.resume"),
        "RecordInterleave": ("during_length", "history_effects", "FieldPosition.authority", "Ready.history"),
        "RecordUIntSchedule": ("sequence_schedule",),
        "RecordByteSchedule": ("byte_schedule",),
        "RecordListArgs": ("list_decode", "list_args", "ListArgs.position", "list_path", "list_events"),
        "RecordList": ("HeaderPosition.extent", "HeaderPosition.entry", "HeaderPosition.run"),
        "RecordGuardTrace": ("payload_events", "record_events"),
        "RecordGuard": ("guard_decode", "payload_guard", "record_guard"),
        "RecordPublic": ("gate_events", "locate_events", "advance_events", "setup_events", "FieldRun.public", "Round.public", "Rounds.public"),
        "RecordRound": ("window_length", "Head.round", "Round.bound", "encode_fields", "Rounds.bound"),
        "RecordStage": ("Head.keep", "Head.field", "FieldRun.bound"),
        "RecordReady": ("Ready.retained", "Ready.move", "Ready.linear", "Ready.setup", "Ready.write"),
        "RecordGrant": ("field_geometry", "restrict_field", "LoopGrant.loan", "LoopGrant.window"),
        "RecordResume": ("retained_gprs", "kept_system", "EncodedField.returns", "retained_reg", "EncodedField.registers"),
        "RecordAdvance": ("index_effect", "gate_effect", "locate_effect", "advance_effect"),
        "RecordBranch": ("loop_decode", "CallerCode.single", "follow_path", "follow_slice"),
        "RecordArgs": ("args_decode", "args_data", "prepare_field", "field_args", "FieldArgs.position"),
        "RecordWindow": ("FieldPosition.bytes", "FieldPosition.entry", "FieldPosition.run"),
        "RecordHash": ("digest_reference", "digest_run", "digest_native"),
        "RecordWrite": ("Exclusive.tail", "store_projection", "copy_projection", "EncodedSequence.project", "EncodedHeader.project", "EncodedField.project"),
        "RecordHeader": ("encode_header", "header_trace"),
        "RecordRead": ("octets_read", "part_bytes", "encode_part"),
        "RecordField": ("encode_field", "field_trace"),
        "RecordLink": ("AtSequence.same", "AtSequence.encode"),
        "RecordSequence": ("encode_sequence", "sequence_trace"),
        "RecordUInt": ("sequence_geometry", "at_sequence", "AtSequence.entry"),
        "RecordSaved": ("saved_frame_cells", "saved_slot", "saved_frame_keeps", "entry_sequence"),
        "RecordTrace": ("scalar_observations", "entry_observations", "opening_public", "entry_public"),
        "RecordStart": ("LogicalLocalPath.keeps", "CallerCode.call", "call_keeps_permissions", "begin_sequence"),
        "RecordStraight": ("straight_path", "entry_straight", "entry_data", "entry_loaded"),
        "RecordLoader": ("site_fetch_bytes", "CallerCode.retained", "CallerCode.after", "CallerCode.scalar"),
        "RecordBlock": ("local_path_of_indexed", "fold_projected_ops", "entry_fold", "entry_path"),
        "RecordLocal": ("local_supported", "entry_projection", "entry_execution", "virtual_local", "LogicalLocalPath.scheduled", "ScheduledLocal.nativeEffects"),
        "RecordEntry": ("entry_ops", "entry_effect"),
        "RecordBytes": ("signature_encoding", "signature_access"),
        "RecordPair": ("response", "sign_pair"),
        "RecordCode": ("image_bytes", "encoding_at", "decoded"),
        "RecordCall": ("member", "shape", "retired", "scheduled"),
    },
}

SIGNING_CALLS = {
    "arm64": {
        "Preserved": ("system_platform", "invoke_platform", "exit_platform", "PreservedCaller.transfer", "Entered.preserved", "Entered.complete", "Resources.complete"),
        "PublicSuffix": ("status_public", "exit_public", "status_trace", "Scheduled.exit_trace"),
        "Observed": ("Execution.first", "Entered.same_prefix", "Resources.public"),
        "Joined": ("Returned.transfer", "Resources.enter", "Entered.finish_serial", "Entered.finish"),
        "Paired": ("shared_schedule", "Resources.paired_signer", "Resources.execute"),
        "PublicLocal": ("sign_setup_public", "entry_public"),
        "PublicPayload": ("PayloadExecution.public",),
        "PublicHash": ("hashPhysical", "hashPublic"),
        "PublicPrefix": ("public_prefix", "sign_public", "first_prefix"),
        "Geometry": ("Hashed.site", "Site.private_window", "Site.frame_window", "Site.work_window", "Site.digest_window", "Site.frame_inside", "Site.work_inside", "Site.digest_inside", "Site.digest_valid", "Site.output_eq", "Site.key_eq", "Site.aligned", "Site.area", "Site.caller", "Site.protected_bytes", "Site.loan"),
        "Mounted": ("Site.local_address", "Site.saved_outside", "Site.stable", "Site.constant", "Site.constant_grant", "Site.clear_table", "Site.loader"),
        "Invocation": ("order_slice", "Site.initial", "Site.front", "Site.invocation", "CallerEntry.launch"),
        "Restored": ("Site.exit_access", "Site.visible", "Launch.saved_frame", "Scheduled.returned"),
        "Suffix": ("Scheduled.resident", "CallerEntry.status_path", "Scheduled.suffix"),
        "Native": ("call_bound", "fragment_bound", "hash_fetched_trace", "copy_bound"),
        "Frame": ("prefix_access", "protect_prefix", "CallerEntry.wrapperPreserved", "CallerEntry.saveAccess"),
        "LocalData": ("CallerEntry.entryNative",),
        "CopyObservation": ("CopyObservation.replay",),
        "CopyRun": ("CallerEntry.domainRun",),
        "Copies": ("CallerEntry.copyPayload",),
        "Digest": ("hashEntry", "prepareHash"),
        "DigestRun": ("hashRun", "CallerEntry.hashPayload"),
        "Prepared": ("Hashed.prepared", "Hashed.issued", "CallerEntry.until_signer"),
        "Call": ("call_decoded", "call_effect")
    },
    "riscv64": {
        "Execution": ("Resources.start", "Start.finish", "Execution.post"),
        "Paired": ("Start.pair", "Resources.public"),
        "Budget": ("wrapper_prefix_budget", "tail_budget", "Execution.budget"),
        "Protection": ("Linux.MacRetired.window", "Linux.MacTrace.protected_access", "Linux.Trace.protected_access"),
        "Effects": ("Linux.Trace.effects", "CopyPrefix.effects", "Execution.effects"),
        "Safety": ("Execution.within", "Execution.race_free", "Execution.first_return"),
        "ExitPath": ("exit_positions", "exit_pc_before", "exit_path", "status_layout", "status_pc_before", "status_path"),
        "TailLoader": ("tail_grants_of_loader",),
        "TailRun": ("LogicalLocalPath.append", "tail_path", "tail_run"),
        "Resume": ("Prefix.outside", "Prefix.restore", "Prefix.tail_grants"),
        "Complete": ("Prefix.finish",),
        "Resources": ("hash_sha_entry", "Resources.prefix"),
        "Observations": ("local_observations", "entry_observations", "exit_observations", "argument_observations", "status_observations", "LogicalLocalPath.observations_append", "tail_observations"),
        "Trace": ("ScheduledLocal.within", "CopyStage.reports", "CopyReports.within", "CopyPrefix.reports", "CopyPrefixReports.within", "HashReports.within"),
        "PublicCopies": ("CopyReports.observe", "copy_observations", "CopyPrefixReports.split", "PublicInput.copies"),
        "PublicHash": ("hash_native_public_sha", "PublicInput.hash", "HashReports.public"),
        "PublicPrefix": ("Prefix.reports", "Prefix.Seen.within", "Prefix.public"),
        "Nested": ("Site.protected_bytes", "SignText.live", "Site.nested"),
        "Boundary": ("sign_entry_eq", "sign_memory", "Prefix.eager", "Prefix.resident", "Prefix.launch", "Prefix.dispatch"),
        "Body": ("Prefix.enter", "AtCall.body"),
        "Restored": ("CopySequence.high_registers", "Prefix.registers", "Prefix.saved", "Prefix.abi"),
        "Result": ("Prefix.result",),
        "Prepared": ("restored_arguments", "HashStage.outside", "HashStage.prepared"),
        "Geometry": ("site", "Site.private_window", "Site.frame_window", "Site.work_window", "Site.digest_window", "Site.frame_inside", "Site.work_inside", "Site.digest_inside", "Site.digest_valid", "Site.output_eq", "Site.key_eq", "Site.aligned", "Site.area", "Site.caller"),
        "Mounted": ("half_address", "ImageMemory.constant", "Site.local_address", "Site.stable", "Site.literal_clear", "Site.constant_grant", "Site.loader"),
        "Invocation": ("order_slice", "SignImages.clear", "Site.read", "Site.write", "Site.initial", "Site.front", "Site.invocation", "Site.images"),
        "ThroughHash": ("hash_load_after_copies", "hash_after_copies"),
        "Schedule": ("CopyEdge.peersAt_contiguous", "copy_schedules_contiguous"),
        "Compose": ("hash_child_stack",),
        "CallerImage": ("wrapper_bytes_after_hash",),
        "HashLoans": ("HashSHAImage.after_copies",),
        "DigestBoundary": ("hash_return_digest_octets", "hash_boundary"),
        "DigestCall": ("hash_boundary_scoped",),
        "HashRun": ("Edge.entry_preserves_register", "hash_from_parent"),
        "ArgumentGrants": ("argument_fetch_of_loaded",),
        "Arguments": ("Edge.argument_ops", "Edge.arguments_effect"),
        "Block": ("local_path_of_prefixes", "local_path_of_indexed", "fold_projected_ops"),
        "CopiesRun": ("CopyPrefix.eager", "copies_from_entry"),
        "CopyFrame": ("original_memory_through_copies", "saved_memory_through_copies", "saved_memory_through_hash", "bytes_of_read8", "copied_preimage"),
        "CopyLoader": ("PrefixRegisters.arguments", "CopyPrefix.registers", "CopyPrefix.wrapper_byte", "retained_fetch", "site_fetch_bytes", "CallerCode.retained_sites", "CopyPrefix.caller_code", "CopyPrefix.native_regions", "edge_sites", "CopyPrefix.open_copy", "CopyPrefix.destination_byte", "CopyPrefix.destination_code"),
        "CopyPayload": ("PayloadWrite.copied", "PayloadWrite.preserved", "CopyEdge.payload_write", "payload_at_copy_return"),
        "CopyProjection": ("CopyEdge.project_return", "CopyEdge.entered_arguments", "copy_peer_authority", "copy_outside_backing", "CopyEdge.run_stage"),
        "CopyRun": ("CopyEdge.run_from_parent",),
        "CopySequence": ("CopySequence.arguments", "prologue_abi_registers", "CopySequence.abi_registers"),
        "EnterChild": ("Edge.prepared_pc", "Edge.enter_child"),
        "EntryLoader": ("block_grants_of_loader", "entry_grants_of_loader", "copies_from_loader"),
        "HashCall": ("hash_target", "hash_link", "hash_completed", "hash_matches_preimage"),
        "HashInput": ("hash_arguments_from_copies", "hash_preimage_from_copies"),
        "Inputs": ("caller_key_bytes", "caller_challenge_bytes", "caller_destination_bytes", "caller_ephemeral_bytes"),
        "Linear": ("advance_site_pc", "linear_block_pc", "entry_linear", "arguments_linear", "entry_offsets", "argument_offsets", "entry_pc_before", "argument_pc_before"),
        "LinkedGeometry": ("CopyEdge.native_geometry", "linked_call_alignment", "linked_call_even", "CopyEdge.native_entry"),
        "Local": ("virtual_local", "ScheduledLocal.nativeEffects", "LogicalLocalPath.scheduled", "entry_prefix_supported"),
        "Payload": ("hash_message_octets", "preimage_at_hash"),
        "SavedMemory": ("saved_frame_keeps",),
        "StackTrace": ("entry_data", "exit_data"),
        "Stages": ("entry_operands", "argument_operands", "entry_path", "argument_path"),
        "Call": ("Edge.retired", "Edge.scheduled"),
        "Copy": ("CopyEdge.completed",)
    },
    "x86_64": {
        "Fetch": ("image_pc", "decoded_positive", "linked_fetch_pc", "linked_pc", "copy_pc", "hash_local_pc", "sha_pc", "field_pc"),
        "MacReturn": ("Away.append", "Away.sha", "Away.hash", "routine_pc", "Away.profile", "MacApart.local_run", "MacApart.key_run", "MacApart.finish_run", "MacApart.digest_run"),
        "SignerReturn": ("Away.linked", "SignApart.earliest"),
        "First": ("hash_earliest", "CopyReport.earliest", "Execution.first"),
        "PublicWrapper": ("plain_public", "parent_events", "entry_trace_public", "copy_setup_trace_public", "digest_setup_trace_public", "leave_public"),
        "Trace": ("linked_trace_access", "copy_trace_access", "linked_schedule_access", "combined_access", "CopyStage.paired"),
        "PublicCopies": ("CopyPrefix.paired_next",),
        "PublicDigest": ("DigestCallState.public_arguments", "TimedDigest.same_trace"),
        "PublicSuffix": ("issue_public", "status_public", "exit_public", "exit_bound"),
        "Reports": ("copies_report", "paired_copies"),
        "Joined": ("stable", "Prefix.platform", "Prefix.complete"),
        "Paired": ("shared_schedule", "Resources.public"),
        "Tail": ("status_branch_supported", "status_fallback_supported", "status_branch_replay", "status_fallback_replay", "leave_checked", "leave_replay", "status_replay", "tail_grants_from_entry", "scheduled_tail"),
        "Saved": ("Prefix.enter", "Prefix.issue_read", "Prefix.saved"),
        "Restored": ("Prefix.child_frame", "Prefix.preserved", "Prefix.code", "Prefix.restored"),
        "Complete": ("Prefix.finish",),
        "Resources": ("Resources.prefix",),
        "Geometry": ("Buffers.valid", "Issued.site", "Site.private_window", "Site.frame_window", "Site.work_window", "Site.digest_window", "Site.return_window", "Site.frame_inside", "Site.work_inside", "Site.digest_inside", "Site.digest_valid", "Site.output_eq", "Site.key_eq", "Site.area", "Site.caller"),
        "Mounted": ("Site.local_address", "Site.saved_outside", "Site.stable", "Site.constant", "Site.constant_grant", "Site.clear_table", "Site.loader"),
        "Invocation": ("order_slice", "Site.initial", "Site.front", "Site.invocation"),
        "Nested": ("scheduled_platform", "TextBounds.text", "Site.protected_bytes", "HashStage.forward", "Issued.launch"),
        "Resident": ("Buffers.outside", "Held.protection", "Prefix.digest_call", "Prefix.ready", "Prefix.outside", "Prefix.resident"),
        "Boundary": ("HashStage.timed", "Prefix.launch"),
        "Issue": ("setup_pc", "Dispatched.issued", "issue_signer"),
        "Replay": ("path_replay", "entry_supported", "signer_setup_supported"),
        "Call": ("Edge.replay",),
        "Copy": ("CopySequence.arguments",),
        "CopyRun": ("Piece.run_scheduled",),
        "Copies": ("copies_from_entry",),
        "CopyPayload": ("copied_payload",),
        "CopyLoader": ("CopyPrefix.resident", "CopyPrefix.admit_copy", "copies_from_loader"),
        "Preimage": ("digest_call_preimage",),
        "Compose": ("copied_preimage", "saved_through_copies"),
        "HashFrame": ("scheduled_hash_call",),
        "ThroughHash": ("hash_after_copies",),
        "HashLoader": ("hash_after_copies_from_loader",),
        "Prepared": ("HashStage.prepared",)
    }
}

IDENTITY_SUPPORT_PREFIX = {
    "arm64": "Discv5IDVerifyARM64",
    "x86_64": "Discv5IDVerifyX86",
    "riscv64": "Discv5IDVerifyRISCV64",
}
IDENTITY_SUPPORT_SHARED = {
    "Discv5IDVerifyCurve", "Discv5IDVerifyECDSA", "Discv5IDVerifyFields",
    "Discv5IDVerifyKey", "Discv5IDVerifyReference", "Discv5IDVerifySHA256",
    "Discv5IDVerifySupplier", "Discv5IDVerifySupplierMemory", "Discv5IDVerifySupplierPublic",
}


def identity_support_plan(trusted, registered):
    """Assign all delegated proof sources to their registered architecture overlays."""
    active = {claim["isa"] for claim in registered if claim["function"] == "discv5_id_verify"}
    if active - IDENTITY_SUPPORT_PREFIX.keys():
        raise ValueError("unexpected architecture for identity proof support")
    prefix = "lean/Proofs/Discv5IDVerify"
    tracked = git(trusted, "ls-files", "-z", "--", f":(glob){prefix}*.lean").decode()
    sources = tracked.rstrip("\0").split("\0") if tracked else []
    if len(sources) != len(set(sources)):
        raise ValueError("identity support has duplicate tracked sources")
    groups = {isa: set() for isa in active}
    shared = set()
    for path in sources:
        source = Path(path)
        if source.parent != Path("lean/Proofs") or not path.startswith(prefix) or not (trusted / source).is_file():
            raise ValueError(f"invalid delegated identity proof {path}")
        module = f"Proofs.{source.stem}"
        if source.stem in IDENTITY_SUPPORT_SHARED:
            shared.add(module)
            continue
        if source.stem == "Discv5IDVerifyOctets":
            owners = active & {"riscv64", "x86_64"}
        else:
            owners = {isa for isa, stem in IDENTITY_SUPPORT_PREFIX.items() if source.stem.startswith(stem)} & active
        if not owners:
            raise ValueError(f"no registered overlay claims identity support module {module}")
        for isa in owners:
            groups[isa].add(module)
    if (sources and not active) or any(not modules for modules in groups.values()):
        raise ValueError("identity support requires a nonempty tracked inventory for each registered overlay")
    derived = {c["isa"] for c in registered if c["function"] == "discv5_derive_keys"}
    if derived and derived != active:
        raise ValueError("DeriveKeys needs all registered Identity overlays")
    # The ordinary Lake root cannot load the separate EthLibIdentity provider.
    # Every delegated source is built and replayed on its own ISA or all three.
    inputs = git(trusted, "ls-files", "-z", "--", ":(glob)lean/Proofs/Discv5DeriveKeys*.lean").decode()
    for path in inputs.rstrip("\0").split("\0") if inputs else []:
        source = Path(path)
        suffix = source.stem.removeprefix("Discv5DeriveKeys")
        owners = {isa for isa in derived if suffix.startswith(isa.upper())} or derived
        if not owners or source.parent != Path("lean/Proofs") or not (trusted / source).is_file():
            raise ValueError(f"unowned DeriveKeys proof {path}")
        for isa in owners:
            groups[isa].add(f"Proofs.{source.stem}")
    # The vector runners use the identity, record, packet and event references.
    shared.update(("Reference.Discv5OnDatagram", "Reference.Discv5StepEvents",
                   "Reference.Discv5StepValidation", "Proofs.Discv5StepCapacity",
                   "Reference.Discv5StepDispatch", "Reference.Discv5StepCommit"))
    shared.update(f"ImportedProofs.Secp256k1Sign.Step{part}"
                  for part in ("Buffer", "Cursor", "Datagram", "Record", "Items",
                               "Pending", "Scan", "Probe", "EntryProbe", "Body", "Walk",
                               "ClockData", "Seed", "QueueData", "ClockKeep", "Restart", "Initialized", "Guarantees",
                               "Route", "SelectRoute", "DispatchData", "Arguments", "PeerData", "QueryData",
                               "ChangeData",
                               "Tag", "Minimum", "Decisions", "Check", "CheckName", "Traversal", "Loans", "Depth", "Storage"))
    shared.update(f"ImportedProofs.Secp256k1Sign.Datagram{part}"
                  for part in ("Control", "Input", "Copy", "Fields", "Inbound", "Staging",
                               "Decoder", "Reset", "Decision", "Endpoint", "Storage",
                               "Wire", "Plain", "Auth", "Slices", "Acceptance", "AuthFields",
                               "MessageLink", "HandshakeLink", "Header", "HeaderLink", "Hold", "Delivery",
                               "Encrypted", "Ingress", "Embedded", "HandshakeData", "WhoData", "Clients", "WhoLookup",
                               "DecisionTrace", "SamePacket", "CallerChain", "Node", "Walk",
                               "Retain", "Source", "Copies", "Prefix"))
    shared.update(("Reference.Discv5IDSign", "Reference.Discv5RecordBuild",
                   "Reference.Discv5RecordChange", "Reference.Discv5Init", "Proofs.Discv5RecordBuild"))
    shared.update(("Reference.Discv5OnWhoareyou", "ImportedProofs.Secp256k1Sign.WhoResponse",
                   "ImportedProofs.Secp256k1Sign.WhoControl", "ImportedProofs.Secp256k1Sign.WhoFind",
                   "ImportedProofs.Secp256k1Sign.WhoPublic", "ImportedProofs.Secp256k1Sign.WhoRandom",
                   "ImportedProofs.Secp256k1Sign.WhoKey", "ImportedProofs.Secp256k1Sign.WhoKeyBytes",
                   "ImportedProofs.Secp256k1Sign.WhoDerive", "ImportedProofs.Secp256k1Sign.WhoLoan",
                   "ImportedProofs.Secp256k1Sign.WhoCopy", "ImportedProofs.Secp256k1Sign.WhoSign"))
    shared.update(f"ImportedProofs.Secp256k1Sign.Who{part}" for part in
                  ("Cache", "CachePublic", "CacheFrame", "Carry", "Installed", "Nonce",
                   "Wire", "Encoder", "Encoded", "Outbound", "Queue", "Resend", "Attachment",
                   "Answered", "Delivery", "Generated", "Entropy", "Consumed", "Parties",
                   "Context", "Preserve", "Selected", "Certified", "Offer",
                   "Stored", "Session", "Update", "Flag", "IV", "RecordData", "Record", "Assembled",
                   "Flagged", "Flow", "Descriptor", "Include", "Plain", "Payload", "Sealed",
                   "Transmit", "Mark", "Forward", "Posted", "Deadline", "Rebase",
                   "Scan", "ScanPublic", "Completed", "Effects", "Retain", "Stop", "Quiet", "Guard",
                   "FlagFrame", "LocalFrame", "MarkFrame", "MessagePublic", "EncoderPublic", "EncoderStack",
                   "SendPublic", "SendStack", "NonceFrame", "ScanLoan", "ScanInput", "Comparable",
                   "DeliveryInput", "Conditions", "Charge", "Empty", "EmptySpace"))
    shared.update(f"ImportedProofs.Secp256k1Sign.{part}" for part in INIT_SHARED)
    shared.update(f"ImportedProofs.Secp256k1Sign.{part}"
                  for part in ("PinnedScan", "Identity", "Mac", "Schedule", "Scalar", "Round",
                               "Bridge", "Record", "Changes", "Outcome", "Selection",
                               "SupplierCurve", "SupplierNonce", "SupplierScan", "SupplierResult",
                               "SupplierPublish", "SupplierMemory", "WrapperInput", "Payload"))
    shared.update(f"ImportedProofs.Secp256k1Sign.{part}" for part in RECORD_SHARED)
    shared.update(("Models.Discv5IDSign", "Models.Discv5IDSignArchive",
                   "Models.Discv5RecordBuild", "Models.Discv5RecordChange", "Models.Discv5OnWhoareyou",
                   "Models.Discv5Init", "Models.Discv5OnWhoareyouImage",
                   "Models.Discv5OnDatagramImage", "Models.Discv5StepImage"))
    for isa in active:
        groups[isa].add(f"Proofs.Discv5OnWhoareyou{isa.upper()}Draw")
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.Who{part}{isa.upper()}"
                           for part in ("Blocks", "Branch", "Pending", "Sequence", "Fetch",
                                        "Open", "Find", "Lookup", "Start", "Match", "Random", "Draw", "Key",
                                        "Prepare", "Copy", "Derive", "Sign", "Late", "Put", "Install",
                                        "Packet", "Attach", "Restore", "Message", "Encode",
                                        "Send", "Publish", "Resend", "Gate",
                                        "Scalar", "Point", "Generated", "Drew", "Parties",
                                        "Context", "Authenticate", "Identity", "Selected", "Offer", "Stored",
                                        "LateDraw", "Sample", "Sender", "Prefix", "Counter",
                                        "Flow", "Compare", "Include", "Plain", "Body", "Payload",
                                        "Sealed", "Transmit", "Sent", "NonceCopy", "Deadline", "Final", "Rebase", "Scan",
                                        "Idle", "Retain", "Sampled", "Stop", "Quiet", "Arrival", "Begin",
                                        "Trace", "Search", "PointEntry", "PointReturn", "Checked",
                                        "Saved", "Invalid", "BadPair", "Accepted", "Simple", "Kept",
                                        "Prepared", "KdfFrame", "Kdf",
                                        "Reject", "SignKeep", "AtSign", "Signed", "Checks", "AuthPair",
                                        "AtPut", "PutKeep", "PutPair",
                                        "FlagKeep", "SampleKeep", "Taken",
                                        "AtCounter", "Tail", "Decision", "SequenceTrace",
                                        "Mark", "RecordEntry", "RecordPair",
                                        "MessageFrame", "MessageSame", "MessagePair",
                                        "AtEncoder", "AfterEncode", "EncoderPair",
                                        "SendSame", "SendKeep", "SendPair", "AtNonce",
                                        "NonceKeep", "AtScan", "ScanFinish",
                                        "DeliveryRun", "DeliveryPair", "Wire", "WirePair",
                                        "Messaged", "MessageTransmit", "RecordPath",
                                        "RecordRoute", "SequenceRun", "SuffixRun", "SuffixPair",
                                        "SenderRun", "SenderPair", "InstallRun", "InstallPair",
                                        "ReplyRun", "ReplyPair", "ReplyEnd", "SignatureRun",
                                        "SignaturePair", "AuthRun", "AuthComplete",
                                        "DerivedRun", "DerivedPair", "HandshakeRun",
                                        "HandshakePair", "AnswerRun", "AnswerPair",
                                        "Journey", "JourneyPair", "Finished", "WireCost",
                                        "ReplyCost", "ChildCost", "JourneyCost", "JourneyRoute",
                                        "SearchScope", "SignBounds", "ReplyScope",
                                        "DeliveryScope", "JourneyScope", "WireSafety", "ReplySafety",
                                        "ChildSafety", "JourneySafety"))
        if isa != "riscv64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Who{part}{isa.upper()}"
                               for part in ("IVTrace", "EncoderTrace", "ResendTrace", "Scope",
                                            "PlainScope", "PacketScope", "Text", "SearchText", "KeyText",
                                            "KdfText", "AuthText", "InstallText", "SenderText",
                                            "RecordText", "MessageText", "SendText", "NonceText",
                                            "DeliveryText", "JourneyText", "JourneyFetch", "EmptyMemory",
                                            "EmptyCode", "EmptyLookup", "EmptyOpen", "EmptyRights", "EmptyInvocation"))
        if isa == "x86_64":
            groups[isa].add("ImportedProofs.Secp256k1Sign.WhoEmptyReadX86_64")
        if isa == "arm64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Who{part}ARM64"
                               for part in ("Bound", "Expand", "Resident", "Nested", "SignScope",
                                            "SignEntry", "SignExit", "SignPair", "Embedded", "Ignored",
                                            "WireText"))
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.{wrapper}{part}{isa.upper()}"
                           for wrapper in ("Who", "Datagram", "Step") for part in ("Code", "Call"))
        step_parts = {
            "arm64": ("Open", "Compare", "Scratch", "Bounds", "Simple"),
            "x86_64": ("Guard", "Phase", "Start", "Open", "Test", "Fields", "Alignment",
                       "Bounds", "Count", "SizeCode", "Fetch", "Replay"),
            "riscv64": ("Open", "Fields", "Simple", "KeyProjection", "Fetch", "Local", "Replay"),
        }
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.Step{part}{isa.upper()}"
                           for part in step_parts[isa] + (
                               "Range", "Budget", "Room", "Gate", "Remaining", "Header",
                               "Classify", "Next", "Advance", "TagCode", "Select", "Size",
                               "Shell", "ShellRun", "GuardCode", "PacketGuard", "AddressGuard",
                               "EntryGuard", "PacketPath", "AddressPath", "EntryPath",
                               "FieldPath", "Tagged", "BodyPath", "KeyResult", "Owned", "Visit",
                               "Retain", "KeyFrame", "KeyRun", "Resolve", "Round", "ScanFrame",
                               "KeySaved", "Grant", "Traverse", "Capacity", "Fragment",
                               "HeaderFetch", "FieldFetch", "TagFetch", "VisitFetch", "KeyFetch",
                               "ScanFetch", "CapacityFetch", "StartFetch", "Preflight",
                               "ClockCode", "Clock", "ClockStore", "ClockFetch",
                               "Seed", "SeedCall", "SeedRun", "SeedPublic", "ClockEnter",
                               "QueueCode", "Queue", "QueueFetch", "Loop", "DispatchCode",
                               "SeedAccess", "SecondPass", "SeedFrame", "QueueCursor", "Publish", "FirstRound",
                               "Back", "Resume", "Invoke", "Launch", "PacketHost", "PacketFront",
                               "PacketChild", "PacketLoan", "PacketRun", "PacketResume", "PacketCall",
                               "SavedHandler", "PeerHost", "PeerResume", "QueryHost", "QueryResume",
                               "ChangeFrame", "ChangeHost", "ChangeAccess", "ChangeResume",
                               "Poll", "Selected", "Continue", "PacketService", "PeerService",
                               "QueryService", "ChangeService", "Handler", "Active", "HandlerCall",
                               "EventRun", "Drain", "Agenda", "TailMove", "TailCall", "TailFetch",
                               "TailFrame", "TimerHost", "TimerRun", "WakeFrame", "WakeRun", "Finish",
                               "LeaveCode", "Success", "Restore", "Leave", "Survey", "Rollback",
                               "ClockStage", "SeedStage", "QueueStage", "Approve", "Schedule", "Work", "Path",
                               "ShortRAM", "ShortAccess", "ShortPermit", "Origins", "Outcome", "Issued",
                               "VisitPair", "AdvancePair", "Validation", "Inspection", "CommitLog",
                               "DigestPair", "PublicContext", "Recorded", "Twin", "TourLog", "EventLog",
                               "EventPair", "NameRequest", "NamePublic", "NamePair", "NameLog",
                               "NamedWalk", "NameScan", "CursorBlock", "CursorPieces", "FieldReads",
                               "VisitReads", "CursorData", "ReadWalk", "ReadSpan", "ReadScan",
                               "BudgetLog", "VisitBound", "NameLimit", "Report", "VisitCost", "ShortPair",
                               "ScalarData", "BudgetData", "SaveRows", "OpeningRows", "BudgetView",
                               "AdvanceRows", "Advances", "RestoreRows", "BoundaryRows", "RowLoan",
                               "SurveyLoan", "FrameLoan", "BoundarySafe", "RouteData", "SetupData",
                               "SetupRows", "CommitLoan", "IterationRows", "LoopLoan", "TailRows",
                               "LocalTrace", "ShortTrace", "TimerVisit", "QueryVisit", "WakeVisit",
                               "PeerVisit", "PacketCouple", "PacketJoint", "ChangeJoint", "CallPoint",
                               "ChangePair", "QueryPair", "PeerPair", "HandlerPair",
                               "EventJoint", "TourPair", "QueuePair", "TimerSite", "TailPair",
                               "SharedWork", "Joint", "TotalCost", "ServiceCost", "Services",
                               "Geometry", "CycleData", "BoundData",
                               "Issue", "Choice", "SelectPath", "RouteFetch", "Query", "Routed",
                               "Dispatch", "LoopFetch", "DispatchFetch"))
        if isa in ("x86_64", "riscv64"):
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Step{part}{isa.upper()}"
                               for part in ("CursorAccess", "CheckedScan"))
        if isa == "riscv64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Step{part}RISCV64"
                               for part in ("Fixed", "FixedScan", "FixedCall", "FixedTail"))
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.Datagram{part}{isa.upper()}"
                           for part in ("Blocks", "Open", "Family", "Clear", "Packet", "Status",
                                        "Message", "Restore", "Start", "Copy", "Fetch", "Trace",
                                        "Normalize", "Payload", "Decoder", "Handoff", "Select", "Branch",
                                        "Dispatch", "Selected", "ReadHeader", "Handed",
                                        "Preserve", "Assemble", "Resume", "Transfer", "Ready",
                                        "Paired", "Front", "FrontTrace", "Landing", "RouteRun", "Finish",
                                        "Saved", "Drop", "Entries", "Handlers", "Arrival",
                                        "Serve", "WhoCall", "RouteFields", "RouteTrace", "Tail", "Compose",
                                        "CallerFrame", "WhoFrame", "MessageFrame", "HandshakeFrame",
                                        "HandlerTail", "Services", "Child", "Borrow", "Tasks",
                                        "ChildPair", "Station", "Gate", "Completion",
                                        "LastTrace", "Loader", "Arguments", "Ticket", "Through",
                                        "Coupled", "Twin", "Scope", "Inside", "Checks", "Cost",
                                        "Execution", "Record", "Joint"))
        datagram_example = {
            "arm64": ("Copy", "Frozen", "Image", "Invocation", "Load", "Loader", "Memory",
                      "Regions", "Resident", "Route", "Start", "Transfer"),
            "x86_64": ("Copy", "Data", "Front", "Image", "Images", "Invocation", "Loader", "Memory",
                       "Mount", "Payload", "Regions", "Rights", "Route", "Start", "Transfer"),
            "riscv64": ("Boundary", "Code", "Copy", "Data", "Deployment", "Frozen", "Image", "Images",
                        "Invocation", "Load", "Loader", "Memory", "Middle", "Mount", "Payload",
                        "Platform", "Regions", "Rights", "Route"),
        }
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.DatagramEmpty{part}{isa.upper()}"
                           for part in datagram_example[isa])
        if isa in ("x86_64", "arm64"):
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Datagram{part}{isa.upper()}"
                               for part in ("Fragment", "DataTrace", "Public", "FrontRun", "CallerReplay"))
        if isa == "arm64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Datagram{part}ARM64"
                               for part in ("BranchTrace", "CallerStore", "CallerEffect", "CallerText"))
        if isa == "x86_64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Datagram{part}X86_64"
                               for part in ("DecodeBound", "Events", "Phase"))
        if isa == "riscv64":
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Datagram{part}RISCV64"
                               for part in ("Segment", "Operands", "Local", "Replay", "Native", "Move",
                                            "Phase", "Middle", "Continue", "Back", "ReturnFrame",
                                            "ReturnHost", "KeyFrame", "Effects"))
        groups[isa].update(f"ImportedProofs.Secp256k1Sign.{part}{isa.upper()}"
                           for part in (*SIGNING_CALLS[isa], *RECORD_CALLS[isa], *CHANGE_CALLS[isa], *INIT_CALLS[isa]))
        if isa == "riscv64":
            groups[isa].add("ImportedProofs.Secp256k1Sign.WhoProjectRISCV64")
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.WhoEmpty{part}RISCV64"
                               for part in ("Memory", "Bytes", "Code", "Lookup", "Shape", "LookupEntry",
                                            "Search", "Registers", "Stack", "Open", "Rights", "Entry", "Invocation"))
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.WhoUser{part}RISCV64"
                               for part in ("Board", "Translation", "Protection", "Access", "Store",
                                            "Read", "Profile", "Backing", "Machine", "Platform",
                                            "Request", "Boundary"))
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Who{part}RISCV64"
                               for part in ("SearchFetch", "ReplyFetch", "JourneyFetch",
                                            "FindView", "Segment", "Operands", "Local",
                                            "Replay", "Native", "Scope", "Initial", "Permit",
                                            "Route", "Return", "Ignored", "RandomEntry", "Virtual",
                                            "RandomReturn", "KeyRun", "PartRun", "Window", "KdfView",
                                            "CopyFrame", "SenderEntry", "EncoderFrame", "ScanRestore"))
            groups[isa].add("ImportedProofs.Secp256k1Sign.LoanSail")
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.Linux{part}"
                               for part in ("Decode", "Image", "Linked", "Unique", "Run", "Shape", "Signer", "Retire",
                                            "MacDecode", "MacEntry", "MacKey", "MacFinish", "MacStep",
                                            "MacRetired", "MacRun", "SHAOffsets", "SHA",
                                            "PointMul", "PointAdd", "PointDouble", "FieldMul", "FieldAdd", "FieldSub",
                                            "Affine", "Power", "Product", "Lift", "ECDH", "Public",
                                            "Verify", "Decompress", "Body", "Curve", "Consumers", "Field",
                                            "Text", "Trace", "Transfer", "Pair"))
            groups[isa].update(f"ImportedProofs.Secp256k1Sign.LinuxPart{i}" for i in range(38))
        for prefix in ("Supplier", "Wrapper", "Path", "Status", "Entry", "Hash", "Setup", "Launch", "Return", "Loan", "Keep"):
            groups[isa].add(f"ImportedProofs.Secp256k1Sign.{prefix}{isa.upper()}")
    for module in shared:
        source = trusted / "lean" / module_path(module)
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"missing shared identity source {module}")
    return {isa: sorted(modules | shared) for isa, modules in groups.items()}


def identity_support(args, isa, lean_path):
    """Require every delegated module in the actual pinned replay environment."""
    root = Path(lean_path.split(":", 1)[0])
    modules = identity_support_plan(args.trusted, read_claims(args.trusted)).get(isa)
    if not modules:
        raise ValueError(f"missing registered identity support inventory for {isa}")
    for module in modules:
        if not (root / module_path(module, ".olean")).is_file():
            raise ValueError(f"identity support module is missing from the pinned overlay: {module}")
    return modules


def identity_verify_support(args, isa, lean_path):
    """Require delegated ID Verify and DeriveKeys modules in the ENR replay environment."""
    root = Path(lean_path.split(":", 1)[0])
    modules = [module for module in identity_support_plan(args.trusted, read_claims(args.trusted)).get(isa, ())
               if module.startswith(("Proofs.Discv5IDVerify", "Proofs.Discv5DeriveKeys"))]
    if not modules:
        raise ValueError(f"missing registered identity verify support inventory for {isa}")
    for module in modules:
        if not (root / module_path(module, ".olean")).is_file():
            raise ValueError(f"identity verify support module is missing from the pinned overlay: {module}")
    return modules


def check_identity_vectors(args, image, lean, lean_path):
    fixture = args.id_verify_vectors
    if fixture is None:
        return
    fixtures = (fixture, fixture.with_name("init.bin"), fixture.with_name("step.bin"), fixture.with_name("packet.bin"))
    if lean_path is None or any(not f.is_file() or f.stat().st_size == 0 for f in fixtures):
        raise ValueError("identity vectors require the pinned proof overlay and nonempty handshake, init, step and packet fixtures")
    command = docker(image, args.trusted, ((args.trusted, "ro"), (lean.parent.parent, "ro"), (fixture.parent, "ro")), stack_bytes=REPLAY_STACK_BYTES)
    for name, inputs in (("IDVerifyVectors", fixtures[:3]), ("DatagramVectors", (fixtures[3], fixtures[2])),
                         ("StepVectors", ())):
        runner = args.trusted / f"tests/runner/lean/{name}.lean"
        subprocess.run(command + ["env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
                                  str(lean), "-DwarningAsError=true", STACK, "--run", str(runner), *map(str, inputs)],
                       check=True)


def check_proof_groups(args, claims, image, lean, lean_path, overlay_path, sources, work,
                       riscv_path=None, riscv_source=None, gcm_path=None, gcm_source=None,
                       ctr_providers=None, identity_providers=None, encoder_providers=None):
    ordered = proof_order(claims)
    ctr_providers = ctr_providers or {}
    identity_providers = identity_providers or {}
    encoder_providers = encoder_providers or {}
    split = len(sources) == 2
    audits = {}
    decoder_audits = {}
    identity_audits = {}
    encoder_audits = {}

    def audit_dependency_waves(target_audits, prefix, dependencies, path, providers):
        pending_deps = [(child, children) for child, children in ordered
                        if child in dependencies and child["proofModule"] not in target_audits]
        while pending_deps:
            ready_deps = [(child, children) for child, children in pending_deps
                          if all((dep not in dependencies) or (dep["proofModule"] in target_audits) for dep in children)]
            if not ready_deps:
                raise ValueError(f"cyclic or unresolved dependency wave for {prefix}")
            snapshot = dict(target_audits)
            if len(ready_deps) == 1:
                child, children = ready_deps[0]
                name = child["proofModule"]
                target_audits[name] = check_theorem(
                    args, child, image, lean, path, work / f"{prefix}-{name}",
                    snapshot, children, providers)
            else:
                def run_one(item):
                    child, children = item
                    name = child["proofModule"]
                    return name, check_theorem(
                        args, child, image, lean, path, work / f"{prefix}-{name}",
                        snapshot, children, providers)
                with ThreadPoolExecutor(max_workers=2) as pool:
                    for name, audit_dir in pool.map(run_one, ready_deps):
                        target_audits[name] = audit_dir
            done_names = {child["proofModule"] for child, _ in ready_deps}
            pending_deps = [(child, children) for child, children in pending_deps
                            if child["proofModule"] not in done_names]

    pending = list(enumerate(ordered))
    while pending:
        ready = [(index, claim, dependencies) for index, (claim, dependencies) in pending
                 if all(dep["proofModule"] in audits for dep in dependencies)]
        if not ready:
            raise ValueError("cyclic or unresolved proof dependency wave")
        prepared = []
        for index, claim, dependencies in ready:
            module = claim["proofModule"]
            specification = imported_call(claim)
            identity = IMPORTED["identity_import"](specification) or identity_caller(claim)
            if packet_encoder(claim) or encoder_caller(claim):
                source, path = encoder_providers[claim["isa"]]
                providers = (source,)
                if any(c["isa"] == claim["isa"] and c["function"] == "discv5_on_nodes" for c in claims):
                    # A mixed audit also covers the native hash and authenticated decoder sources.
                    providers = (*identity_providers[claim["isa"]][1], source)
            elif identity:
                path, providers = identity_providers[claim["isa"]]
            elif IMPORTED["riscv_overlay"](claim):
                path, providers = riscv_path, (riscv_source,)
            elif IMPORTED["gcm_import"](specification):
                path, providers = gcm_path, (gcm_source,)
            elif IMPORTED["ctr_import"](specification):
                source, path = ctr_providers[claim["isa"]]
                providers = (source,)
            elif challenge_new(claim):
                path, providers = overlay_path, sources
            elif (split or (riscv_path is not None and not sources)) and not specification:
                if any(imported_call(callee) for callee in dependencies):
                    raise ValueError(f"ordinary proof {module} requires an imported proof environment")
                path, providers = lean_path, ()
            else:
                path, providers = overlay_path, sources
            proof_audits = dict(audits)
            if specification in (IMPORTED["CTR_PACKET_ARM64"], IMPORTED["CTR_PACKET_X86"]):
                # Recheck the candidate's LoadBE proof against the mechanically
                # namespaced ordinary provider previously checked by the CTR overlay.
                child = next(item for item in dependencies
                             if claim_key(item) == ("discv5_load_be", claim["isa"], None))
                child_module = child["proofModule"]
                subprocess.run(["git", "-C", str(args.candidate), "diff", "--quiet",
                                args.revision, args.commit,
                                "--", f"lean/{module_path(child_module)}"], check=True)
                decoder_audits[child_module] = check_theorem(
                    args, child, image, lean, path, work / f"packet-decode-load-be-{claim['isa']}", {}, (), providers)
                proof_audits = {**audits, **decoder_audits}
            if encoder_caller(claim):
                # Recheck the entire candidate call graph against this mixed provider.
                # The SHA and packet environments each retain their own proof jobs.
                audit_dependency_waves(encoder_audits, "encoder-dependency", dependencies, path, providers)
                proof_audits = dict(encoder_audits)
            if identity and (claim["isa"] == "x86_64" or identity_caller(claim)):
                # Repeat the source and statement audits in the exact joint provider.
                # The native routing contract now uses the decoder's digest provider.
                # Keep the original, independently checked claims for their own scope.
                audit_dependency_waves(identity_audits, "identity-dependency", dependencies, path, providers)
                proof_audits = {**audits, **identity_audits}
            prepared.append((index, claim, dependencies, module, identity, path, providers, proof_audits))

        if len(prepared) == 1:
            index, claim, dependencies, module, identity, path, providers, proof_audits = prepared[0]
            results = [(module, claim, identity,
                        check_theorem(args, claim, image, lean, path, work / str(index),
                                      proof_audits, dependencies, providers))]
        else:
            def run_claim(item):
                index, claim, dependencies, module, identity, path, providers, proof_audits = item
                return module, claim, identity, check_theorem(
                    args, claim, image, lean, path, work / str(index),
                    proof_audits, dependencies, providers)
            with ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(run_claim, prepared))

        done_modules = set()
        for module, claim, identity, audit_dir in results:
            audits[module] = audit_dir
            if packet_encoder(claim) or encoder_caller(claim):
                encoder_audits[module] = audit_dir
            if identity:
                identity_audits[module] = audit_dir
            done_modules.add(module)
        pending = [(index, pair) for index, pair in pending if pair[0]["proofModule"] not in done_modules]

    if not split and riscv_path is None and gcm_path is None and not ctr_providers and not identity_providers and not encoder_providers:
        replay_target(args, claims, image, lean, overlay_path, audits, work, ordered)
        return export_images(args, claims, image, lean, overlay_path, work)

    # The local and imported Keccak modules have different declarations.
    # Replay and export each named closure with its exact provider.
    ordinary = [claim for claim in claims if not imported_call(claim)
                and not challenge_new(claim) and not identity_caller(claim) and not encoder_caller(claim)]
    imported = [claim for claim in claims
                if (challenge_new(claim) and not IMPORTED["riscv_overlay"](claim)) or
                (imported_call(claim) and not packet_encoder(claim) and not encoder_caller(claim) and not IMPORTED["gcm_import"](imported_call(claim))
                 and not IMPORTED["ctr_import"](imported_call(claim))
                 and not IMPORTED["riscv_import"](imported_call(claim))
                 and not IMPORTED["identity_import"](imported_call(claim)))]
    gcm = [claim for claim in claims if IMPORTED["gcm_import"](imported_call(claim))]
    riscv = [claim for claim in claims if IMPORTED["riscv_overlay"](claim)]
    if not split and sources:
        imported = ordinary + imported
        ordinary = []
    exports = []
    groups = [(ordinary, lean_path, "ordinary"), (imported, overlay_path, "imported"),
              (riscv, riscv_path, "riscv"), (gcm, gcm_path, "gcm")]
    for isa, (path, _) in identity_providers.items():
        group = [claim for claim in claims if claim["isa"] == isa
                 and (IMPORTED["identity_import"](imported_call(claim)) or identity_caller(claim))]
        groups.append((group, path, f"identity-{isa}"))
    for isa, (_, path) in ctr_providers.items():
        group = [claim for claim in claims if claim["isa"] == isa and IMPORTED["ctr_import"](imported_call(claim))]
        groups.append((group, path, f"ctr-{isa}"))
    for isa, (_, path) in encoder_providers.items():
        group = [claim for claim in claims if claim["isa"] == isa
                 and (packet_encoder(claim) or encoder_caller(claim))]
        groups.append((group, path, f"packet-encode-{isa}"))
    active_groups = [(idx, group, path, label) for idx, (group, path, label) in enumerate(groups) if group]

    def replay_and_export(item):
        idx, group, path, label = item
        scope = work / label
        scope.mkdir()
        local_audits = {name: audit for name, audit in decoder_audits.items()
                        if name.endswith(TARGETS[group[0]["isa"]][0])}
        proof_audits = {**audits, **local_audits} if label.startswith("ctr-") else audits
        supporting = ()
        replay = group
        if label.startswith("packet-encode-") and any(encoder_caller(c) for c in group):
            proof_audits = {**audits, **encoder_audits}
            replay = [c for c in claims if c["isa"] == group[0]["isa"]
                      and c["proofModule"] in encoder_audits]
            if any(c["function"] == "discv5_on_nodes" for c in group):
                supporting = [IMPORTED["ENR_SUPPORT"][group[0]["isa"]]]
        if label.startswith("identity-"):
            proof_audits = {**proof_audits, **identity_audits}
            if any(enr_caller(c) for c in group):
                # Explicitly replay the re-audited routing specification in
                # the combined environment. Export each artifact only once.
                replay = [*group, next(c for c in claims if claim_key(c) ==
                                       ("discv5_node_add", group[0]["isa"], None))]
            if any(c["function"] == "discv5_id_sign" for c in group):
                supporting = identity_support(args, group[0]["isa"], path)
            elif any(c["function"] == "discv5_id_verify" for c in group):
                supporting = identity_verify_support(args, group[0]["isa"], path)
            if any(imported_call(c) in IMPORTED["ENR"].values() for c in group):
                supporting = [*supporting, IMPORTED["ENR_SUPPORT"][group[0]["isa"]]]
        replay_target(args, replay, image, lean, path, proof_audits, scope, ordered, supporting)
        return idx, export_images(args, group, image, lean, path, scope)

    if len(active_groups) <= 1:
        exports = [replay_and_export(item)[1] for item in active_groups]
    else:
        def group_priority(item):
            label = item[3]
            if label.startswith("identity-"):
                return 0
            if label.startswith("packet-encode-"):
                return 1
            if label in ("riscv", "imported"):
                return 2
            if label == "gcm" or label.startswith("ctr-"):
                return 3
            return 4
        scheduled_groups = sorted(active_groups, key=group_priority)
        group_workers = (1 if any(item[3].startswith("identity-") for item in scheduled_groups)
                         else min(2, len(scheduled_groups)))
        if group_workers <= 1:
            ordered_exports = sorted((replay_and_export(item) for item in scheduled_groups), key=lambda pair: pair[0])
        else:
            with ThreadPoolExecutor(max_workers=group_workers) as pool:
                ordered_exports = sorted(pool.map(replay_and_export, scheduled_groups), key=lambda pair: pair[0])
        exports = [pair[1] for pair in ordered_exports]
    modeled, data = work / "equal-images.txt", work / "equal-data.txt"
    modeled.write_bytes(b"".join(images.read_bytes() for images, _ in exports))
    data.write_bytes(b"".join(constants.read_bytes() for _, constants in exports))
    return modeled, data


def write_receipt(args, image, owned, checked):
    receipt = {"candidate": args.commit, "expectedCommit": args.revision, "toolchain": TOOLCHAIN,
               "ciRun": os.environ["GITHUB_RUN_ID"], "ciAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "permittedAxioms": AXIOMS, "verifierImage": image,
               "workflowSHA256": hashlib.sha256((args.trusted / WORKFLOW).read_bytes()).hexdigest(),
               "checked": [claim for claim in checked if claim_key(claim) in owned]}
    if args.scope != "all":
        receipt.update(scope=args.scope, corroborated=[claim for claim in checked if claim_key(claim) not in owned])
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Checked {len(checked)} equal claims for {args.commit}")


def verifier_image(args):
    if args.verifier_image is None:
        value = subprocess.check_output(["docker", "build", "--quiet", str(args.trusted / "platform/linux")],
                                        text=True).strip().splitlines()[-1]
    else:
        value = args.verifier_image
        found = subprocess.check_output(["docker", "image", "inspect", "--format", "{{.Id}}", value],
                                        text=True).strip()
        if found != value:
            raise ValueError("loaded equality verifier image differs from the workflow image")
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", value):
        raise ValueError(f"unexpected verifier container identity {value!r}")
    return value


def supplier_handoff(args):
    if getattr(args, "supplier_seed_only", False) and args.stage_supplier is None:
        raise ValueError("supplier seed staging requires --stage-supplier")
    if args.stage_supplier is None and args.restore_supplier is None:
        return None, None
    if (args.scope not in (*IDENTITY_SCOPES, *ENR_SCOPES)
            or any(getattr(args, field, None) is not None
                   for field in ("riscv_source", "imported_source", "keccak_source"))):
        raise ValueError("supplier transfer requires a pinned identity or ENR scope")
    if args.stage_supplier is not None:
        if args.restore_supplier is not None:
            raise ValueError("cannot stage and restore in the same job")
        return (args.stage_supplier, args.revision), None
    archive, digest = args.restore_supplier
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("missing trusted supplier digest")
    return None, (Path(archive).resolve(), args.revision, digest)


def expected_handoff(args):
    stage_exp = getattr(args, "stage_expected", None)
    restore_exp = getattr(args, "restore_expected", None)
    if stage_exp is None and restore_exp is None:
        return None, None
    scope_isa = {**{isa: isa for isa in TARGETS}, **IDENTITY_SCOPES, **ENR_SCOPES, **ENCODE_SCOPES}
    if (args.scope not in scope_isa
            or any(getattr(args, field, None) is not None
                   for field in ("riscv_source", "imported_source", "keccak_source"))):
        raise ValueError("expected build transfer requires a pinned per-ISA scope")
    isa = scope_isa[args.scope]
    if stage_exp is not None:
        if restore_exp is not None:
            raise ValueError("cannot stage and restore expected build in the same job")
        if args.scope not in IDENTITY_SCOPES:
            raise ValueError("expected build staging requires an identity scope")
        return (Path(stage_exp), args.revision, isa), None
    archive, digest = restore_exp
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("missing trusted expected build digest")
    return None, (Path(archive).resolve(), args.revision, isa, digest)


def overlay_handoff(args):
    stage_ov = getattr(args, "stage_overlay", None)
    restore_ov = getattr(args, "restore_overlay", None)
    if stage_ov is None and restore_ov is None:
        return None, None
    overlay_scopes = {**IDENTITY_SCOPES, **ENR_SCOPES}
    if (args.scope not in overlay_scopes
            or any(getattr(args, field, None) is not None
                   for field in ("riscv_source", "imported_source", "keccak_source"))):
        raise ValueError("identity overlay transfer requires a pinned identity or ENR scope")
    isa = overlay_scopes[args.scope]
    if stage_ov is not None:
        if restore_ov is not None:
            raise ValueError("cannot stage and restore identity overlay in the same job")
        return (Path(stage_ov), args.revision, isa), None
    archive, digest = restore_ov
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("missing trusted identity overlay digest")
    return None, (Path(archive).resolve(), args.revision, isa, digest)


def issue(args):
    stage, restore = supplier_handoff(args)
    stage_exp, restore_exp = expected_handoff(args)
    stage_ov, restore_ov = overlay_handoff(args)
    if stage is not None and (stage_exp is not None or (restore_exp is not None and stage_ov is None)):
        raise ValueError("cannot combine supplier staging with expected build transfer")
    if stage_ov is not None and (stage is None or restore_exp is None or getattr(args, "supplier_seed_only", False)):
        raise ValueError("identity overlay staging requires supplier staging and restored expected build")
    if restore_ov is not None and restore is None:
        raise ValueError("identity overlay restore requires restored supplier build")
    if stage_exp is not None and (restore is not None or restore_ov is not None):
        raise ValueError("cannot combine expected build staging with supplier restore")
    registered = read_claims(args.trusted)
    check_context(args, registered)
    if not registered:
        raise ValueError("the externally selected revision registers no equal claims")
    claims = scoped_claims(registered, args.scope)
    has_identity = any(IMPORTED["identity_import"](imported_call(claim)) for claim in claims)
    if args.scope in IDENTITY_SCOPES and not has_identity:
        raise ValueError("the ID Verify scope requires a registered identity claim")
    if args.id_verify_vectors is not None and not has_identity:
        raise ValueError("identity vectors require a scope with a registered identity claim")
    owned = {claim_key(claim) for claim in owned_claims(registered, args.scope)}
    lean = Path(shutil.which("lean")).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if not version.startswith("Lean (version 4.29.1,"):
        raise ValueError(f"unexpected Lean version: {version}")
    image = verifier_image(args)
    if stage_exp is not None:
        build_expected(args.trusted, claims)
        digest = IMPORTED["stage_expected"](args.trusted, *stage_exp)
        # Only the build digest leaves this step. It cannot publish a fragment.
        args.output.write_text(digest + "\n")
        return
    if not claims:
        write_receipt(args, image, owned, [])
        return
    imports = [claim for claim in claims if imported_call(claim)]
    riscv = [claim for claim in imports if IMPORTED["riscv_import"](imported_call(claim))]
    gcm = [claim for claim in imports if IMPORTED["gcm_import"](imported_call(claim))]
    ctr = [claim for claim in imports if IMPORTED["ctr_import"](imported_call(claim))]
    identity = [claim for claim in imports if IMPORTED["identity_import"](imported_call(claim))]
    encoders = [claim for claim in imports if packet_encoder(claim)]
    other_imports = [claim for claim in imports if claim not in riscv and claim not in gcm and claim not in encoders
                     and claim not in ctr and claim not in identity and not encoder_caller(claim)]

    def identity_plan_for(isa, support_plan):
        group = [claim for claim in identity if claim["isa"] == isa]
        enr = any(imported_call(c) in IMPORTED["ENR"].values() for c in group)
        verify_id = any(c["function"] == "discv5_id_verify" for c in group)
        signing = any(c["function"] == "discv5_id_sign" for c in group)
        if signing:
            support = list(support_plan[isa])
        elif verify_id:
            support = [m for m in support_plan[isa]
                       if m.startswith(("Proofs.Discv5IDVerify", "Proofs.Discv5DeriveKeys"))]
        else:
            support = []
        support.extend(c["expectedModule"] for c in group if c["function"] == "discv5_derive_keys")
        curve_images = verify_id or enr
        if enr:
            support.append(IMPORTED["ENR_SUPPORT"][isa])
            if isa == "arm64" and any(c["function"] == "discv5_handle_message" and
                                      c["isa"] == isa for c in claims):
                support.append("RlpProofs.ARM64.DecodeEqual")
            support.extend(c["expectedModule"] for c in claims if enr_caller(c) and c["isa"] == isa)
        return enr, verify_id, signing, support, curve_images

    with tempfile.TemporaryDirectory(prefix="discv5-equal-", dir=os.environ.get("RUNNER_TEMP")) as directory:
        work = Path(directory).resolve()
        support_plan = identity_support_plan(args.trusted, registered) if identity else None
        runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve() if os.environ.get("RUNNER_TEMP") else None
        if stage is not None:
            seed_supplier = None
            raw_seed = getattr(args, "seed_supplier", None)
            if raw_seed is not None:
                seed_archive, seed_sha = raw_seed
                if not re.fullmatch("[0-9a-f]{64}", seed_sha):
                    raise ValueError("missing seed supplier sha256")
                seed_supplier = (Path(seed_archive).resolve(), seed_sha)
            for isa in sorted({claim["isa"] for claim in identity}):
                enr, verify_id, signing, support, _ = identity_plan_for(isa, support_plan)
                staged_supplier = IMPORTED["prepare_supplier_checkout"](args.trusted, work, isa)
                digest = IMPORTED["build_id_verify_overlay"](
                    args.trusted, lean, None, image, docker, staged_supplier, staged_supplier, support, isa,
                    enr=enr, identity=verify_id, signing=signing, stage=stage, seed_supplier=seed_supplier,
                    seed_only=getattr(args, "supplier_seed_only", False))
                if seed_supplier is not None and runner_temp and seed_supplier[0].is_relative_to(runner_temp):
                    seed_supplier[0].unlink(missing_ok=True)
                if stage_ov is not None:
                    subprocess.run(["lake", "build", "+EthLib.Base.Bytes:olean"], cwd=args.trusted, check=True)
                    IMPORTED["restore_expected"](args.trusted, *restore_exp)
                    if runner_temp and restore_exp[0].is_relative_to(runner_temp):
                        restore_exp[0].unlink(missing_ok=True)
                    lean_path = build_expected(args.trusted, claims)
                    if isa == "riscv64":
                        riscv_source, _, riscv_path = IMPORTED["build_overlay"](
                            args.trusted, [claim for claim in claims if IMPORTED["riscv_overlay"](claim)],
                            lean, lean_path, image, docker, args.riscv_source, crypto_seed=staged_supplier)
                        inherited, native, provider = riscv_path, riscv_source, riscv_source
                    else:
                        inherited_claims = [claim for claim in claims
                                            if challenge_new(claim) and not IMPORTED["riscv_overlay"](claim)]
                        imported_source, keccak_source, overlay_path = IMPORTED["build_overlay"](
                            args.trusted, other_imports + inherited_claims, lean, lean_path, image, docker,
                            args.imported_source, args.keccak_source, enr=enr, crypto_seed=staged_supplier)
                        inherited, native, provider = overlay_path, imported_source, keccak_source
                    overlay_digest = IMPORTED["build_id_verify_overlay"](
                        args.trusted, lean, inherited, image, docker, native, provider, support, isa,
                        enr=enr, identity=verify_id, signing=signing,
                        restore=(stage[0], stage[1], digest), stage_overlay=stage_ov)
                    Path(f"{stage_ov[0]}.digest").write_text(overlay_digest + "\n")
                # Only the build digest leaves this step. It cannot publish a fragment.
                args.output.write_text(digest + "\n")
                return
            raise ValueError("supplier staging requires an identity or ENR scope")
        supplier_seed = None
        crypto_seed = None
        if restore is not None and identity:
            for isa in sorted({claim["isa"] for claim in identity}):
                enr, verify_id, signing, support, _ = identity_plan_for(isa, support_plan)
                seeded_supplier = IMPORTED["prepare_supplier_checkout"](args.trusted, work, isa)
                supplier_seed = IMPORTED["build_id_verify_overlay"](
                    args.trusted, lean, None, image, docker, seeded_supplier, seeded_supplier, support, isa,
                    enr=enr, identity=verify_id, signing=signing, restore=restore, pre_restore_only=True)
                crypto_seed = supplier_seed
            if runner_temp and restore[0].is_relative_to(runner_temp):
                restore[0].unlink(missing_ok=True)
        elif getattr(args, "seed_supplier", None) is not None:
            seed_archive, seed_sha = args.seed_supplier
            if not re.fullmatch("[0-9a-f]{64}", seed_sha):
                raise ValueError("missing seed supplier sha256")
            seed_path = Path(seed_archive).resolve()
            actual_sha = hashlib.sha256()
            with seed_path.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    actual_sha.update(block)
            if actual_sha.hexdigest() != seed_sha:
                raise ValueError("wrong seed supplier archive digest")
            scope_isa = {**{isa: isa for isa in TARGETS}, **IDENTITY_SCOPES, **ENR_SCOPES, **ENCODE_SCOPES}[args.scope]
            seeded_supplier = IMPORTED["prepare_supplier_checkout"](args.trusted, work, scope_isa)
            subprocess.run(["lake", "build", "+EthLib.Base.Bytes:olean"], cwd=seeded_supplier, check=True)
            for existing in IMPORTED["supplier_roots"](seeded_supplier):
                shutil.rmtree(seeded_supplier / existing)
            subprocess.run(["tar", "--zstd", "--no-same-owner", "-xf", seed_path], cwd=seeded_supplier, check=True)
            supplier_seed = seeded_supplier
            crypto_seed = supplier_seed
            if runner_temp and seed_path.is_relative_to(runner_temp):
                seed_path.unlink(missing_ok=True)
        if restore_exp is not None:
            subprocess.run(["lake", "build", "+EthLib.Base.Bytes:olean"], cwd=args.trusted, check=True)
            IMPORTED["restore_expected"](args.trusted, *restore_exp)
            if runner_temp and restore_exp[0].is_relative_to(runner_temp):
                restore_exp[0].unlink(missing_ok=True)
        else:
            IMPORTED["seed_matching_packages"](crypto_seed, args.trusted)
        lean_path = build_expected(args.trusted, claims)
        imported_source = keccak_source = riscv_source = riscv_path = None
        overlay_path = lean_path
        gcm_source = gcm_path = None
        ctr_providers = {}
        if other_imports:
            inherited = [claim for claim in claims if challenge_new(claim) and not IMPORTED["riscv_overlay"](claim)]
            imported_source, keccak_source, overlay_path = IMPORTED["build_overlay"](
                args.trusted, other_imports + inherited, lean, lean_path, image, docker,
                args.imported_source, args.keccak_source,
                enr=any(imported_call(c) in IMPORTED["ENR"].values() for c in identity),
                crypto_seed=crypto_seed)
            crypto_seed = supplier_seed or keccak_source or imported_source or crypto_seed
        if riscv:
            riscv_source, _, riscv_path = IMPORTED["build_overlay"](
                args.trusted, [claim for claim in claims if IMPORTED["riscv_overlay"](claim)],
                lean, lean_path, image, docker, args.riscv_source, crypto_seed=crypto_seed)
            crypto_seed = supplier_seed or riscv_source or crypto_seed
        if gcm:
            _, gcm_source, gcm_path = IMPORTED["build_overlay"](
                args.trusted, gcm, lean, lean_path, image, docker, args.imported_source, args.keccak_source,
                crypto_seed=crypto_seed)
            crypto_seed = supplier_seed or gcm_source or crypto_seed
        for isa in sorted({claim["isa"] for claim in ctr}):
            selected = [claim for claim in ctr if claim["isa"] == isa]
            ctr_providers[isa] = IMPORTED["build_ctr_overlay"](
                args.trusted, selected, lean, lean_path, image, docker, args.keccak_source,
                crypto_seed=crypto_seed)
            crypto_seed = supplier_seed or ctr_providers[isa][0]
        sources = tuple(source for source in (imported_source, keccak_source) if source is not None)
        identity_providers = {}
        signing_exports = {}
        supplier = None
        if identity:
            for isa in sorted({claim["isa"] for claim in identity}):
                enr, verify_id, signing, support, curve_images = identity_plan_for(isa, support_plan)
                inherited, native, provider, provider_sources = (
                    (riscv_path, riscv_source, riscv_source, (riscv_source,)) if isa == "riscv64"
                    else (overlay_path, imported_source, keccak_source, sources))
                path = IMPORTED["build_id_verify_overlay"](
                    args.trusted, lean, inherited, image, docker, native, provider, support, isa,
                    enr=enr, identity=verify_id, signing=signing, stage=stage,
                    restore=(None if supplier_seed is not None else restore),
                    restored_seed=supplier_seed,
                    restore_overlay=restore_ov)
                identity_providers[isa] = path, provider_sources
                check_identity_vectors(args, image, lean, path)
                if curve_images:
                    exported = work / f"signing-{isa}.txt"
                    export = docker(image, args.trusted, ((args.trusted, "ro"), (lean.parent.parent, "ro")), stack_bytes=REPLAY_STACK_BYTES)
                    exported.write_bytes(subprocess.check_output(export + [
                        "env", f"LEAN_PATH={path}", str(lean), STACK, "-DwarningAsError=true", "--run",
                        "tests/runner/lean/SigningImages.lean"]))
                    signing_exports[isa] = exported
                supplier = provider
            if restore is not None and runner_temp and restore[0].is_relative_to(runner_temp):
                restore[0].unlink(missing_ok=True)
            if restore_ov is not None and runner_temp and restore_ov[0].is_relative_to(runner_temp):
                restore_ov[0].unlink(missing_ok=True)
        # The ENR scope owns OnNodes, including on the staged RISC-V lane.
        # Only a completed, audited Identity build can supply the record decoder.
        on_nodes = {c["isa"] for c in claims if c["function"] == "discv5_on_nodes"}
        encoder_providers = {}
        for claim in encoders:
            encoder_providers[claim["isa"]] = IMPORTED["build_ctr_overlay"](
                args.trusted, [claim], lean, lean_path, image, docker, args.keccak_source,
                record_path=(identity_providers[claim["isa"]][0] if claim["isa"] in on_nodes else None),
                message=any(encoder_caller(c) and c["isa"] == claim["isa"] for c in claims),
                reply=any(c["function"] == "discv5_reply" and c["isa"] == claim["isa"] for c in claims),
                handshake=any(c["function"] == "discv5_on_handshake" and c["isa"] == claim["isa"] for c in claims),
                on_packet=any(c["function"] == "discv5_on_message_packet" and c["isa"] == claim["isa"] for c in claims),
                dispatch=any(c["function"] == "discv5_handle_message" and c["isa"] == claim["isa"] for c in claims),
                timers=any(c["function"] == "discv5_timers" and c["isa"] == claim["isa"] for c in claims),
                on_pong=any(c["function"] == "discv5_on_pong" and c["isa"] == claim["isa"] for c in claims),
                on_findnode=any(c["function"] == "discv5_on_findnode" and c["isa"] == claim["isa"] for c in claims),
                request_end=any(c["function"] == "discv5_request_end" and c["isa"] == claim["isa"] for c in claims),
                lookup_start=any(c["function"] == "discv5_lookup_start" and c["isa"] == claim["isa"] for c in claims),
                lookup=any(c["function"] == "discv5_lookup_advance" and c["isa"] == claim["isa"] for c in claims),
                requests=any(c["function"] in {"discv5_request_start", "discv5_requests_resend"}
                             and c["isa"] == claim["isa"] for c in claims),
                pack=any(c["function"] == "discv5_nodes_pack" and c["isa"] == claim["isa"] for c in claims),
                nodes=any(c["function"] == "discv5_nodes_send" and c["isa"] == claim["isa"] for c in claims),
                ping=any(c["function"] == "discv5_on_ping" and c["isa"] == claim["isa"] for c in claims),
                talk=any(c["function"] == "discv5_on_talkreq" and c["isa"] == claim["isa"] for c in claims),
                crypto_seed=crypto_seed)
            crypto_seed = supplier_seed or encoder_providers[claim["isa"]][0]
        if supplier_seed is not None and supplier_seed != supplier:
            shutil.rmtree(supplier_seed, ignore_errors=True)
        modeled_images, modeled_data = check_proof_groups(
            args, claims, image, lean, lean_path, overlay_path, sources, work, riscv_path, riscv_source,
            gcm_path, gcm_source, ctr_providers, identity_providers, encoder_providers)
        command = docker(image, args.trusted, ((args.trusted, "ro"), (args.build, "ro"), (work, "ro")))
        image_arguments = ["python3", "-I", "tests/runner/check_equal_images.py",
                           REGISTRY, str(modeled_images), str(args.build), "--modeled-data", str(modeled_data),
                           "--scope", args.scope]
        if imported_source is not None:
            image_arguments += ["--imported-source", str(imported_source)]
        if keccak_source is not None:
            image_arguments += ["--keccak-source", str(keccak_source)]
        if riscv_source is not None:
            image_arguments += ["--riscv-source", str(riscv_source)]
        if supplier is not None:
            image_arguments += ["--identity-supplier", str(supplier)]
        for isa, exported in signing_exports.items():
            image_arguments += ["--signing-images", isa, str(exported)]
        if gcm_source is not None:
            image_arguments += ["--gcm-source", str(gcm_source)]
        for isa, (source, _) in ctr_providers.items():
            image_arguments += ["--ctr-source", isa, str(source)]
        for isa, (source, path) in encoder_providers.items():
            program = work / f"PacketImages_{isa}.lean"
            program.write_text(IMPORTED["PACKET_ENCODE"]["export_source"](isa))
            exported = work / f"packet-images-{isa}.txt"
            export = docker(image, args.trusted, ((args.trusted, "ro"), (work, "ro"), (lean.parent.parent, "ro")), stack_bytes=REPLAY_STACK_BYTES)
            exported.write_bytes(subprocess.check_output(export + [
                "env", f"LEAN_PATH={path}", str(lean), STACK, "-DwarningAsError=true", "--run", str(program)]))
            image_arguments += ["--encoder-source", isa, str(source), str(exported)]
        output = subprocess.check_output(command + image_arguments, text=True)
        checked = json.loads(output)
        if imported_source is not None:
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, overlay_path, docker,
                                               [claim for claim in checked
                                                if not identity_caller(claim) and not packet_encoder(claim)
                                                and not encoder_caller(claim) and not IMPORTED["gcm_import"](imported_call(claim))
                                                and not IMPORTED["ctr_import"](imported_call(claim))
                                                and not IMPORTED["riscv_import"](imported_call(claim))
                                                and not IMPORTED["identity_import"](imported_call(claim))])
        for isa, (path, _) in identity_providers.items():
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, path, docker,
                                               [claim for claim in checked if claim["isa"] == isa and
                                                (IMPORTED["identity_import"](imported_call(claim)) or identity_caller(claim))])
        if riscv_source is not None:
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, riscv_path, docker,
                                               [claim for claim in checked if IMPORTED["riscv_import"](imported_call(claim))])
        if gcm_source is not None:
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, gcm_path, docker,
                                               [claim for claim in checked if IMPORTED["gcm_import"](imported_call(claim))])
        for isa, (_, path) in encoder_providers.items():
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, path, docker,
                                               [c for c in checked if c["isa"] == isa and (packet_encoder(c) or c["function"] == "discv5_handle_message")])
        for isa, (_, path) in ctr_providers.items():
            IMPORTED["check_linked_branches"](args.trusted, work, image, lean, path, docker,
                                               [claim for claim in checked if claim["isa"] == isa
                                                and IMPORTED["ctr_import"](imported_call(claim))])
    write_receipt(args, image, owned, checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("candidate", "trusted", "build", "output"):
        parser.add_argument("--" + key, type=lambda value: Path(value).resolve(), required=True)
    parser.add_argument("--stage-supplier", type=lambda value: Path(value).resolve())
    parser.add_argument("--supplier-seed-only", action="store_true")
    parser.add_argument("--seed-supplier", nargs=2, metavar=("ARCHIVE", "SHA256"))
    parser.add_argument("--restore-supplier", nargs=2, metavar=("ARCHIVE", "DIGEST"))
    parser.add_argument("--stage-expected", type=lambda value: Path(value).resolve())
    parser.add_argument("--restore-expected", nargs=2, metavar=("ARCHIVE", "DIGEST"))
    parser.add_argument("--stage-overlay", type=lambda value: Path(value).resolve())
    parser.add_argument("--restore-overlay", nargs=2, metavar=("ARCHIVE", "DIGEST"))
    parser.add_argument("--scope", choices=("all", *EQUAL_SCOPES), default="all")
    parser.add_argument("--verifier-image")
    parser.add_argument("--id-verify-vectors", type=lambda value: Path(value).resolve())
    parser.add_argument("--imported-source", type=lambda value: Path(value).resolve())
    parser.add_argument("--keccak-source", type=lambda value: Path(value).resolve())
    parser.add_argument("--riscv-source", type=lambda value: Path(value).resolve())
    for key in ("revision", "commit"):
        parser.add_argument("--" + key, required=True)
    issue(parser.parse_args())
