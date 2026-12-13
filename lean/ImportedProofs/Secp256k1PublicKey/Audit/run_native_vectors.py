"""Run public-key vectors against both checked images on their target OS and ISA."""

import argparse
from contextlib import contextmanager
import ctypes
import hashlib
import json
import mmap
from pathlib import Path
import platform
import sys
import sysconfig

if not __debug__:
    raise RuntimeError("Run the vector harness with assertions enabled")

sys.dont_write_bytecode = True

PROOF = Path(__file__).resolve().parent
VECTORS_SHA256 = "bddc401e808d2d99b24a2c1f25b37c25af782d97bbfdf79f42dec839b49b25e8"


OS_NAME = {"Linux": "linux", "Darwin": "macos", "Windows": "windows"}
ARCHITECTURE = {
    "x86_64": "x86_64", "amd64": "x86_64",
    "aarch64": "arm64", "arm64": "arm64", "riscv64": "riscv64",
}


def host_target():
    system = platform.system()
    machine = platform.machine().lower()
    if system == "Windows":
        machine = sysconfig.get_platform().removeprefix("win-")
    return f"{OS_NAME[system]}-{ARCHITECTURE[machine]}"


@contextmanager
def executable_text(code, target, entry_offset, linked_address):
    # AArch64 ADRP addresses use architectural 4 KiB pages.
    padding = linked_address % 4096
    if target.startswith("windows-"):
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        alloc = kernel.VirtualAlloc
        alloc.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.c_uint32)
        alloc.restype = ctypes.c_void_p
        release = kernel.VirtualFree
        release.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32)
        release.restype = ctypes.c_int
        protect = kernel.VirtualProtect
        protect.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32))
        protect.restype = ctypes.c_int
        current_process = kernel.GetCurrentProcess
        current_process.restype = ctypes.c_void_p
        flush = kernel.FlushInstructionCache
        flush.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)
        flush.restype = ctypes.c_int
        thunk_size = 31 if target == "windows-x86_64" else 0
        size = padding + len(code) + thunk_size
        base = alloc(None, size, 0x3000, 0x04)
        if not base:
            raise ctypes.WinError(ctypes.get_last_error())
        try:
            ctypes.memmove(base + padding, code, len(code))
            entry = base + padding + entry_offset
            if thunk_size:
                # Preserve the Windows nonvolatile argument registers, align the
                # stack, and move the C ABI arguments to the core entry registers.
                thunk = bytes.fromhex("57 56 48 83 ec 08 48 89 cf 48 89 d6 48 b8")
                thunk += entry.to_bytes(8, "little")
                thunk += bytes.fromhex("ff d0 48 83 c4 08 5e 5f c3")
                assert len(thunk) == thunk_size
                entry = base + padding + len(code)
                ctypes.memmove(entry, thunk, thunk_size)
            old_protection = ctypes.c_uint32()
            if not protect(base, size, 0x20, ctypes.byref(old_protection)):
                raise ctypes.WinError(ctypes.get_last_error())
            if not flush(current_process(), base, size):
                raise ctypes.WinError(ctypes.get_last_error())
            yield entry
        finally:
            release(base, 0, 0x8000)
        return

    system = ctypes.CDLL(None, use_errno=True)
    protect = system.mprotect
    protect.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int)
    protect.restype = ctypes.c_int
    size = padding + len(code)
    with mmap.mmap(-1, size, prot=mmap.PROT_READ | mmap.PROT_WRITE) as mapped:
        mapped.seek(padding)
        mapped.write(code)
        base = ctypes.addressof(ctypes.c_char.from_buffer(mapped))
        if protect(base, size, mmap.PROT_READ | mmap.PROT_EXEC):
            raise OSError(ctypes.get_errno(), "Could not map checked native text executable")
        if target == "macos-arm64":
            invalidate = system.sys_icache_invalidate
            invalidate.argtypes = (ctypes.c_void_p, ctypes.c_size_t)
            invalidate.restype = None
            invalidate(base + padding, len(code))
        yield base + padding + entry_offset


def load_vectors():
    source = (PROOF / "public-key-vectors.json").read_text(encoding="utf-8").encode("utf-8")
    assert hashlib.sha256(source).hexdigest() == VECTORS_SHA256
    vectors = json.loads(source)
    assert sorted(row["status"] for row in vectors) == [0] * 210 + [4] * 4
    return vectors


def run_vectors(path, checked, vectors):
    raw = path.read_bytes()
    checksum = hashlib.sha256(raw).hexdigest()
    assert checksum == checked["sha256"], path
    target = checked["target"]
    address, end = checked["mapped_text"]
    offset = checked["file_offset"]
    code = raw[offset:offset + end - address]
    entry_offset = checked["entry_offset"]
    assert len(code) == end - address and 0 <= entry_offset < len(code)
    call_type = ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_void_p, ctypes.c_void_p)
    with executable_text(code, target, entry_offset, address) as native_address:
        public_key = call_type(native_address)
        observed = []
        for row in vectors:
            name = row["name"]
            scalar = bytes.fromhex(row["scalar"])
            expected = bytes.fromhex(row["encoded"])
            assert len(scalar) == 32 and len(expected) == 33
            source = ctypes.create_string_buffer(scalar, len(scalar))
            blank = bytes((0xA5,)) * 65
            output = ctypes.create_string_buffer(blank, len(blank))
            status = public_key(ctypes.addressof(source), ctypes.addressof(output) + 16)
            assert status == row["status"], (path, name, status)
            expected_bytes = blank if status else blank[:16] + expected + blank[-16:]
            assert output.raw == expected_bytes, (path, name, output.raw.hex())
            assert source.raw == scalar, (path, name, "input changed")
            observed.append({"name": name, "status": status, "output": output.raw[16:49].hex()})
    return {"artifact": path.name, "sha256": checksum, "vectors": observed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--target", required=True)
    args = parser.parse_args()
    target = host_target()
    if args.target != target:
        parser.error(f"The requested target is {args.target}, and this Python process is {target}")
    suffix = ".exe" if target.startswith("windows-") else ""
    receipts = json.loads((PROOF / "hosted-vector-inputs-49069540671.json").read_text())
    vectors = load_vectors()
    results = [
        run_vectors(args.artifacts / target / row["artifact"], row, vectors)
        for row in receipts if row["target"] == target
    ]
    assert [row["artifact"] for row in results] == [f"node{suffix}", f"runner{suffix}"], target
    print(json.dumps(results, indent=2))
