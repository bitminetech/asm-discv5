"""Exercise the verification ABI on exact native text on its supported host."""

import argparse
from contextlib import contextmanager
import ctypes
import hashlib
import mmap
import json
from pathlib import Path
import platform
import sysconfig

# Executable mapping follows the checked decompression harness.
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
def callable_text(code, target, entry_offset, linked_address):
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
        thunk = b""
        if target == "windows-x86_64":
            # Preserve the Windows nonvolatile argument registers and align the stack.
            # The four native arguments move into the shared core's SysV registers.
            prefix = bytes.fromhex("57 56 48 83 ec 08 48 89 cf 48 89 d6 4c 89 c2 4c 89 c9 e8")
            displacement = entry_offset - (len(code) + len(prefix) + 4)
            thunk = prefix + displacement.to_bytes(4, "little", signed=True)
            thunk += bytes.fromhex("48 83 c4 08 5e 5f c3")
        size = padding + len(code) + len(thunk)
        base = alloc(None, size, 0x3000, 0x04)
        if not base:
            raise ctypes.WinError(ctypes.get_last_error())
        try:
            ctypes.memmove(base + padding, code, len(code))
            entry = base + padding + entry_offset
            if thunk:
                entry = base + padding + len(code)
                ctypes.memmove(entry, thunk, len(thunk))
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


def run(path, row, vectors):
    raw = path.read_bytes()
    checksum = hashlib.sha256(raw).hexdigest()
    assert checksum == row["sha256"], path
    text_base, text_end = row["mapped_text"]
    begin = row["file_offset"]
    text = raw[begin:begin + text_end - text_base]
    assert len(text) == text_end - text_base
    assert 0 <= row["entry_offset"] < len(text)
    call_type = ctypes.CFUNCTYPE(ctypes.c_uint64, *([ctypes.c_void_p] * 4))
    with callable_text(text, row["target"], row["entry_offset"], text_base) as address:
        verify = call_type(address)
        for vector in vectors:
            inputs = [bytes.fromhex(vector[key]) for key in ("key", "hash", "signature")]
            sources = [ctypes.create_string_buffer(data, len(data)) for data in inputs]
            blank = b"\xa5" * 40
            output = ctypes.create_string_buffer(blank, len(blank))
            status = verify(*(ctypes.addressof(source) for source in sources), ctypes.addressof(output) + 16)
            assert status == vector["status"], (path, vector["name"], status)
            expected = blank
            if vector["output"] is not None:
                expected = blank[:16] + bytes.fromhex(vector["output"]) + blank[-16:]
            assert output.raw == expected, (path, vector["name"], output.raw.hex())
            assert [source.raw for source in sources] == inputs, (path, vector["name"], "input changed")
    return {"target": row["target"], "artifact": path.name, "sha256": checksum, "passed": len(vectors)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the vector harness with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--vectors-sha256", required=True)
    args = parser.parse_args()
    target = host_target()
    if args.target and args.target != target:
        parser.error(f"The requested target is {args.target}, and this Python process is {target}")
    vector_bytes = args.vectors.read_bytes()
    vector_hash = hashlib.sha256(vector_bytes).hexdigest()
    assert vector_hash == args.vectors_sha256, vector_hash
    vectors = json.loads(vector_bytes)
    rows = [row for row in json.loads(args.receipt.read_text()) if row["target"] == target]
    suffix = ".exe" if target.startswith("windows-") else ""
    assert [row["artifact"] for row in rows] == ["node" + suffix, "runner" + suffix], target
    print(json.dumps({
        "vectors_sha256": vector_hash,
        "results": [run(args.artifacts / target / row["artifact"], row, vectors) for row in rows],
    }, indent=2))
