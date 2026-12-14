"""Compare the pinned Extract, HMAC and SHA-256 images to linked executables."""
from argparse import ArgumentParser
from hashlib import file_digest, sha256
from pathlib import Path
import re
from struct import unpack_from
from subprocess import check_output


def read_text(llvm, executable, section_name):
    listing = check_output([llvm / "llvm-objdump", "-s", "-j", section_name, executable],
                           text=True)
    rows = {}
    for line in listing.splitlines():
        row = re.match(r"^\s+([0-9a-f]+) ((?:[0-9a-f]{8} ){0,3}[0-9a-f]{2,8})(?:\s{2,}|\s$)", line)
        if row is not None:
            rows[int(row[1], 16)] = bytes.fromhex(row[2])
    first, last = min(rows), max(rows)
    return first, b"".join(rows[address] for address in range(first, last + 1, 16))


def executable_mappings(blob, os, isa):
    """Find the file-backed, readable executable mappings selected by the loader."""
    if os == "linux":
        if blob[:6] != b"\x7fELF\x02\x01":
            raise ValueError("expected a little-endian ELF64 image")
        machine = unpack_from("<H", blob, 18)[0]
        if machine != {"ARM64": 183, "RISCV64": 243, "X86_64": 62}[isa]:
            raise ValueError("ELF machine differs from the checked profile")
        table = unpack_from("<Q", blob, 32)[0]
        stride, count = unpack_from("<HH", blob, 54)
        for entry in range(table, table + stride * count, stride):
            kind, flags, offset, address, _, size = unpack_from("<II4Q", blob, entry)
            if kind == 1 and flags & 7 == 5:
                yield address, offset, size
    elif os == "windows":
        pe = unpack_from("<I", blob, 60)[0]
        if blob[:2] != b"MZ" or blob[pe:pe + 4] != b"PE\0\0":
            raise ValueError("expected a PE image")
        machine, count = unpack_from("<HH", blob, pe + 4)
        if machine != {"ARM64": 0xaa64, "X86_64": 0x8664}[isa]:
            raise ValueError("PE machine differs from the checked profile")
        optional = pe + 24
        if unpack_from("<H", blob, optional)[0] != 0x20b:
            raise ValueError("expected a PE32+ image")
        base = unpack_from("<Q", blob, optional + 24)[0]
        table = optional + unpack_from("<H", blob, pe + 20)[0]
        for entry in range(table, table + 40 * count, 40):
            virtual_size, address, raw_size, offset = unpack_from("<4I", blob, entry + 8)
            flags = unpack_from("<I", blob, entry + 36)[0]
            if flags & 0xe0000000 == 0x60000000:
                yield base + address, offset, min(virtual_size, raw_size)
    else:
        magic, cpu, _, _, count = unpack_from("<5I", blob)
        if magic != 0xfeedfacf or cpu != {"ARM64": 0x100000c, "X86_64": 0x1000007}[isa]:
            raise ValueError("Mach-O architecture differs from the checked profile")
        command = 32
        for _ in range(count):
            kind, length = unpack_from("<II", blob, command)
            if kind == 0x19:
                address, _, offset, size, _, protection = unpack_from("<4Q2I", blob, command + 24)
                if protection & 7 == 5:
                    yield address, offset, size
            command += length


def check_mapping(blob, mappings, address, expected):
    matches = [(offset + address - mapped) for mapped, offset, size in mappings
               if mapped <= address and address + len(expected) <= mapped + size]
    if len(matches) != 1:
        raise ValueError(f"no unique file-backed RX span at {address:#x}")
    if blob[matches[0]:matches[0] + len(expected)] != expected:
        raise ValueError(f"loader bytes differ at {address:#x}")
