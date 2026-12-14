"""Check the linked A64 ENR decoder entry, its key table and direct calls."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
from struct import unpack_from
from subprocess import check_output

ROOT = Path(__file__).resolve().parents[2]
LOADER = runpy.run_path(str(ROOT / "lean/ImportedProofs/Discv5RLPDecode/validation/loader.py"))
SYMBOLS = {
    "zero": "discv5_zero",
    "rlpDecode": "rlp_decode",
    "loadBE": "discv5_load_be",
    "copy": "discv5_copy",
    "decompress": "crypto_secp256k1_decompress",
    "hash": "discv5_hash",
    "rlpHeader": "discv5_rlp_header",
    "verify": "crypto_secp256k1_verify",
}


def read_model(path):
    source = path.read_text()

    def body(name):
        return re.search(rf"^def {name} : [^\n]+ :=\n\s*\[([^\]]+)\]", source, re.M)[1]

    def numbers(name):
        return [int(value, 0) for value in re.findall(r"0x[0-9a-f]+|\b[0-9]+\b", body(name))]

    words = numbers("fixedWords")
    keys = bytes(numbers("keyTable"))
    sites = {
        int(offset, 16): SYMBOLS[callee]
        for offset, callee in re.findall(r"\((0x[0-9a-f]+), \.(\w+)\)", body("callSites"))
    }
    key_offset = int(re.search(r"^def keyTableOffset : Nat := (0x[0-9a-f]+)$", source, re.M)[1], 16)
    if key_offset != 4 * len(words):
        raise ValueError("key table does not follow the instruction extent")
    if set(sites) != {4 * i for i, word in enumerate(words) if word >> 26 == 0b100101}:
        raise ValueError("call sites differ from the BL instructions")
    return words, keys, sites, key_offset


def relocations(path, blob, platform, llvm):
    base = 0
    if platform == "linux":
        listing = check_output(
            [llvm / "llvm-readobj", "--relocations", "--dyn-relocations", "--dynamic-table", path], text=True
        )
        if "TEXTREL" in listing:
            raise ValueError(f"{path}: text relocations")
        pattern = r"^\s*0x([a-f0-9]+) R_"
    elif platform == "windows":
        listing = check_output([llvm / "llvm-readobj", "--coff-basereloc", path], text=True)
        pattern = r"Address: 0x([a-f0-9]+)"
        pe = unpack_from("<I", blob, 60)[0]
        base = unpack_from("<Q", blob, pe + 24 + 24)[0]
    else:
        headers = check_output([llvm / "llvm-objdump", "--macho", "--private-headers", path], text=True)
        if "LC_DYLD_CHAINED_FIXUPS" in headers:
            raise ValueError(f"{path}: unsupported chained fixups")
        listing = check_output(
            [llvm / "llvm-objdump", "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind", path],
            text=True,
        )
        pattern = r"^\s*__\S+\s+__\S+\s+0x([a-f0-9]+)"
    return [base + int(offset, 16) for offset in re.findall(pattern, listing, re.I | re.M)]


def linked_symbols(path, llvm):
    listing = check_output([llvm / "llvm-nm", "-an", path], text=True)
    wanted = set(SYMBOLS.values()) | {"discv5_enr_decode"}
    found = {}
    for address, name in re.findall(r"^([0-9a-f]+) [tT] _?(\w+)$", listing, re.M):
        if name in wanted:
            if name in found:
                raise ValueError(f"{path}: duplicate symbol {name}")
            found[name] = int(address, 16)
    if found.keys() != wanted:
        raise ValueError(f"{path}: missing symbols {sorted(wanted - found.keys())}")
    return found


def check(path, llvm, platform, model):
    words, keys, sites, key_offset = model
    blob = path.read_bytes()
    symbols = linked_symbols(path, llvm)
    entry = symbols["discv5_enr_decode"]
    start, text = LOADER["read_text"](llvm, path, "__text" if platform == "macos" else ".text")
    offset = entry - start
    native = text[offset:offset + key_offset + len(keys)]
    if len(native) != key_offset + len(keys) or native[key_offset:] != keys:
        raise ValueError(f"{path}: key table bytes differ")
    maps = tuple(LOADER["executable_mappings"](blob, platform, "ARM64"))
    LOADER["check_mapping"](blob, maps, entry, native)
    targets = []
    for i, expected in enumerate(words):
        pc = 4 * i
        actual = unpack_from("<I", native, pc)[0]
        if pc in sites:
            if actual >> 26 != 0b100101:
                raise ValueError(f"{path}: expected BL at {pc:#x}")
            immediate = actual & 0x3FFFFFF
            displacement = (immediate - (1 << 26) if immediate >> 25 else immediate) * 4
            target = entry + pc + displacement
            if target != symbols[sites[pc]]:
                raise ValueError(f"{path}: wrong target at {pc:#x}, expected {sites[pc]}")
            targets.append({"site": pc, "target": target, "symbol": sites[pc]})
        elif actual != expected:
            raise ValueError(f"{path}: word differs at {pc:#x}")
    for addr in relocations(path, blob, platform, llvm):
        if addr + 8 > entry and addr < entry + len(native):
            raise ValueError(f"{path}: loader fixup in the ENR image at {addr:#x}")
    return {
        "artifact": str(path),
        "sha256": sha256(blob).hexdigest(),
        "entry": entry,
        "key_table_offset": key_offset,
        "span": len(native),
        "calls": targets,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--model", type=Path, default=ROOT / "lean/Models/Discv5ENRDecodeARM64Image.lean")
    args = parser.parse_args()
    model = read_model(args.model)
    receipts = []
    for platform in ("linux", "macos", "windows"):
        for name in ("node", "runner"):
            suffix = ".exe" if platform == "windows" else ""
            executable = args.build / f"{platform}-arm64" / (name + suffix)
            receipts.append(check(executable, args.llvm, platform, model))
    args.receipt.write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    main()
