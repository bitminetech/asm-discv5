#!/usr/bin/env python3
"""Check lift-x bodies and arithmetic callees in genuine native images."""

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path


SUPPLIER = "8d5954e13d12a42427acdfe4004679ca1c569168"
ASSEMBLY = "8d5954e13d12a42427acdfe4004679ca1c569168"
MODELS = {
    "mod_mul": "P256ModMulImage",
    "mod_pow": "P256ModPowImage",
    "mod_add": "ModularAddImage",
    "mod_sub": "ModularSubImage",
}
PROFILES = {
    "linux-arm64": "ARM64",
    "linux-riscv64": "RISCV64",
    "linux-x86_64": "X86_64",
    "macos-arm64": "ARM64",
    "macos-x86_64": "X86_64",
    "windows-arm64": "ARM64",
    "windows-x86_64": "X86_64",
}
LIFT_EXTENT = {"ARM64": 0x1DC, "RISCV64": 0x2C6, "X86_64": 0x246}
LIFT_CALLS = {
    "ARM64": (0x94, 0xA8, 0xBC, 0xD0, 0xE4, 0xF8, 0x158, 0x184),
    "RISCV64": (0x1BC, 0x1C8, 0x1D4, 0x1E6, 0x1F8, 0x204, 0x248, 0x26A),
    "X86_64": (0x99, 0xAC, 0xC1, 0xDA, 0xF3, 0x10A, 0x190, 0x1E6),
}
LIFT_CHILDREN = ("mod_mul", "mod_mul", "mod_mul", "mod_add", "mod_pow", "mod_mul", "mod_mul", "mod_sub")
POOL_OFFSETS = {
    "ARM64": (0xF28, 0x1058, 0x1098),
    "RISCV64": (0x1068, 0x1198, 0x11D8),
    "X86_64": (0x1358, 0x1488, 0x14C8),
}
POW_CALLS = {"ARM64": (112, 148), "RISCV64": (94, 130), "X86_64": (121, 164)}


def run(*args):
    return subprocess.check_output(args)


def pinned_models(supplier):
    result = {}
    for symbol, model in MODELS.items():
        source = run("git", "-C", supplier, "show", f"{SUPPLIER}:lean/Models/{model}.lean").decode()
        result[symbol] = {}
        for isa in set(PROFILES.values()):
            header = rf"namespace (?:Crypto\.P256\.\w+\.)?{isa}\n"
            body = re.search(header + r"(.*?)\nend ", source, re.S)[1]
            instructions = re.search(r"def instructions\s*:[^\n]*:=\s*\[(.*?)\n\]", body, re.S)[1]
            result[symbol][isa] = bytes(int(raw, 16) for raw in re.findall(r"0x([a-fA-F0-9]{2})\b", instructions))
    return result


def check_pinned_source(supplier):
    files = [f"asm/core/{isa}/secp256k1.s" for isa in ("arm64", "riscv64", "x86_64")]
    files.extend(f"platform/{os_name}/platform.inc" for os_name in ("linux", "macos", "windows"))
    files.extend(("include/crypto.inc", "include/secp256k1.inc"))
    source_hashes = {}
    for name in files:
        source = run("git", "-C", supplier, "show", f"{ASSEMBLY}:{name}")
        assert source == run(
            "git", "-C", supplier, "show", f"{SUPPLIER}:{name}"
        ), name
        source_hashes[name] = hashlib.sha256(source).hexdigest()
    return source_hashes


def text_bytes(llvm, image, section):
    output = run(llvm / "llvm-objdump", "-s", "-j", section, image).decode()
    rows = []
    for line in output.splitlines():
        row = re.match(r"^\s+([0-9a-f]+) ((?:[0-9a-f]{8} ){0,3}[0-9a-f]{2,8})(?:\s{2,}|\s$)", line)
        if row:
            rows.append((int(row[1], 16), bytes.fromhex(row[2])))
    assert rows, image
    for (start, chunk), (next_start, _) in zip(rows, rows[1:]):
        assert start + len(chunk) == next_start, (image, start)
    return rows[0][0], b"".join(chunk for _, chunk in rows)


def symbol_addresses(llvm, image):
    listing = run(llvm / "llvm-nm", "-an", image).decode()
    return {
        symbol: int(address, 16)
        for address, symbol in re.findall(
            r"^([0-9a-f]+) t crypto_secp256k1_(lift_x|mod_add|mod_sub|mod_pow|mod_mul)$",
            listing,
            re.M,
        )
    }


def arm64_word_target(word, address):
    assert word >> 26 == 0b100101, (word, address)
    delta = word & ((1 << 26) - 1)
    if delta >= 1 << 25:
        delta -= 1 << 26
    return address + 4 * delta


def call_target(at, address, isa):
    if isa == "ARM64":
        return arm64_word_target(int.from_bytes(at(address, 4), "little"), address)
    if isa == "X86_64":
        insn = at(address, 5)
        assert insn[0] == 0xE8, (address, insn)
        return address + 5 + int.from_bytes(insn[1:], "little", signed=True)
    word = int.from_bytes(at(address, 4), "little")
    assert word & 0xFFF == 0xEF, (address, word)
    offset = (word >> 21 & 0x3FF) << 1 | (word >> 20 & 1) << 11 | (word >> 12 & 0xFF) << 12
    return address + offset - ((word >> 31) << 20)


def constants():
    prime = 2**256 - 2**32 - 977
    radix = 2**256
    inverse = -pow(prime, -1, 2**64) % 2**64
    return (
        prime.to_bytes(32, "little") + inverse.to_bytes(8, "little")
        + (radix % prime).to_bytes(32, "little") + (radix**2 % prime).to_bytes(32, "little"),
        (7 * radix % prime).to_bytes(32, "little"),
        ((prime + 1) // 4).to_bytes(32, "little"),
    )


def check_native(llvm, image, profile, lower, lift, digest):
    relative = f"{profile}/{image.name}"
    sha = hashlib.sha256(image.read_bytes()).hexdigest()
    assert digest[f"union-artifacts/{relative}"] == sha, image
    anchor, contents = text_bytes(llvm, image, "__text" if profile.startswith("macos-") else ".text")
    entries = symbol_addresses(llvm, image)
    isa = PROFILES[profile]

    def at(address, size):
        start = address - anchor
        assert 0 <= start and start + size <= len(contents), (image, address, size)
        return contents[start:start + size]

    for symbol in MODELS:
        expected = lower[symbol][isa]
        assert at(entries[symbol], len(expected)) == expected, (image, symbol)
    for offset in POW_CALLS[isa]:
        address = entries["mod_pow"] + offset
        assert call_target(at, address, isa) == entries["mod_mul"], (image, "mod_pow", offset)

    base = entries["lift_x"]
    wrapper = at(base, LIFT_EXTENT[isa])
    assert wrapper == lift[isa], (image, "lift_x")
    for offset, target in zip(LIFT_CALLS[isa], LIFT_CHILDREN, strict=True):
        assert call_target(at, base + offset, isa) == entries[target], (image, offset)
    for offset, expected in zip(POOL_OFFSETS[isa], constants(), strict=True):
        assert at(base + offset, len(expected)) == expected, (image, offset)
    return {
        "artifact": relative,
        "sha256": sha,
        "symbols": entries,
        "covered": [*MODELS, "lift_x"],
        "lift_x_body_sha256": hashlib.sha256(wrapper).hexdigest(),
    }


def rebuild_lift_bodies(supplier, llvm):
    """Assemble from pinned Git contents in a staging directory, independent of the artifacts."""
    targets = {
        "ARM64": ("arm64", "aarch64-linux-gnu", ()),
        "RISCV64": ("riscv64", "riscv64-linux-gnu", ("-march=rv64gc", "-mabi=lp64d")),
        "X86_64": ("x86_64", "x86_64-linux-gnu", ()),
    }
    wrappers = {}
    with tempfile.TemporaryDirectory(prefix="lift-x-native-") as directory:
        work = Path(directory)
        for name in ("include/crypto.inc", "include/secp256k1.inc", "platform/linux/platform.inc"):
            (work / Path(name).name).write_bytes(run("git", "-C", supplier, "show", f"{ASSEMBLY}:{name}"))
        for isa, (source_path, triple, flags) in targets.items():
            asm = work / f"{source_path}.s"
            asm.write_bytes(run("git", "-C", supplier, "show", f"{ASSEMBLY}:asm/core/{source_path}/secp256k1.s"))
            obj = work / f"{source_path}.o"
            linked = work / f"{source_path}.elf"
            run(llvm / "clang", f"--target={triple}", *flags, "-I", work, "-c", asm, "-o", obj)
            # The segment only contains private secp256k1 calls and data. Link
            # to resolve these references and apply standard target relaxation.
            run(llvm / "ld.lld", "--entry=0", "--unresolved-symbols=ignore-all", obj, "-o", linked)
            origin, data = text_bytes(llvm, linked, ".text")
            start = symbol_addresses(llvm, linked)["lift_x"] - origin
            extent = LIFT_EXTENT[isa]
            assert 0 <= start and start + extent <= len(data), isa
            wrappers[isa] = data[start : start + extent]
    return wrappers


def modeled_wrappers(repo):
    models = repo / "lean/ImportedProofs/Secp256k1LiftX"
    wrappers = {}
    for isa in ("ARM64", "RISCV64"):
        source = (models / isa / "Code.lean").read_text()
        word_body = re.search(r"def words : List \(BitVec 32\) :=\s*\[(.*?)\]", source, re.S)[1]
        words = [int(word, 16) for word in re.findall(r"0x([a-f0-9]{8})", word_body)]
        wrappers[isa] = b"".join(
            word.to_bytes(4 if isa == "ARM64" or word % 4 == 3 else 2, "little")
            for word in words
        )
    source = (models / "X86_64" / "Code.lean").read_text()
    instructions = source.split("def instructions : List (Array UInt8) :=", 1)[1]
    body = instructions.split("def decodeChunk", 1)[0]
    wrappers["X86_64"] = bytes(int(byte, 16) for byte in re.findall(r"0x([a-f0-9]{2})", body))
    return wrappers


def main():
    if not __debug__:
        raise RuntimeError("artifact validation requires Python assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm", type=Path)
    args = parser.parse_args()
    digest = dict((path, sha) for sha, path in (row.split(maxsplit=1) for row in args.manifest.read_text().splitlines()))
    source_hashes = check_pinned_source(args.supplier)
    lower = pinned_models(args.supplier)
    repo = Path(__file__).resolve().parents[2]
    lift = rebuild_lift_bodies(args.supplier, args.llvm)
    assert modeled_wrappers(repo) == lift
    receipt = []
    for profile in PROFILES:
        suffix = ".exe" if profile.startswith("windows-") else ""
        for name in ("node", "runner"):
            receipt.append(check_native(args.llvm, args.artifacts / profile / (name + suffix), profile, lower, lift, digest))
    print(json.dumps({
        "assembly": ASSEMBLY,
        "supplier": SUPPLIER,
        "source_sha256": source_hashes,
        "manifest_sha256": hashlib.sha256(args.manifest.read_bytes()).hexdigest(),
        "llvm_objdump": run(args.llvm / "llvm-objdump", "--version").decode().splitlines()[0],
        "clang": run(args.llvm / "clang", "--version").decode().splitlines()[0],
        "ld_lld": run(args.llvm / "ld.lld", "--version").decode().splitlines()[0],
        "llvm_nm": run(args.llvm / "llvm-nm", "--version").decode().splitlines()[0],
        "artifacts": receipt,
    }, indent=2))


if __name__ == "__main__":
    main()
