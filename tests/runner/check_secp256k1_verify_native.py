"""Bind the secp256k1 verification code and its transitive closure to the hosted images."""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
PROOF = ROOT / "lean/ImportedProofs/Secp256k1Verify"


def load_check(package):
    spec = importlib.util.spec_from_file_location(
        package + "_native", PROOF.parent / package / "check_native.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


multiply = load_check("Secp256k1PointMul")
decompress = load_check("Secp256k1Decompress")
native = multiply.native

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
R = 2**256
CALLS = ("lift_x", "mod_mul", "mod_pow") + ("mod_mul",) * 6 + (
    "point_mul", "point_mul", "point_add", "point_affine"
)
RETURN_SIZE = {"ARM64": 4, "RISCV64": 2, "X86_64": 1}


def le(value):
    return value.to_bytes(32, "little")


CONSTANTS = {
    "orderRecord": le(N) + ((-pow(N, -1, 2**64)) % 2**64).to_bytes(8, "little")
    + le(R % N) + le(R**2 % N),
    "generator": le(GX * R % P) + le(GY * R % P),
    "fieldOne": le(R % P),
    "inverseExponent": le(N - 2),
    "halfOrder": le((N - 1) // 2),
}


def read_symbols(path, llvm):
    syms = native.symbols(path, llvm)
    if path.parent.name.startswith("macos-"):
        names = native.run(llvm / "llvm-nm", "-an", path)
        syms["verify"] = int(re.search(r"^([0-9a-f]+) T _crypto_secp256k1_verify$", names, re.M)[1], 16)
    return syms


def facts(path, llvm, isa):
    section, raw = native.image(path, llvm)
    syms = read_symbols(path, llvm)
    start = syms["verify"]
    rows = native.disassemble(path, start, syms["lift_x"], llvm)
    returns = [pc for pc, op, _ in rows if op in {"ret", "retq"}]
    assert len(returns) == 1, (path, returns)
    ret = returns[0]
    end = ret + RETURN_SIZE[isa]
    rows = [row for row in rows if row[0] <= ret]
    starts = [pc for pc, _, _ in rows]
    assert starts[0] == start and starts[-1] == ret
    chunks = [bytes(raw[pc - section : next_pc - section])
              for pc, next_pc in zip(starts, starts[1:] + [end])]
    assert all(0 < len(chunk) <= (15 if isa == "X86_64" else 4) for chunk in chunks), path
    edges = [(pc - start, int(args.split()[0], 16) - start) for pc, op, args in rows
             if op in {"bl", "jal", "call", "callq"}]
    assert [dest for _, dest in edges] == [syms[name] - start for name in CALLS], path
    constant_offsets = {}
    # The supplier emits its secp256k1 constants in text after the modular routines.
    constant_start = syms["mod_sub"] - section
    for label, payload in CONSTANTS.items():
        offset = raw.find(payload, constant_start, constant_start + 1024)
        assert offset != -1, (path, label)
        constant_offsets[label] = section + offset - start
    return chunks, edges, constant_offsets, start, section, raw


def model(isa):
    code = (PROOF / isa / "Code.lean").read_text()
    instructions = decompress.wrapper(code, isa, isa == "ARM64")
    edges = [(int(site, 16), int(dest, 16)) for site, dest in re.findall(
        r"\((0x[\da-f]+), (0x[\da-f]+)\)", code.split("def callEdges", 1)[1].split("]", 1)[0]
    )]
    offsets = {name: decompress.definition(code, name + "Offset") for name in CONSTANTS}
    return instructions, edges, offsets


def check(artifacts, manifest, supplier, llvm):
    if not __debug__:
        raise RuntimeError("Run the byte and loader checks with Python assertions enabled")
    receipts = decompress.check(artifacts, manifest, supplier, llvm)
    multiply.check(artifacts, manifest, supplier, llvm)
    results = []
    for row in receipts:
        target, filename = row["target"], row["artifact"]
        _, arch = target.split("-", 1)
        isa = native.ARCHITECTURES[arch]
        path = artifacts / target / filename
        chunks, edges, offsets, entry, section, raw = facts(path, llvm, isa)
        expected, expected_edges, expected_offsets = model(isa)
        assert b"".join(chunks) == expected, (path, "verify bytes")
        assert edges == expected_edges, (path, "verify call edges")
        assert offsets == expected_offsets, (path, "verify constant addresses")
        if isa == "X86_64":
            # The supplier's checked point routines read eight-byte-aligned tables.
            # Every supported executable loader preserves section addresses modulo a page.
            assert entry % 8 == 0, (path, "verify linked entry alignment")
        if isa == "RISCV64":
            # The Sail fetch reads four bytes, including at a compressed return.
            assert entry - section + len(expected) + 2 <= len(raw), path
        assert row["mapped_text"] == [section, section + len(raw)]
        positions = [m.start() for m in re.finditer(re.escape(raw), path.read_bytes())]
        assert len(positions) == 1, (path, "text file range")
        results.append({
            "target": target,
            "artifact": filename,
            "sha256": row["sha256"],
            "mapped_text": row["mapped_text"],
            "file_offset": positions[0],
            "entry_offset": entry - section,
            "decompressAddress": row["reachable"]["decompress"][0],
            "size": len(expected),
            "call_edges": edges,
            "constant_offsets": offsets,
        })
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    receipt = check(args.artifacts, args.manifest, args.supplier, args.llvm)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
