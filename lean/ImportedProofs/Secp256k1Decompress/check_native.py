"""Bind decompression and its reachable children to the genuine hosted executables."""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PROOFS = Path(__file__).resolve().parent
support = importlib.util.spec_from_file_location(
    "secp_point_add_native", PROOFS.parent / "Secp256k1PointAdd" / "check_native.py"
)
point_add = importlib.util.module_from_spec(support)
support.loader.exec_module(point_add)
native = point_add.native


def source(package, isa, module="Code"):
    return (PROOFS.parent / package / isa / f"{module}.lean").read_text()


def wrapper(source_text, isa, uses_words):
    if uses_words:
        start = source_text.split("def words", 1)[1]
        body = start.split("]", 1)[0]
        words = [int(word, 16) for word in re.findall(r"0x([\da-f]{8})\b", body)]
        return b"".join(word.to_bytes(4 if isa == "ARM64" or word % 4 == 3 else 2, "little")
                        for word in words)
    start = source_text.split("def instructions", 1)[1]
    body = re.split(r"\n(?:private )?def ", start, maxsplit=1)[0]
    if isa == "X86_64":
        return bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", body))
    return b"".join(int(word, 16).to_bytes(int(size), "little")
                    for size, word in re.findall(r"little ([24]) 0x([\da-f]+)", body))


def definition(code, name):
    return int(re.search(rf"\bdef {name} : Nat := (0x[\da-f]+)", code)[1], 16)


def offsets(code, choices):
    return {name: int(re.search(rf"\| \.{field} => (0x[\da-f]+)", code)[1], 16)
            for name, field in choices}


def field_offsets(isa, lift):
    if isa == "ARM64":
        return {f"mod_{name}": definition(lift, name + "Offset") for name in ("pow", "mul", "add", "sub")}
    return offsets(source("Secp256k1LiftX", isa, "Linked"),
                   [("mod_pow", "power"), ("mod_mul", "multiply"),
                    ("mod_add", "add"), ("mod_sub", "subtract")])


def check(artifacts, manifest, supplier, llvm):
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled")
    assert native.run("git", "-C", supplier, "rev-parse", f"{native.SUPPLIER}^{{tree}}").strip() == native.SUPPLIER_TREE
    hashes = {name: checksum for checksum, name in
              (line.split() for line in manifest.read_text().splitlines())}
    field = {**native.FIELD, "mod_pow": ("P256ModPowImage", "ModPow")}
    p = 2**256 - 2**32 - 977
    radix = 2**256
    le32 = lambda n: n.to_bytes(32, "little")
    record = le32(p) + ((-pow(p, -1, 2**64)) % 2**64).to_bytes(8, "little") + le32(radix % p)
    constants = {isa: (m, r, s, e) for isa, m, r, s, e in (
        ("ARM64", 0xf28, 0xf70, 0x1058, 0x1098),
        ("X86_64", 0x1358, 0x13a0, 0x1488, 0x14c8),
        ("RISCV64", 0x1068, 0x10b0, 0x1198, 0x11d8),
    )}
    receipts = []
    for target in point_add.TARGETS:
        os_name, arch = target.split("-", 1)
        asm = f"asm/core/{arch}/secp256k1.s"
        assert native.run("git", "-C", supplier, "rev-parse", f"{native.SHIPPED}:{asm}") == (
            native.run("git", "-C", supplier, "rev-parse", f"{native.SUPPLIER}:{asm}")), asm
        isa = native.ARCHITECTURES[arch]
        own = source("Secp256k1Decompress", isa)
        lift = source("Secp256k1LiftX", isa)
        affine = source("Secp256k1PointAffine", isa)
        images = {
            "decompress": wrapper(own, isa, isa != "X86_64"),
            "lift_x": wrapper(lift, isa, isa != "X86_64"),
            "point_affine": wrapper(affine, isa, isa == "ARM64"),
            **{name: native.supplier_image(supplier, model, namespace, isa)
               for name, (model, namespace) in field.items()},
        }
        assert all(images.values())
        for name in ("node", "runner"):
            path = artifacts / target / (name + (".exe" if os_name == "windows" else ""))
            checksum = native.digest(path)
            assert checksum == hashes[f"{artifacts.name}/{target}/{path.name}"], path
            section, raw = native.image(path, llvm)
            point_add.verify_loaded_text(path, llvm, os_name, section, len(raw))
            syms = native.symbols(path, llvm)
            if os_name == "macos":
                names = native.run(llvm / "llvm-nm", "-an", path)
                syms["decompress"] = int(re.search(
                    r"^([0-9a-f]+) T _crypto_secp256k1_decompress$", names, re.M)[1], 16)

            addresses = {name: syms[name] for name in images}

            def read(address, count):
                start = address - section
                assert 0 <= start <= start + count <= len(raw), (path, address, count)
                return bytes(raw[start:start + count])

            for label, payload in images.items():
                assert read(addresses[label], len(payload)) == payload, (path, label)
                if isa == "RISCV64":
                    read(addresses[label] + len(payload), 2)

            entry = addresses["decompress"]
            assert addresses["lift_x"] - entry == definition(own, "liftOffset")
            assert addresses["point_affine"] - entry == definition(own, "affineOffset")
            code = native.disassemble(path, entry, entry + len(images["decompress"]), llvm)
            edges = [(pc - entry, int(args.split()[0], 16)) for pc, op, args in code
                     if op in {"bl", "jal", "call", "callq"}]
            assert edges == [(definition(own, "liftSite"), addresses["lift_x"]),
                             (definition(own, "affineSite"), addresses["point_affine"])], (path, edges)
            assert [pc - entry for pc, op, _ in code if op in {"ret", "retq"}] == [
                definition(own, "returnOffset")], path

            lift_base = addresses["lift_x"]
            for label, offset in field_offsets(isa, lift).items():
                assert addresses[label] - lift_base == offset, (path, label, offset)
            for offset, payload in zip(constants[isa], (
                record, le32(radix**2 % p), le32(7 * radix % p), le32((p + 1) // 4)
            )):
                assert read(lift_base + offset, len(payload)) == payload, (path, "lift constant", hex(offset))

            affine_base = addresses["point_affine"]
            assert addresses["mod_pow"] - affine_base == definition(affine, "exponentiateOffset")
            assert addresses["mod_mul"] - affine_base == definition(affine, "multiplyOffset")
            assert read(affine_base + definition(affine, "modulusOffset"), len(record)) == record
            assert read(affine_base + definition(affine, "exponentOffset"), 32) == le32(p - 2)
            receipts.append({
                "target": target, "artifact": path.name, "sha256": checksum,
                "mapped_text": [section, section + len(raw)],
                "reachable": {label: [address, len(images[label])] for label, address in addresses.items()},
                "entry_edges": edges,
            })
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.artifacts, args.manifest, args.supplier, args.llvm), indent=2))
