"""Check ECDH and the linked lift, point multiplication and affine conversion."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def load_checker(package):
    spec = importlib.util.spec_from_file_location(package, PROOFS.parent / package / "check_native.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


public_key = load_checker("Secp256k1PublicKey")
decompress = load_checker("Secp256k1Decompress")
multiply = public_key.multiplication
native = multiply.native
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
EDGES = (("lift", "lift_x"), ("mul", "point_mul"), ("affine", "point_affine"))


def check_wrapper(path, llvm, arch):
    isa = native.ARCHITECTURES[arch]
    body, offset = public_key.wrapper(PROOFS, isa, "orderOffset")
    section, raw = native.image(path, llvm)
    symbols = native.symbols(path, llvm)
    names = native.run(llvm / "llvm-nm", "-an", path)
    entries = re.findall(r"^([0-9a-f]+) T _?crypto_secp256k1_ecdh$", names, re.M)
    assert len(entries) == 1, (path, "ECDH entry")
    entry = int(entries[0], 16)
    assert entry % 8 == 0, (path, "entry alignment")

    def read(addr, size):
        start = addr - section
        assert 0 <= start < start + size <= len(raw), (path, addr, size)
        return bytes(raw[start:start + size])

    assert read(entry, len(body)) == body, (path, "wrapper")
    assert read(entry + offset("orderOffset"), 32) == ORDER.to_bytes(32, "little"), (path, "order")
    if isa == "RISCV64":
        read(entry + len(body), 2)
    rows = native.disassemble(path, entry, entry + len(body), llvm)
    calls = [(pc - entry, int(args.split()[0], 16)) for pc, op, args in rows
             if op in {"bl", "jal", "call", "callq"}]
    assert calls == [(offset(site + "Call"), symbols[name]) for site, name in EDGES], (path, calls)
    assert calls == [(offset(site + "Call"), entry + offset(site + "Offset")) for site, _ in EDGES]
    assert [pc - entry for pc, op, _ in rows if op in {"ret", "retq"}] == [offset("returnOffset")]
    return dict(entry=entry, size=len(body), edges=calls, order=entry + offset("orderOffset"),
                sha256=native.digest(path), mapped_text=[section, section + len(raw)])


def check(artifacts, manifest, supplier, llvm):
    if not __debug__:
        raise RuntimeError("ECDH checks require assertions")
    targets = multiply.addition.TARGETS
    if set(p.name for p in artifacts.iterdir()) != set(targets):
        raise ValueError("Expected the seven native target directories")

    def lane(arch):
        rows = {}
        for target in targets:
            if target.split("-", 1)[1] != arch:
                continue
            for name in ("node", "runner"):
                filename = name + (".exe" if target.startswith("windows-") else "")
                rows[target, filename] = check_wrapper(artifacts / target / filename, llvm, arch)
        return rows

    with ThreadPoolExecutor(max_workers=3) as pool:
        wrappers = {k: v for part in pool.map(lane, native.ARCHITECTURES) for k, v in part.items()}
        product = pool.submit(multiply.check, artifacts, manifest, supplier, llvm)
        points = decompress.check(artifacts, manifest, supplier, llvm)
        product.result()
    results = []
    for point in points:
        key = point["target"], point["artifact"]
        wrapper = wrappers.pop(key)
        assert wrapper["sha256"] == point["sha256"] and wrapper["mapped_text"] == point["mapped_text"]
        results.append(dict(target=key[0], artifact=key[1], **wrapper))
    assert len(results) == 14 and not wrappers
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("artifacts", "manifest", "supplier", "llvm", "receipt"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    checked = check(args.artifacts, args.manifest, args.supplier, args.llvm)
    args.receipt.write_text(json.dumps(checked, indent=2) + "\n")
