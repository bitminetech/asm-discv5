"""Check the exact point multiplication wrapper and its full linked call tree."""
import argparse
import importlib.util
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
addition_spec = importlib.util.spec_from_file_location(
    "point_add_native", PROOFS.parent / "Secp256k1PointAdd" / "check_native.py"
)
addition = importlib.util.module_from_spec(addition_spec)
addition_spec.loader.exec_module(addition)
native = addition.native


def proof_wrapper(isa):
    source = (PROOFS / isa / "Code.lean").read_text()

    def number(name):
        return int(re.search(rf"def {name} : Nat := (0x[\da-f]+)", source)[1], 16)

    if isa == "ARM64":
        code = source.split("def words", 1)[1].split("def instructions", 1)[0]
        payload = b"".join(int(word, 16).to_bytes(4, "little")
                           for word in re.findall(r"0x([\da-f]{8})\b", code))
    else:
        code = source.split("def instructions", 1)[1].split("def modulusOffset", 1)[0]
        if isa == "X86_64":
            payload = bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", code))
        else:
            payload = b"".join(int(word, 16).to_bytes(int(size), "little")
                               for size, word in re.findall(r"little ([24]) 0x([\da-f]+)", code))
    return payload, number("modulusOffset"), [
        (number(child + "Call"), number(child + "Offset"), "point_" + child)
        for child in ("double", "add")
    ]


def check(artifacts, manifest, supplier, llvm):
    if not __debug__:
        raise RuntimeError("The byte and loader checks require Python assertions")
    addition.check(artifacts, manifest, supplier, llvm)
    native.check(artifacts, manifest, supplier, llvm)

    prime = 2**256 - 2**32 - 977
    one = (2**256 % prime).to_bytes(32, "little")
    for target in addition.TARGETS:
        os_name, arch = target.split("-", 1)
        isa = native.ARCHITECTURES[arch]
        payload, modulus, children = proof_wrapper(isa)
        for binary in ("node", "runner"):
            name = binary + (".exe" if os_name == "windows" else "")
            path = artifacts / target / name
            base, raw = native.image(path, llvm)
            symbols = native.symbols(path, llvm)
            entry = symbols["point_mul"]

            def data(address, count):
                start = address - base
                assert 0 <= start <= start + count <= len(raw), (path, address)
                return bytes(raw[start:start + count])

            assert data(entry, len(payload)) == payload, (path, "wrapper")
            assert data(entry + modulus + 40, len(one)) == one, (path, "Montgomery one")
            if isa == "RISCV64":
                data(entry + len(payload), 2)
                double_wrapper, _, _ = native.proof_wrapper(isa)
                data(symbols["point_double"] + len(double_wrapper), 2)
            rows = native.disassemble(path, entry, entry + len(payload), llvm)
            call_sites = [(pc, int(args.split()[0], 16)) for pc, op, args in rows
                          if op in {"bl", "jal", "call", "callq"}]
            for _, offset, child in children:
                assert symbols[child] == entry + offset, (path, child)
            assert call_sites == [(entry + pc, entry + dest) for pc, dest, _ in children], path
            returns = [pc for pc, op, _ in rows if op in {"ret", "retq"}]
            assert returns == [entry + len(payload) - {"ARM64": 4, "RISCV64": 2, "X86_64": 1}[isa]], path
            print(target, name, native.digest(path), f"{len(payload)} multiplication bytes", "2 linked call sites")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm_bin", type=Path)
    args = parser.parse_args()
    check(args.artifacts, args.manifest, args.supplier, args.llvm_bin)
