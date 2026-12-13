"""Check the public-key wrapper, constants and both linked child closures."""
import argparse
import importlib.util
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location(
    "point_mul_native", PROOFS.parent / "Secp256k1PointMul" / "check_native.py"
)
multiplication = importlib.util.module_from_spec(spec)
spec.loader.exec_module(multiplication)
native = multiplication.native


def wrapper(package, isa, following):
    source = (package / isa / "Code.lean").read_text()

    def offset(name):
        return int(re.search(rf"def {name} : Nat := (0x[\da-f]+)", source)[1], 16)

    if isa == "ARM64":
        code = source.split("def instructions", 1)[0]
        image = b"".join(int(word, 16).to_bytes(4, "little")
                         for word in re.findall(r"0x([\da-f]{8})\b", code))
    else:
        code = source.split("def instructions", 1)[1].split(f"def {following}", 1)[0]
        if isa == "X86_64":
            image = bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", code))
        else:
            image = b"".join(int(word, 16).to_bytes(int(width), "little")
                             for width, word in re.findall(r"little ([24]) 0x([\da-f]+)", code))
    return image, offset


def check(artifacts, manifest, supplier, llvm):
    multiplication.check(artifacts, manifest, supplier, llvm)

    p = 2**256 - 2**32 - 977
    radix = 2**256
    order = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

    def little(num, size=32):
        return num.to_bytes(size, "little")

    one = little(radix % p)
    field = little(p) + little(-pow(p, -1, 2**64) % 2**64, 8) + one
    generator = little(gx * radix % p) + little(gy * radix % p)

    for target in multiplication.addition.TARGETS:
        os_name, arch = target.split("-", 1)
        isa = native.ARCHITECTURES[arch]
        body, local = wrapper(PROOFS, isa, "orderOffset")
        affine, linked = wrapper(PROOFS.parent / "Secp256k1PointAffine", isa, "exponentiateOffset")
        power = native.supplier_image(supplier, "P256ModPowImage", "ModPow", isa)
        for binary in ("node", "runner"):
            path = artifacts / target / (binary + (".exe" if os_name == "windows" else ""))
            base, raw = native.image(path, llvm)
            symbols = native.symbols(path, llvm)
            forwarding = native.run(llvm / "llvm-nm", "-an", path)
            entry = int(re.search(r"(?m)^([\da-f]+) [tT] _?crypto_secp256k1_public_key$",
                                  forwarding)[1], 16)
            sub = symbols["point_affine"]

            def data(address, count):
                start = address - base
                assert 0 <= start <= start + count <= len(raw), (path, address)
                return bytes(raw[start:start + count])

            assert data(entry, len(body)) == body, (path, "wrapper")
            for name, payload in (("order", little(order)), ("generator", generator),
                                  ("montgomeryOne", one)):
                assert data(entry + local(name + "Offset"), len(payload)) == payload, (path, name)
            edges = [("mul", "point_mul"), ("affine", "point_affine")]
            expected_calls = [(entry + local(site + "Call"), entry + local(site + "Offset"))
                              for site, _ in edges]
            assert [symbols[child] for _, child in edges] == [dest for _, dest in expected_calls], path
            rows = native.disassemble(path, entry, entry + len(body), llvm)
            calls = [(pc, int(args.split()[0], 16)) for pc, op, args in rows
                     if op in {"bl", "jal", "call", "callq"}]
            assert calls == expected_calls, (path, calls, expected_calls)
            assert [pc for pc, op, _ in rows if op in {"ret", "retq"}] == [
                entry + local("returnOffset")], path
            assert data(sub, len(affine)) == affine, (path, "affine wrapper")
            assert data(sub + linked("modulusOffset"), len(field)) == field, (path, "field")
            assert data(sub + linked("exponentOffset"), 32) == little(p - 2), (path, "exponent")
            assert sub + linked("exponentiateOffset") == symbols["mod_pow"], path
            assert sub + linked("multiplyOffset") == symbols["mod_mul"], path
            assert data(symbols["mod_pow"], len(power)) == power, (path, "power")
            if isa == "RISCV64":
                data(entry + len(body), 2)
                data(sub + len(affine), 2)
            print(target, binary, native.digest(path), f"{len(body)} public-key bytes",
                  "order, generator, Montgomery one and both linked child closures")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("artifacts", "manifest", "supplier", "llvm_bin"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check(args.artifacts, args.manifest, args.supplier, args.llvm_bin)
