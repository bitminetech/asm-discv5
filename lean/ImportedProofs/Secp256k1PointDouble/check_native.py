"""Compare the point-double path and supplier field routines in CI executables."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ARCHITECTURES = {"arm64": "ARM64", "riscv64": "RISCV64", "x86_64": "X86_64"}
SUPPLIER = "8d5954e13d12a42427acdfe4004679ca1c569168"
SHIPPED = "8d5954e13d12a42427acdfe4004679ca1c569168"
SUPPLIER_TREE = "75181f9ed7f33b0e69c884dfe002a5e67c185cc6"
FIELD = {"mod_add": ("ModularAddImage", "ModAdd"),
         "mod_sub": ("ModularSubImage", "ModSub"),
         "mod_mul": ("P256ModMulImage", "ModMul")}
PREFIX = "crypto_secp256k1_"
CALLS = ("mul add add add mul mul mul mul add mul add add sub mul add mul mul add").split()
PROOFS = Path(__file__).parent


def run(*args):
    return subprocess.check_output(args, text=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def image(path, llvm):
    section = "__text" if path.parent.name.startswith("macos-") else ".text"
    dump = run(llvm / "llvm-objdump", "-s", "-j", section, path)
    rows = re.findall(r"^\s+([0-9a-f]+) ((?:[0-9a-f]{8} ){0,3}[0-9a-f]{2,8})(?:\s{2,}|$)", dump, re.M)
    first = int(rows[0][0], 16)
    data = bytearray()
    for address, contents in rows:
        assert int(address, 16) == first + len(data), (path, address)
        data.extend(bytes.fromhex(contents))
    return first, data


def symbols(path, llvm):
    dump = run(llvm / "llvm-nm", "-an", path)
    return {name: int(address, 16) for address, name in
            re.findall(r"^([0-9a-f]+) [tT] " + PREFIX + r"(\w+)$", dump, re.M)}


def disassemble(path, start, end, llvm):
    dump = run(llvm / "llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
               f"--stop-address={end}", path)
    return [(int(pc, 16), op, args) for pc, op, args in
            re.findall(r"^[ \t]*([0-9a-f]+):[ \t]+(\w+)[ \t]*([^\n]*)", dump, re.M)]


def supplier_image(supplier, model, namespace, isa):
    path = "lean/Models/" + model + ".lean"
    source = run("git", "-C", supplier, "show", f"{SUPPLIER}:{path}")
    heading = isa if namespace == "ModAdd" else f"Crypto.P256.{namespace}.{isa}"
    block = source.split(f"namespace {heading}\n", 1)[1].split("\nend ", 1)[0]
    return bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", block))


def proof_wrapper(isa):
    source = (PROOFS / isa / "Code.lean").read_text()
    if isa == "ARM64":
        words = source.split("def words", 1)[1].split("def instructions", 1)[0]
        wrapper = b"".join(int(w, 16).to_bytes(4, "little")
                           for w in re.findall(r"0x([\da-f]{8})\b", words))
    else:
        body = source.split("def instructions", 1)[1].split("def modulusOffset", 1)[0]
        if isa == "X86_64":
            wrapper = bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", body))
        else:
            wrapper = b"".join(int(word, 16).to_bytes(int(size), "little")
                               for size, word in re.findall(r"little ([24]) 0x([\da-f]+)", body))
    assert len(wrapper) == {"ARM64": 580, "X86_64": 823, "RISCV64": 436}[isa]
    modulus_offset = int(re.search(r"def modulusOffset : Nat := (0x[\da-f]+)", source)[1], 16)
    b3_offset = int(re.search(r"def b3Offset : Nat := (0x[\da-f]+)", source)[1], 16)
    return wrapper, modulus_offset, b3_offset


def check(artifacts, manifest, supplier, llvm):
    assert run("git", "-C", supplier, "rev-parse", f"{SUPPLIER}^{{tree}}").strip() == SUPPLIER_TREE
    for architecture in ARCHITECTURES:
        source = f"asm/core/{architecture}/secp256k1.s"
        assert (run("git", "-C", supplier, "rev-parse", f"{SUPPLIER}:{source}") ==
                run("git", "-C", supplier, "rev-parse", f"{SHIPPED}:{source}"))
    expected_hashes = {path: checksum for checksum, path in
                       (line.split() for line in manifest.read_text().splitlines())}
    proofs = {isa: proof_wrapper(isa) for isa in ARCHITECTURES.values()}
    p = 2**256 - 2**32 - 977
    modulus = p.to_bytes(32, "little")
    modulus += ((-pow(p, -1, 2**64)) % 2**64).to_bytes(8, "little")
    modulus += (2**256 % p).to_bytes(32, "little")
    b3 = (21 * 2**256 % p).to_bytes(32, "little")
    expected = {}
    for target in sorted(artifacts.iterdir()):
        os_name, arch = target.name.split("-", 1)
        isa = ARCHITECTURES[arch]
        for binary in ("node", "runner"):
            path = target / (binary + (".exe" if os_name == "windows" else ""))
            checksum = digest(path)
            assert checksum == expected_hashes[f"{artifacts.name}/{target.name}/{path.name}"], path
            base, raw = image(path, llvm)
            names = symbols(path, llvm)
            entry = names["point_double"]
            end = names["point_affine"]
            instructions = disassemble(path, entry, end, llvm)

            def data(address, count):
                start = address - base
                assert 0 <= start <= start + count <= len(raw)
                return bytes(raw[start:start + count])

            call_ops = {"bl", "jal", "call", "callq"}
            call_sites = [(pc, int(args.split()[0], 16)) for pc, op, args in instructions if op in call_ops]
            call_addresses = [names["mod_" + operation] for operation in CALLS]
            assert [address for _, address in call_sites] == call_addresses, (path, call_sites)
            returns = [pc for pc, op, _ in instructions if op in {"ret", "retq"}]
            assert len(returns) == 1, (path, returns)
            return_size = {"ARM64": 4, "RISCV64": 2, "X86_64": 1}[isa]
            wrapper = data(entry, returns[0] + return_size - entry)
            expected_wrapper, modulus_offset, b3_offset = proofs[isa]
            assert wrapper == expected_wrapper, path
            assert data(entry + modulus_offset, len(modulus)) == modulus, path
            assert data(entry + b3_offset, len(b3)) == b3, path
            relative = bytes(raw[entry-base:end-base]), tuple(address - entry for address in call_addresses)
            assert expected.setdefault(isa, relative) == relative, path
            for field, (model, namespace) in FIELD.items():
                child = supplier_image(supplier, model, namespace, isa)
                assert data(names[field], len(child)) == child, (path, model)
            print(target.name, binary, checksum, f"{len(wrapper)} doubling bytes", "18 linked calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm_bin", type=Path)
    args = parser.parse_args()
    check(args.artifacts, args.manifest, args.supplier, args.llvm_bin)
