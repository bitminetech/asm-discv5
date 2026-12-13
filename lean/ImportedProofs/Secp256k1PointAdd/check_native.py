"""Bind the point-addition model and the three field children to the linked executables."""
import argparse
import importlib.util
from pathlib import Path
import re
import sys

PROOFS = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
support = importlib.util.spec_from_file_location(
    "secp_image_tools", PROOFS.parent / "Secp256k1PointDouble" / "check_native.py"
)
native = importlib.util.module_from_spec(support)
support.loader.exec_module(native)

TARGETS = (
    "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
    "macos-x86_64", "windows-arm64", "windows-x86_64",
)
CALLS = ("mul mul mul add add mul add sub add add mul add sub add add mul add sub "
         "add add mul add sub mul mul mul sub mul mul add mul mul add").split()


def proof_wrapper(isa):
    source = (PROOFS / isa / "Code.lean").read_text()
    if isa == "ARM64":
        words = source.split("def words", 1)[1].split("def instructions", 1)[0]
        wrapper = b"".join(int(word, 16).to_bytes(4, "little")
                           for word in re.findall(r"0x([\da-f]{8})\b", words))
    else:
        chunks = source.split("def instructions", 1)[1].split("def modulusOffset", 1)[0]
        if isa == "X86_64":
            wrapper = bytes(int(byte, 16) for byte in re.findall(r"0x([\da-f]{2})\b", chunks))
        else:
            wrapper = b"".join(int(word, 16).to_bytes(int(size), "little")
                               for size, word in re.findall(r"little ([24]) 0x([\da-f]+)", chunks))
    constants = [int(re.search(rf"def {name}Offset : Nat := (0x[\da-f]+)", source)[1], 16)
                 for name in ("modulus", "b3")]
    children = {name: int(offset, 16) for name, offset in
                re.findall(r"\| \.(mul|add|sub) => (0x[\da-f]+)", source)}
    return wrapper, constants, children


def verify_loaded_text(path, llvm, os_name, base, size):
    """Check the text mapping and that loader fixups preserve its bytes."""
    end = base + size
    readobj = llvm / "llvm-readobj"
    if os_name == "linux":
        headers = native.run(readobj, "--program-headers", path)
        segments = re.findall(r"  ProgramHeader \{(.*?)\n  \}", headers, re.S)

        def maps_text(segment):
            start = int(re.search(r"VirtualAddress: (0x[\da-fA-F]+)", segment)[1], 16)
            length = int(re.search(r"FileSize: (\d+)", segment)[1])
            return "Type: PT_LOAD" in segment and "PF_X" in segment and start <= base <= end <= start + length

        assert any(maps_text(segment) for segment in segments), (path, "executable PT_LOAD")
        relocations = native.run(readobj, "--relocations", "--dyn-relocations", "--dynamic-table", path)
        assert "TEXTREL" not in relocations and "RELR" not in relocations, (path, "text or packed relocations")
        patches = [int(address, 16) for address in
                   re.findall(r"^\s+(0x[\da-fA-F]+)\s+R_\w+", relocations, re.M)]
    elif os_name == "windows":
        headers = native.run(readobj, "--file-headers", "--sections", "--coff-basereloc", path)
        load_base = int(re.search(r"ImageBase: (0x[\da-fA-F]+)", headers)[1], 16)
        text = next(section for section in re.findall(r"  Section \{(.*?)\n  \}", headers, re.S)
                    if "Name: .text (" in section)
        assert "IMAGE_SCN_MEM_EXECUTE" in text, (path, "executable .text")
        section_rva = int(re.search(r"VirtualAddress: (0x[\da-fA-F]+)", text)[1], 16)
        mapped = int(re.search(r"VirtualSize: (0x[\da-fA-F]+)", text)[1], 16)
        assert load_base + section_rva == base and size <= mapped, (path, "mapped .text")
        iat = load_base + int(re.search(r"IATRVA: (0x[\da-fA-F]+)", headers)[1], 16)
        iat_size = int(re.search(r"IATSize: (0x[\da-fA-F]+)", headers)[1], 16)
        assert not iat_size or iat + iat_size <= base or end <= iat, (path, "IAT overlaps .text")
        patches = [load_base + int(address, 16) for kind, address in re.findall(
            r"Type: (\w+)\n\s+Address: (0x[\da-fA-F]+)", headers) if kind != "ABSOLUTE"]
    else:
        objdump = llvm / "llvm-objdump"
        headers = native.run(objdump, "--macho", "--private-headers", path)
        assert "LC_DYLD_CHAINED_FIXUPS" not in headers, (path, "unhandled chained fixups")
        text = next(command for command in re.split(r"^Load command \d+\n", headers, flags=re.M)
                    if re.search(r"^\s*segname __TEXT\s*$", command, re.M)
                    and re.search(r"^\s*sectname __text\s*$", command, re.M))
        assert re.search(r"^\s*initprot r-x\s*$", text, re.M), (path, "executable __TEXT")
        mapped_base = int(re.search(r"\bvmaddr (0x[\da-fA-F]+)", text)[1], 16)
        mapped_size = int(re.search(r"\bfilesize (\d+)", text)[1])
        assert mapped_base <= base <= end <= mapped_base + mapped_size, (path, "mapped __text")
        assert all(int(count) == 0 for count in re.findall(r"^\s*(?:nlocrel|nextrel) (\d+)$", headers, re.M)), (
            path, "external or local relocation tables")
        table = native.run(objdump, "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind", path)
        patches = [int(address, 16) for address in
                   re.findall(r"^__\w+\s+__\w+\s+(0x[\da-fA-F]+)", table, re.M)]
    for address in patches:
        assert address + 16 <= base or end <= address, (path, "text relocation", hex(address))


def check(artifacts, manifest, supplier, llvm):
    if not __debug__:
        raise RuntimeError("The byte and loader checks require Python assertions")
    assert native.run("git", "-C", supplier, "rev-parse", f"{native.SUPPLIER}^{{tree}}").strip() == native.SUPPLIER_TREE
    for architecture in native.ARCHITECTURES:
        path = f"asm/core/{architecture}/secp256k1.s"
        assert native.run("git", "-C", supplier, "rev-parse", f"{native.SUPPLIER}:{path}") == (
            native.run("git", "-C", supplier, "rev-parse", f"{native.SHIPPED}:{path}")
        ), architecture

    hashes = {path: checksum for checksum, path in
              (line.split() for line in manifest.read_text().splitlines())}
    p = 2**256 - 2**32 - 977
    radix = 2**256
    modulus_reduction = (-pow(p, -1, 2**64)) % 2**64
    modulus = p.to_bytes(32, "little") + modulus_reduction.to_bytes(8, "little")
    modulus += (radix % p).to_bytes(32, "little")
    b3 = (21 * radix % p).to_bytes(32, "little")
    for target in TARGETS:
        os_name, arch = target.split("-", 1)
        isa = native.ARCHITECTURES[arch]
        wrapper, (modulus_offset, b3_offset), children = proof_wrapper(isa)
        child_images = {name: native.supplier_image(supplier, model, namespace, isa)
                        for name, (model, namespace) in native.FIELD.items()}
        for binary in ("node", "runner"):
            name = binary + (".exe" if os_name == "windows" else "")
            path = artifacts / target / name
            checksum = native.digest(path)
            assert checksum == hashes[f"{artifacts.name}/{target}/{name}"], path
            base, raw = native.image(path, llvm)
            verify_loaded_text(path, llvm, os_name, base, len(raw))
            syms = native.symbols(path, llvm)
            entry = syms["point_add"]

            def data(address, count):
                start = address - base
                assert 0 <= start <= start + count <= len(raw), (path, address)
                return bytes(raw[start:start + count])

            assert data(entry, len(wrapper)) == wrapper, (path, "wrapper")
            # A compressed final return fetches a four-byte window in Sail.
            if isa == "RISCV64":
                data(entry + len(wrapper), 2)
            assert data(entry + modulus_offset, len(modulus)) == modulus, (path, "modulus")
            assert data(entry + b3_offset, len(b3)) == b3, (path, "b3")
            for child, payload in child_images.items():
                address = syms[child]
                assert address - entry == children[child.removeprefix("mod_")], (path, child)
                assert data(address, len(payload)) == payload, (path, child)
                if isa == "RISCV64":
                    data(address + len(payload), 2)

            code = native.disassemble(path, entry, entry + len(wrapper), llvm)
            calls = [int(args.split()[0], 16) for _, op, args in code
                     if op in {"bl", "jal", "call", "callq"}]
            assert calls == [syms["mod_" + op] for op in CALLS], (path, "calls")
            returns = [pc - entry for pc, op, _ in code if op in {"ret", "retq"}]
            assert returns == [len(wrapper) - {"ARM64": 4, "RISCV64": 2, "X86_64": 1}[isa]], path
            print(target, name, checksum, len(wrapper), len(calls))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("supplier", type=Path)
    parser.add_argument("llvm_bin", type=Path)
    args = parser.parse_args()
    check(args.artifacts, args.manifest, args.supplier, args.llvm_bin)
