"""Compare modeled leaf images with the library archive and linked test binaries."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile


TARGETS = {
    "arm64": ("linux", "windows", "macos"),
    "x86_64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
}
FORMATS = {
    "linux": {"arm64": "elf64-littleaarch64", "x86_64": "elf64-x86-64", "riscv64": "elf64-littleriscv"},
    "windows": {"arm64": "coff-arm64", "x86_64": "coff-x86-64"},
    "macos": {"arm64": "mach-o arm64", "x86_64": "mach-o 64-bit x86-64"},
}

# RISC-V branch immediates omit bit zero. Each pair maps one displacement bit
# to its position in the little-endian instruction encoding.
RISCV_BRANCHES = {
    "R_RISCV_BRANCH": (4, 13, [(12, 31), (11, 7)] +
                       [(bit, bit + 20) for bit in range(5, 11)] +
                       [(bit, bit + 7) for bit in range(1, 5)]),
    "R_RISCV_RVC_BRANCH": (2, 9, [(8, 12), (7, 6), (6, 5), (5, 2), (4, 11),
                                (3, 10), (2, 4), (1, 3)]),
    "R_RISCV_RVC_JUMP": (2, 12, [(11, 12), (10, 8), (9, 10), (8, 9), (7, 6),
                               (6, 7), (5, 2), (4, 11), (3, 5), (2, 4), (1, 3)]),
}


def read_images(path, require_all_isas=True):
    images = {}
    for line in path.read_text().splitlines():
        isa, symbol, encoded = line.split(maxsplit=2)
        key = (isa, symbol)
        if isa not in TARGETS or not re.fullmatch(r"discv5_[a-z0-9_]+", symbol) or key in images:
            raise ValueError(f"{path}: invalid image key {key}")
        images[key] = bytes(int(octet) for octet in encoded.split())
    if not images:
        raise ValueError(f"{path}: no modeled images")
    symbols = {symbol for _, symbol in images}
    if require_all_isas and images.keys() != {(isa, symbol) for isa in TARGETS for symbol in symbols}:
        raise ValueError(f"{path}: every leaf needs one image for each ISA")
    return images


def text_bytes(binary, section):
    output = subprocess.check_output(["llvm-objdump", "-s", f"--section={section}", binary], text=True)
    rows = re.findall(r"^\s*([0-9a-f]+) ([0-9a-f ]{35})(?:  |$)", output, re.M)
    if not rows:
        raise ValueError(f"{binary}: no {section} bytes")
    base = int(rows[0][0], 16)
    data = bytearray()
    for address, chunk in rows:
        if int(address, 16) != base + len(data):
            raise ValueError(f"{binary}: noncontiguous {section} bytes")
        data.extend(bytes.fromhex(chunk))
    return base, data


def symbol_address(symbols, symbol):
    matches = re.findall(rf"^([0-9a-f]+) [Tt] {re.escape(symbol)}$", symbols, re.M)
    if len(matches) != 1:
        raise ValueError(f"expected one text symbol named {symbol}")
    return int(matches[0], 16)


def text_relocations(obj, section):
    output = subprocess.check_output(["llvm-objdump", "-r", obj], text=True)
    tables = output.split(f"RELOCATION RECORDS FOR [{section}]:")
    if len(tables) == 1:
        return []
    if len(tables) != 2:
        raise ValueError(f"{obj}: repeated relocation table for {section}")
    table = tables[1].split("RELOCATION RECORDS FOR [")[0]
    relocations = []
    for row in table.splitlines():
        columns = row.split(maxsplit=2)
        if columns and columns[0] != "OFFSET":
            offset, kind, target = columns
            relocations.append((int(offset, 16), kind, target))
    return relocations


def relocate_text(body, address, isa, symbols, relocations, calls):
    applied = []
    for site, kind, target in relocations:
        if kind == "R_RISCV_ALIGN":
            width = int(target.removeprefix("*ABS*+"), 16)
        elif kind == "IMAGE_REL_ARM64_BRANCH26":
            width = 4
        else:
            width = RISCV_BRANCHES.get(kind, (16,))[0]
        if site >= address + len(body) or site + width <= address:
            continue
        if isa == "arm64" and kind == "IMAGE_REL_ARM64_BRANCH26":
            index = site - address
            if (calls.get(index) != target or index < 0 or index + 4 > len(body)
                or int.from_bytes(body[index:index + 4], "little") != 0x94000000):
                raise ValueError(f"unexpected ARM64 BL relocation at {site:#x} to {target}")
            destination = symbol_address(symbols, target)
            displacement = destination - site
            if displacement % 4 or not -(1 << 27) <= displacement < 1 << 27:
                raise ValueError(f"invalid ARM64 BL displacement at {site:#x} to {target}")
            word = 0x94000000 | ((displacement // 4) & 0x03FFFFFF)
            body[index:index + 4] = word.to_bytes(4, "little")
            applied.append({"offset": index, "type": kind, "targetSymbol": target})
            continue
        if isa != "riscv64" or kind not in RISCV_BRANCHES:
            raise ValueError(f"unexpected {kind} relocation touching the leaf at {site:#x}")
        width, bits, positions = RISCV_BRANCHES[kind]
        index = site - address
        destination = symbol_address(symbols, target)
        displacement = destination - site
        if (index < 0 or index + width > len(body) or
            not address <= destination < address + len(body) or displacement % 2 or
            not -(1 << (bits - 1)) <= displacement < 1 << (bits - 1)):
            raise ValueError(f"invalid local branch relocation at {site:#x} to {target}")
        word = int.from_bytes(body[index:index + width], "little")
        for source, dest in positions:
            word = (word & ~(1 << dest)) | (((displacement >> source) & 1) << dest)
        body[index:index + width] = word.to_bytes(width, "little")
        applied.append({"offset": index, "type": kind, "targetOffset": destination - address})
    return applied


def check_linked_mapping(binary, os_name, address, size):
    """Require a read/execute mapping and exclude loader fixups in the body."""
    if os_name == "linux":
        headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
        segments = re.findall(r"^\s*LOAD off\s+0x[0-9a-f]+ vaddr 0x([0-9a-f]+).*\n"
                              r"\s*filesz 0x([0-9a-f]+) memsz 0x[0-9a-f]+ flags r-x$", headers, re.M)
        if sum(int(base, 16) <= address and address + size <= int(base, 16) + int(length, 16)
               for base, length in segments) != 1:
            raise ValueError(f"{binary}: code is outside a file-backed executable LOAD segment")
        if re.search(r"^\s*TEXTREL\b", headers, re.M):
            raise ValueError(f"{binary}: ELF text relocations require separate validation")
        fixups = subprocess.check_output(
            ["llvm-readobj", "--relocations", "--dyn-relocations", "--expand-relocs", binary], text=True)
        locations = re.findall(r"Offset: 0x([0-9a-fA-F]+)", fixups)
        locations += re.findall(r"^\s*0x([0-9a-fA-F]+)\s+R_", fixups, re.M)
        bases = [int(location, 16) for location in locations]
    elif os_name == "windows":
        headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
        preferred, = re.findall(r"^ImageBase\s+([0-9a-f]+)$", headers, re.M)
        image_base = int(preferred, 16)
        info = subprocess.check_output(["llvm-readobj", "--sections", "--coff-basereloc", binary], text=True)
        section, = (record for record in re.findall(r"  Section \{(.*?)\n  \}", info, re.S)
                    if re.search(r"^\s*Name: \.text ", record, re.M))
        if ("IMAGE_SCN_MEM_EXECUTE" not in section or "IMAGE_SCN_MEM_READ" not in section
            or "IMAGE_SCN_MEM_WRITE" in section):
            raise ValueError(f"{binary}: .text requires read and execute permissions")
        locations = re.findall(r"^\s*Address: 0x([0-9a-fA-F]+)", info, re.M)
        bases = [image_base + int(value, 16) for value in locations]
    else:
        headers = subprocess.check_output(["llvm-objdump", "--macho", "--private-headers", binary], text=True)
        (start, length), = re.findall(r"segname __TEXT\s+vmaddr (0x[0-9a-f]+).*?filesize (\d+)"
                                      r"\s+maxprot r-x\s+initprot r-x", headers, re.S)
        if not int(start, 16) <= address < address + size <= int(start, 16) + int(length):
            raise ValueError(f"{binary}: code is outside the file-backed executable __TEXT segment")
        if "LC_DYLD_CHAINED_FIXUPS" in headers:
            raise ValueError(f"{binary}: chained fixups require separate validation")
        fixups = subprocess.check_output(
            ["llvm-objdump", "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind", binary], text=True)
        bases = [int(value, 16) for value in re.findall(r"^__\S+\s+__\S+\s+(0x[0-9a-fA-F]+)", fixups, re.M)]
    # Reject fixups starting close enough to overwrite any byte of the range.
    if any(address - 15 <= base < address + size for base in bases):
        raise ValueError(f"{binary}: load fixup can modify the verified code")


def check_image(binary, os_name, isa, images, archive=None, verify_loader=False,
                executable_extent=None, entry_alignment=1, call_bindings=None):
    section = "__text" if os_name == "macos" else ".text"
    if verify_loader:
        sections = subprocess.check_output(["llvm-objdump", "-h", binary], text=True)
        if sections.count(f"file format {FORMATS[os_name][isa]}\n") != 1:
            raise ValueError(f"{binary}: unexpected executable format")
        (size, vma), = re.findall(rf"^\s*\d+ {re.escape(section)}\s+([0-9a-f]+) ([0-9a-f]+) TEXT$",
                                 sections, re.M)
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    base, data = text_bytes(binary, section)
    relocations = text_relocations(binary, section) if archive else []
    artifact = archive or binary
    digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
    checked = {}
    for symbol, expected in images.items():
        address = symbol_address(symbols, symbol)
        offset = address - base
        if not expected or not 0 <= offset <= len(data) - len(expected):
            raise ValueError(f"{artifact}: modeled range at {symbol} falls outside {section}")
        actual = data[offset:offset + len(expected)]
        calls = (call_bindings or {}).get(symbol, {})
        applied = relocate_text(actual, address, isa, symbols, relocations, calls)
        if actual != expected:
            raise ValueError(f"{artifact}: bytes at {symbol} differ from the modeled image")
        record = {"sha256": digest, "address": hex(address), "offset": offset,
                  "length": len(expected), "localRelocations": applied}
        if verify_loader:
            extent = len(expected) if executable_extent is None else executable_extent
            if (extent < len(expected) or base != int(vma, 16) or
                offset + extent > min(int(size, 16), len(data))):
                raise ValueError(f"{artifact}: verified image is outside its text section")
            if not archive:
                if address % entry_alignment:
                    raise ValueError(f"{artifact}: {symbol} does not meet the required entry alignment")
                check_linked_mapping(binary, os_name, address, extent)
                record["entryAlignment"] = entry_alignment
                record["executableExtent"] = extent
        checked[symbol] = record
        print(f"IMAGE PASS {os_name}/{isa}/{artifact.name} {symbol} {address:#x} sha256={digest}")
    return checked


def check_archive(archive, os_name, isa, images, verify_loader=False, call_bindings=None):
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if members.count("discv5.o") != 1:
        raise ValueError(f"{archive}: expected one discv5.o member")
    with tempfile.TemporaryDirectory(prefix="discv5-image-") as directory:
        obj = Path(directory) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        return check_image(obj, os_name, isa, images, archive=archive, verify_loader=verify_loader,
                           call_bindings=call_bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    all_images = read_images(args.images)
    for isa, os_names in TARGETS.items():
        images = {symbol: data for (target_isa, symbol), data in all_images.items() if target_isa == isa}
        for os_name in os_names:
            target = args.build / f"{os_name}-{isa}"
            check_archive(target / "libasm-discv5.a", os_name, isa, images)
            for name in ("runner", "node"):
                binary = name + ".exe" if os_name == "windows" else name
                check_image(target / binary, os_name, isa, images)


if __name__ == "__main__":
    main()
