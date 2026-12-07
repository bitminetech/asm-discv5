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


def read_images(path):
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
    if images.keys() != {(isa, symbol) for isa in TARGETS for symbol in symbols}:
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


def relocate_leaf(body, address, isa, symbols, relocations):
    for site, kind, target in relocations:
        if kind == "R_RISCV_ALIGN":
            width = int(target.removeprefix("*ABS*+"), 16)
        else:
            width = RISCV_BRANCHES.get(kind, (16,))[0]
        if site >= address + len(body) or site + width <= address:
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


def check_image(binary, os_name, isa, images, archive=None):
    section = "__text" if os_name == "macos" else ".text"
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    base, data = text_bytes(binary, section)
    relocations = text_relocations(binary, section) if archive else []
    artifact = archive or binary
    digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
    for symbol, expected in images.items():
        address = symbol_address(symbols, symbol)
        offset = address - base
        if not expected or not 0 <= offset <= len(data) - len(expected):
            raise ValueError(f"{artifact}: modeled range at {symbol} falls outside {section}")
        actual = data[offset:offset + len(expected)]
        relocate_leaf(actual, address, isa, symbols, relocations)
        if actual != expected:
            raise ValueError(f"{artifact}: bytes at {symbol} differ from the modeled image")
        print(f"IMAGE PASS {os_name}/{isa}/{artifact.name} {symbol} {address:#x} sha256={digest}")


def check_archive(archive, os_name, isa, images):
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if members.count("discv5.o") != 1:
        raise ValueError(f"{archive}: expected one discv5.o member")
    with tempfile.TemporaryDirectory(prefix="discv5-image-") as directory:
        obj = Path(directory) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        check_image(obj, os_name, isa, images, archive=archive)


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
