"""Compare modeled leaf images with their symbols in the linked test binaries."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess


TARGETS = {
    "arm64": ("linux", "windows", "macos"),
    "x86_64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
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


def text_bytes(binary, os_name):
    section = "__text" if os_name == "macos" else ".text"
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


def check_binary(binary, os_name, isa, images):
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    base, data = text_bytes(binary, os_name)
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    for symbol, expected in images.items():
        matches = re.findall(rf"^([0-9a-f]+) [Tt] {re.escape(symbol)}$", symbols, re.M)
        if len(matches) != 1:
            raise ValueError(f"{binary}: expected one text symbol named {symbol}")
        address = int(matches[0], 16)
        offset = address - base
        if not expected or offset < 0 or data[offset:offset + len(expected)] != expected:
            raise ValueError(f"{binary}: linked bytes at {symbol} differ from the modeled image")
        print(f"IMAGE PASS {os_name}/{isa}/{binary.name} {symbol} {address:#x} sha256={digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    all_images = read_images(args.images)
    for isa, os_names in TARGETS.items():
        images = {symbol: data for (target_isa, symbol), data in all_images.items() if target_isa == isa}
        for os_name in os_names:
            for name in ("runner", "node"):
                binary = name + ".exe" if os_name == "windows" else name
                check_binary(args.build / f"{os_name}-{isa}" / binary, os_name, isa, images)


if __name__ == "__main__":
    main()
