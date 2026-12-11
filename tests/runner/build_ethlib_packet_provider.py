"""Build the pinned Packet environment in an isolated, empty directory."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def build(root: Path, destination: Path, lean: Path) -> None:
    imports = root / "lean/Imports"
    vendor = imports / "ethlib-packet"
    manifest = json.loads((imports / "ethlib-packet.lock.json").read_text())
    entries = list(vendor.rglob("*"))
    if vendor.is_symlink() or any(path.is_symlink() for path in entries):
        raise ValueError("unexpected symbolic link in Packet provider")
    files = {path.relative_to(vendor).as_posix(): path for path in entries if path.is_file()}
    checksums = manifest["sha256"]
    if files.keys() != checksums.keys():
        raise ValueError("Packet provider file set differs from the pinned manifest")
    for name, path in files.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != checksums[name]:
            raise ValueError(f"Packet provider source digest differs for {name}")

    destination.mkdir(parents=True, exist_ok=False)
    built: set[str] = set()

    def build_module(name: str) -> None:
        if name in built:
            return
        source = files[name]
        for module in re.findall(r"^(?:public )?import (EthLib\.[.\w]+)", source.read_text(), re.MULTILINE):
            build_module(module.replace(".", "/") + ".lean")
        output = (destination / name).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [str(lean), "-DwarningAsError=true", "-R", str(vendor), "-o", str(output), str(source)],
            cwd=vendor, env={"LEAN_PATH": str(destination)}, check=True,
        )
        built.add(name)

    build_module("EthLib/Networking/Discv5/Packet.lean")
    if built != {name for name in files if name.endswith(".lean")}:
        raise ValueError("Packet provider contains Lean sources outside the import closure")
    print(f"PASS isolated EthLib Packet provider ({len(built)} freshly built modules)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    build(Path(__file__).resolve().parents[2], args.out.resolve(), args.lean.resolve())


if __name__ == "__main__":
    main()
