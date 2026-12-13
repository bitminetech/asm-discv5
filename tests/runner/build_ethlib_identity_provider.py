"""Build the pinned Identity environment in an isolated, empty directory."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def build(root: Path, destination: Path, lean: Path, *, namespaced: bool = False) -> None:
    imports = root / "lean/Imports"
    vendor = imports / "ethlib-identity"
    manifest = json.loads((imports / "ethlib-identity.lock.json").read_text())
    entries = list(vendor.rglob("*"))
    if vendor.is_symlink() or any(path.is_symlink() for path in entries):
        raise ValueError("unexpected symbolic link in Identity provider")
    files = {path.relative_to(vendor).as_posix(): path for path in entries if path.is_file()}
    checksums = manifest["sha256"]
    if files.keys() != checksums.keys():
        raise ValueError("Identity provider file set differs from the pinned manifest")
    for name, path in files.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != checksums[name]:
            raise ValueError(f"Identity provider source digest differs for {name}")

    destination.mkdir(parents=True, exist_ok=False)
    built: set[str] = set()
    source_root = destination / "source" if namespaced else vendor
    if namespaced:
        for name, path in files.items():
            if name.endswith(".lean"):
                target = source_root / name.replace("EthLib/", "EthLibIdentity/", 1)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(re.sub(r"\bEthLib\b", "EthLibIdentity", path.read_text()))

    def build_module(name: str) -> None:
        if name in built:
            return
        source = files[name]
        for module in re.findall(r"^(?:public )?import (EthLib\.[.\w]+)", source.read_text(), re.MULTILINE):
            build_module(module.replace(".", "/") + ".lean")
        module = name.replace("EthLib/", "EthLibIdentity/", 1) if namespaced else name
        output = (destination / module).with_suffix(".olean")
        if namespaced:
            source = source_root / module
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [str(lean), "-DwarningAsError=true", "-R", str(source_root), "-o", str(output), str(source)],
            cwd=source_root, env={"LEAN_PATH": str(destination)}, check=True,
        )
        built.add(name)

    build_module("EthLib/Networking/Discv5/Identity.lean")
    build_module("EthLib/Cryptography/Proofs/Hash/Sha256.lean")
    if built != {name for name in files if name.endswith(".lean")}:
        raise ValueError("Identity provider contains Lean sources outside the import closure")
    print(f"PASS isolated EthLib Identity provider ({len(built)} freshly built modules)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--namespaced", action="store_true")
    args = parser.parse_args()
    build(Path(__file__).resolve().parents[2], args.out.resolve(), args.lean.resolve(), namespaced=args.namespaced)


if __name__ == "__main__":
    main()
