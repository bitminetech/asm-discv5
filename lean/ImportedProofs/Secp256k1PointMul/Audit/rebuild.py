#!/usr/bin/env python3
"""Rebuild the local proof package into an empty, independent Lean cache."""

from argparse import ArgumentParser
from collections import deque
from os import environ
from pathlib import Path
import re
import subprocess


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Lean package source root")
    parser.add_argument("output", type=Path, help="new proof cache directory")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--target", action="append", default=[], help="rebuild the specified local module and its dependencies")
    args = parser.parse_args()

    src = args.source.resolve(strict=True)
    output = args.output.resolve()
    output.mkdir(exist_ok=False)
    lib = output / "lib"
    logs = output / "logs"
    lib.mkdir()
    logs.mkdir()

    package = "ImportedProofs.Secp256k1PointMul"
    root = src.joinpath(*package.split("."))
    env = environ.copy()
    dependencies = [
        Path(path) for path in env.get("LEAN_PATH", "").split(":")
        if path and not Path(path).joinpath(*package.split(".")).exists()
    ]
    imported = lib / "ImportedProofs"
    imported.mkdir()
    for dependency in dependencies:
        sibling_root = dependency / "ImportedProofs"
        if sibling_root.is_dir():
            for sibling in sorted(sibling_root.iterdir()):
                entry = imported / sibling.name
                if not entry.exists():
                    entry.symlink_to(sibling.resolve(strict=True), target_is_directory=sibling.is_dir())
    env["LEAN_PATH"] = ":".join(map(str, [lib, *dependencies]))
    sources = {
        ".".join(path.relative_to(src).with_suffix("").parts): path
        for path in sorted(root.rglob("*.lean"))
        if "Audit" not in path.relative_to(root).parts
    }
    needs = {
        name: set(re.findall(r"(?m)^import (\S+)", path.read_text())) & sources.keys()
        for name, path in sources.items()
    }

    selected = set(sources) if not args.target else set()
    pending = list(args.target)
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        if name not in sources:
            raise ValueError(f"unknown local proof module {name}")
        selected.add(name)
        pending.extend(needs[name])
    queue = deque(name for name in sources if name in selected)
    passed = set()
    stalled = 0
    while queue:
        name = queue.popleft()
        if not needs[name] <= passed:
            queue.append(name)
            stalled += 1
            if stalled == len(queue):
                raise RuntimeError(f"circular local imports: {list(queue)}")
            continue

        target = lib.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (name.removeprefix(package + ".") + ".log")
        with log.open("w") as stream:
            subprocess.run(
                [args.lean, "-j2", "-s", "131072", "-DwarningAsError=true", "--root", str(src),
                 "-o", str(target), str(sources[name])],
                stdout=stream, stderr=subprocess.STDOUT, env=env, check=True,
            )
        print(f"CLEAN BUILD PASS {name}", flush=True)
        passed.add(name)
        stalled = 0


if __name__ == "__main__":
    main()
