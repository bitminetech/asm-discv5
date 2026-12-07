"""Check the complete vendored EthLib source set against its pinned checksums."""

import hashlib
import json
from pathlib import Path
import re


def main():
    imports = Path(__file__).resolve().parents[2] / "lean" / "Imports"
    lock = json.loads((imports / "ethlib.lock.json").read_text(encoding="utf-8"))
    root = imports / "ethlib"
    expected = lock["sha256"]
    overrides = lock.get("sourceCommits", {})
    commits = {lock["commit"], *overrides.values()}
    if not overrides.keys() <= expected.keys() or any(not re.fullmatch(r"[0-9a-f]{40}", commit) for commit in commits):
        print("Invalid EthLib source revision pin")
        return 1
    entries = list(root.rglob("*"))
    if root.is_symlink() or any(entry.is_symlink() for entry in entries):
        print("Unexpected symlink in the pinned EthLib source")
        return 1
    actual = {file.relative_to(root).as_posix(): file for file in entries if file.is_file()}
    missing = sorted(expected.keys() - actual.keys())
    extra = sorted(actual.keys() - expected.keys())
    changed = sorted(
        name for name in expected.keys() & actual.keys()
        if hashlib.sha256(actual[name].read_bytes()).hexdigest() != expected[name]
    )
    if missing or extra or changed:
        for description, names in (("missing", missing), ("unregistered", extra), ("changed", changed)):
            for name in names:
                print(f"{description}: {name}")
        return 1
    print(f"PASS EthLib ({len(expected)} pinned files, {len(commits)} source revisions)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
