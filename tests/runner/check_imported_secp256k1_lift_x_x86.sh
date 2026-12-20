#!/usr/bin/env bash
set -euo pipefail

if (($# != 3 && $# != 4)); then
    printf 'Usage: %s SUPPLIER_CHECKOUT AFFINE_SOURCE_ROOT FRESH_BUILD_DIRECTORY [SECOND_SUPPLIER_CHECKOUT]\n' "$0" >&2
    exit 2
fi

repo=$(cd "$(dirname "$0")/../.." && pwd)
supplier=$(cd "$1" && pwd)
affine=$(cd "$2" && pwd)
mkdir "$3"
build=$(cd "$3" && pwd)
supplier_revision=8d5954e13d12a42427acdfe4004679ca1c569168
second=$(cd "${4:-$supplier}" && pwd)
for checkout in "$supplier" "$second"; do
    test "$(git -C "$checkout" rev-parse HEAD)" = "$supplier_revision"
    test -z "$(git -C "$checkout" status --porcelain --untracked-files=all)"
done
test "$(cat "$supplier/lean-toolchain")" = "$(cat "$repo/lean-toolchain")"

export LEAN_PATH
LEAN_PATH="$build:$(cd "$supplier" && lake env printenv LEAN_PATH)"
lean_bin=$(command -v lean)
ulimit -s 400000
module=ImportedProofs.Secp256k1LiftX.X86_64.Baseline

# Use the exact donor checkout for supplier objects. Compile every reachable
# discv5 module, including the adjacent affine bridge, from source in this run.
python3 - "$repo" "$affine" "$supplier" "$build" "$lean_bin" "$module" "$second" <<'PY'
from pathlib import Path
import hashlib
import re
import subprocess
import sys

repo, affine, supplier, build = map(Path, sys.argv[1:5])
lean, root_module, second = sys.argv[5:]
roots = (repo / "lean", affine / "lean")
baseline = "Proofs.Baseline"
source_files: dict[str, Path] = {}

def collect(module: str) -> None:
    if module in source_files:
        return
    stem = Path(module.replace(".", "/") + ".lean")
    source = next((root / stem for root in roots if (root / stem).is_file()), None)
    if source is None:
        return
    for imported in re.findall(r"^(?:public |private )?import ([A-Za-z0-9_'.]+)\s*$", source.read_text(), re.M):
        collect(imported)
    source_files[module] = source

collect(baseline)
collect(root_module)

# Exact source closure for the borrowed x86 permission and child-call bridge
# from asm-discv5 abaaa1eb50996deeb72ae8807fe996a648607458.
affine_digest = hashlib.sha256()
for module, source in sorted(source_files.items()):
    if module.startswith("ImportedProofs.Secp256k1PointAffine."):
        affine_digest.update(module.encode() + b"\0" + hashlib.sha256(source.read_bytes()).digest())
expected_affine = "9266aed3c1a0c008ad8f24926805928c715b23e43c4765b2bcbfbf4cd7e5edc9"
if affine_digest.hexdigest() != expected_affine:
    raise SystemExit("The adjacent affine bridge differs from the pinned source closure.")

local_stems = {module.replace(".", "/") for module in source_files}
for checkout in (supplier, Path(second)):
    objects = checkout / ".lake/build/lib/lean"
    for source in sorted([*objects.rglob("*.olean*"), *objects.rglob("*.ir")]):
        if not source.is_file():
            continue
        relative = source.relative_to(objects)
        stem = str(relative).split(".olean", 1)[0].removesuffix(".ir")
        if stem in local_stems:
            continue
        target = build / relative
        if target.exists():
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(source)

for module, source in source_files.items():
    relative = Path(module.replace(".", "/"))
    target = build / relative.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    source_root = next(root for root in roots if source.is_relative_to(root))
    if module == baseline:
        text = source.read_text()
        assert text.splitlines()[0] == "import Init"
        source = build / relative.with_suffix(".lean")
        source.write_text((supplier / "lean" / relative.with_suffix(".lean")).read_text()
                          + "\n" + text.split("\n", maxsplit=1)[1])
        source_root = build
    subprocess.run([lean, "--tstack=400000", f"--root={source_root}", "-DwarningAsError=true",
                    "-o", str(target), str(source)], check=True)
    print(f"SOURCE PASS {module}", flush=True)
PY

"$lean_bin" --tstack=400000 -DwarningAsError=true "$repo/tests/runner/lean/CheckImportedSecp256k1LiftXX86Axioms.lean"
"$lean_bin" --tstack=400000 --run "$repo/tests/runner/lean/ReplayEqual.lean" \
    "$module" Discv5.Imported.Secp256k1LiftX.X86_64.baseline
