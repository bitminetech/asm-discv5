"""Bind approved core leaf proof images to the archives and loaded binaries."""

import argparse
from contextlib import redirect_stdout
import json
from pathlib import Path
import runpy
import sys


def verify(build, claims, modeled):
    here = Path(__file__).parent
    tools = runpy.run_path(str(here / "check_byte_helper_images.py"))
    targets = runpy.run_path(str(here / "check_equal.py"))["TARGETS"]
    expected = tools["read_images"](modeled, require_all_isas=False)
    if set(expected) != {(claim["isa"], claim["function"]) for claim in claims}:
        raise ValueError("the exported images do not match the approved claim set")

    checked = []
    for claim in claims:
        fn, isa = claim["function"], claim["isa"]
        namespace, abi, systems = targets[isa]
        calls = build / f"linux-{isa}" / "calls.txt"
        for row in calls.read_text().splitlines():
            caller, callee = row.split()
            if caller == fn:
                raise ValueError(f"{isa}.{fn}: {callee} requires a checked callee contract")
        artifacts = {}
        for os_name in systems:
            target = f"{os_name}-{isa}"
            directory = build / target
            image = {fn: expected[isa, fn]}
            archive = tools["check_archive"](directory / "libasm-discv5.a", os_name, isa, image,
                                             verify_loader=True)
            suffix = ".exe" if os_name == "windows" else ""
            artifacts[target] = {
                "profile": f"{os_name}-{abi}-position-independent-core-leaf",
                "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                "symbol": fn,
                "archive": archive[fn],
                **{name: tools["check_image"](directory / (name + suffix), os_name, isa, image,
                                              verify_loader=True,
                                              executable_extent=claim.get("executableExtent"),
                                              entry_alignment=claim.get("entryAlignment", 1))[fn]
                   for name in ("runner", "node")},
            }
        checked.append({**claim, "proof": "equal", "theorem": f"{namespace}.{fn}.equal", "artifacts": artifacts})
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("registry", "modeled", "build"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()
    claims = json.loads(args.registry.read_text())["claims"]
    with redirect_stdout(sys.stderr):
        records = verify(args.build, claims, args.modeled)
    print(json.dumps(records))
