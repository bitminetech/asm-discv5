"""Bind approved core proof images to the archives and loaded binaries."""

import argparse
from contextlib import redirect_stdout
import json
from pathlib import Path
import runpy
import sys


def arm64_calls(body, bindings):
    """Recover every direct BL target from the exact little-endian image."""
    if len(body) % 4:
        raise ValueError("an ARM64 call image must contain complete instruction words")
    branches = {}
    for offset in range(0, len(body), 4):
        word = int.from_bytes(body[offset:offset + 4], "little")
        if (word & 0xFFFFFC1F) in {0xD61F0000, 0xD63F0000}:
            raise ValueError(f"indirect branch at {offset:#x} requires a separate target proof")
        if word >> 26 == 0b100101:
            immediate = word & 0x03FFFFFF
            displacement = (immediate ^ (1 << 25)) - (1 << 25)
            branches[offset] = offset + 4 * displacement
    if set(branches) != {call["offset"] for call in bindings}:
        raise ValueError("reviewed call sites do not match the BL instructions in the image")
    return branches


def x86_calls(body, bindings):
    """Read signed CALL displacements from linked, separately disassembled sites."""
    branches = {}
    for call in bindings:
        offset = call["offset"]
        encoding = body[offset:offset + 5]
        if len(encoding) != 5 or encoding[0] != 0xE8:
            raise ValueError(f"reviewed x86-64 call at {offset:#x} is not a direct CALL")
        branches[offset] = offset + 5 + int.from_bytes(encoding[1:], "little", signed=True)
    return branches


def bind_local_calls(checked, expected):
    by_key = {(claim["isa"], claim["function"]): claim for claim in checked}
    for claim in checked:
        fn, isa = claim["function"], claim["isa"]
        bindings = claim.get("localCalls", [])
        if not bindings:
            continue
        decode = {"arm64": arm64_calls, "x86_64": x86_calls}.get(isa)
        if decode is None:
            raise ValueError(f"{fn}: unsupported direct-call binding on {isa}")
        branches = decode(expected[isa, fn], bindings)
        for target, records in claim["artifacts"].items():
            bound = []
            for binding in bindings:
                offset = binding["offset"]
                name = binding["function"]
                callee = by_key[isa, name]
                other = callee["artifacts"][target]
                locations = {}
                for kind in ("archive", "runner", "node"):
                    source, destination = records[kind], other[kind]
                    caller_pc, callee_pc = int(source["address"], 16), int(destination["address"], 16)
                    if source["sha256"] != destination["sha256"] or caller_pc + branches[offset] != callee_pc:
                        raise ValueError(f"{target}/{kind}: {fn}+{offset:#x} does not bind to {name}")
                    locations[kind] = {"instruction": hex(caller_pc + offset), "destination": hex(callee_pc)}
                bound.append({"symbol": name, "theorem": callee["theorem"], "offset": offset,
                              "locations": locations})
            records["linkedCalls"] = bound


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
        actual_calls = set()
        for row in calls.read_text().splitlines():
            caller, callee = row.split()
            if caller == fn:
                actual_calls.add(callee)
        calls_at = {site["offset"]: site["function"] for site in claim.get("localCalls", [])}
        if actual_calls != set(calls_at.values()):
            raise ValueError(f"{isa}.{fn}: built calls differ from the registered callee contracts")
        artifacts = {}
        for os_name in systems:
            target = f"{os_name}-{isa}"
            directory = build / target
            image = {fn: expected[isa, fn]}
            archive = tools["check_archive"](directory / "libasm-discv5.a", os_name, isa, image,
                                             verify_loader=True, call_bindings={fn: calls_at})
            suffix = ".exe" if os_name == "windows" else ""
            artifacts[target] = {
                "profile": f"{os_name}-{abi}-{claim['profile']}",
                "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                "symbol": fn,
                "archive": archive[fn],
                **{name: tools["check_image"](directory / (name + suffix), os_name, isa, image,
                                              verify_loader=True,
                                              call_bindings={fn: calls_at},
                                              executable_extent=claim.get("executableExtent"),
                                              entry_alignment=claim.get("entryAlignment", 1))[fn]
                   for name in ("runner", "node")},
            }
        checked.append({**claim, "proof": "equal", "theorem": f"{namespace}.{fn}.equal", "artifacts": artifacts})
    bind_local_calls(checked, expected)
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
