"""Bind the RISC-V Random caller and both callees to independently checked images."""

import hashlib
from pathlib import Path
import re
import runpy
import subprocess

FUNCTION = "discv5_random"
TARGET = "linux-riscv64"
RESEED = runpy.run_path(str(Path(__file__).with_name("check_reseed_riscv64_equal.py")))
COPY_CALL = {"function": "discv5_copy", "offset": 116}
SHA256 = {**RESEED["SHA256_RISCV64"], "offset": 94}
ARCHIVE_EXTENT = 162
LINKED_EXTENT = 154
FETCH_EXTENT = 156
FETCH_TAIL = bytes.fromhex("1300")
ARCHIVE_COPY_OFFSET = 120
ARCHIVE_CALLS = ((94, "crypto_sha256"), (ARCHIVE_COPY_OFFSET, "discv5_copy"))
LINKED_CALLS = ((94, "crypto_sha256"), (116, "discv5_copy"))
ARCHIVE_BRANCHES = ((34, "R_RISCV_BRANCH", ".Ltmp29"), (106, "R_RISCV_BRANCH", ".Ltmp30"),
                    (130, "R_RISCV_RVC_JUMP", ".Ltmp28"))
LINKED_ADDR = {"runner": (0x455e0, 0x49750, 0x45380), "node": (0x413a0, 0x459b0, 0x41140)}
CALLER_IMAGE = "lean/ImportedProofs/Discv5RandomRISCV64/Image.lean"
OBJECT_SHA256 = RESEED["OBJECT_SHA256"]
OBJECT_TEXT_SHA256 = RESEED["OBJECT_TEXT_SHA256"]
COPY_SHA256 = RESEED["COPY_SHA256"]
RANGE = RESEED["RANGE"]
lean_bytes = RESEED["lean_bytes"]
file_hash = RESEED["file_hash"]


def exact_artifacts(build, trusted, owned, tools, source, riscv_calls):
    folder = build / TARGET
    wrapper = trusted / CALLER_IMAGE
    copy = lean_bytes(trusted / RESEED["COPY_IMAGE"], "def riscv64")
    sha = lean_bytes(source / RESEED["CRYPTO_IMAGE"], "#[")
    if (len(owned) != ARCHIVE_EXTENT or owned != lean_bytes(wrapper, "def archive")
        or len(copy) != 20 or hashlib.sha256(copy).hexdigest() != COPY_SHA256
        or len(sha) != 1344 or hashlib.sha256(sha).hexdigest() != SHA256["textSHA256"]):
        raise ValueError("RISC-V Random, Copy or SHA-256 model differs from the reviewed image")
    dependency = folder / "crypto-sha256.o"
    # The relocatable SHA object retains local branch, pool and alignment relocations.
    unlinked = RANGE(dependency, ".text", "crypto_sha256", len(sha), tools)[1]
    if file_hash(dependency) != OBJECT_SHA256 or hashlib.sha256(unlinked).hexdigest() != OBJECT_TEXT_SHA256:
        raise ValueError("RISC-V native SHA-256 object differs from the reviewed image")
    archive = folder / "libasm-discv5.a"
    obj = folder / "discv5.o"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if (sorted(members) != ["discv5.o", "shell.o"]
        or subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes()):
        raise ValueError("expected one RISC-V discv5.o in the archive")
    caller, text = RANGE(obj, ".text", FUNCTION, len(owned), tools)
    relocations = tools["text_relocations"](obj, ".text")
    actual = [(at - caller, kind, symbol) for at, kind, symbol in relocations
              if caller <= at < caller + len(owned)]
    want = [relocation for at, callee in ARCHIVE_CALLS
            for relocation in ((at, "R_RISCV_CALL_PLT", callee), (at, "R_RISCV_RELAX", "*ABS*"))]
    undefined = subprocess.check_output(
        ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
    if text != owned or actual != sorted([*want, *ARCHIVE_BRANCHES], key=lambda row: row[0]) or undefined.count("crypto_sha256") != 1:
        raise ValueError("RISC-V archive text or direct-call relocation pair differs")
    record = {
        "profile": "linux-lp64d-user-position-independent-core-imported-call",
        "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
        "symbol": FUNCTION, "nativeSymbol": FUNCTION,
        "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": len(owned)},
    }
    for key, (at, symbol), digest in zip(("importedCall", "copyCall"), ARCHIVE_CALLS,
                                         (SHA256["textSHA256"], COPY_SHA256)):
        record[key] = {"textSHA256": digest, "archive": {
            "instruction": hex(caller + at), "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX", "symbol": symbol}}
    copy_archive, copy_text = RANGE(obj, ".text", "discv5_copy", len(copy), tools)
    copy_relocations = [(at - copy_archive, kind, symbol) for at, kind, symbol in relocations
                        if copy_archive <= at < copy_archive + len(copy)]
    if (copy_text != bytes.fromhex("01c283c2050023005500050585057d1601a08280")
        or copy_relocations != [(0, "R_RISCV_RVC_BRANCH", ".Ltmp1"), (16, "R_RISCV_RVC_JUMP", ".Ltmp0")]):
        raise ValueError("RISC-V archive Copy image or internal branch relocations differ")
    record["copyCall"]["archive"]["destination"] = hex(copy_archive)
    record["importedCall"].update(dependencyObjectSHA256=OBJECT_SHA256,
                                  dependencyTextSHA256=OBJECT_TEXT_SHA256)
    for kind in ("runner", "node"):
        path = folder / kind
        caller, fetched = RANGE(path, ".text", FUNCTION, FETCH_EXTENT, tools)
        linked = fetched[:LINKED_EXTENT]
        if (caller != LINKED_ADDR[kind][0] or linked != lean_bytes(wrapper, f"| .{kind} =>")
            or fetched[LINKED_EXTENT:] != FETCH_TAIL):
            raise ValueError(f"{path}: Random caller address, instructions or final fetch halfword differ")
        targets = riscv_calls(linked, [{"offset": at} for at, _ in LINKED_CALLS])
        ranges = [(caller, FETCH_EXTENT)]
        record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": LINKED_EXTENT,
                        "entryAlignment": 4, "executableExtent": FETCH_EXTENT, "fetchTail": FETCH_TAIL.hex()}
        for key, (at, symbol), expect, alignment, expected_destination in zip(
            ("importedCall", "copyCall"), LINKED_CALLS, (sha, copy), (8, 4), LINKED_ADDR[kind][1:]
        ):
            destination, code = RANGE(path, ".text", symbol, len(expect), tools)
            if code != expect or destination % alignment or destination != expected_destination or caller + targets[at] != destination:
                raise ValueError(f"{path}: linked {symbol} text, alignment or target differs")
            if any(max(a, destination) < min(a + n, destination + len(expect)) for a, n in ranges):
                raise ValueError(f"{path}: overlapping verified linked ranges")
            ranges.append((destination, len(expect)))
            record[key][kind] = {"instruction": hex(caller + at), "destination": hex(destination),
                                 "callEncoding": linked[at:at + 4].hex()}
        for at, size in ranges:
            tools["check_linked_mapping"](path, "linux", at, size)
    return {TARGET: record}


def check_receipt(target, record):
    if target != TARGET:
        raise ValueError(f"{target}: expected Linux RISC-V Random")
    for index, (key, (archive_at, symbol), (linked_at, _), digest) in enumerate(zip(
        ("importedCall", "copyCall"), ARCHIVE_CALLS, LINKED_CALLS,
        (SHA256["textSHA256"], COPY_SHA256)
    ), start=1):
        evidence = record[key]
        archive = {"instruction": hex(int(record["archive"]["address"], 16) + archive_at),
                   "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX", "symbol": symbol}
        fields = {"archive", "runner", "node", "textSHA256"}
        if key == "copyCall":
            archive["destination"] = evidence["archive"].get("destination")
            if not re.fullmatch(r"0x[0-9a-f]+", archive["destination"] or ""):
                raise ValueError(f"{target}: missing Copy archive destination")
        else:
            fields.update(("dependencyObjectSHA256", "dependencyTextSHA256"))
            if (evidence.get("dependencyObjectSHA256") != OBJECT_SHA256
                or evidence.get("dependencyTextSHA256") != OBJECT_TEXT_SHA256):
                raise ValueError(f"{target}: unexpected RISC-V SHA-256 object")
        if set(evidence) != fields or evidence["archive"] != archive or evidence["textSHA256"] != digest:
            raise ValueError(f"{target}: incomplete {symbol} call evidence")
        for kind in ("runner", "node"):
            link = evidence[kind]
            base = int(record[kind]["address"], 16)
            if (base != LINKED_ADDR[kind][0] or record[kind].get("entryAlignment") != 4
                or record[kind].get("executableExtent") != FETCH_EXTENT or record[kind]["length"] != LINKED_EXTENT
                or record[kind].get("fetchTail") != FETCH_TAIL.hex()):
                raise ValueError(f"{target}: incorrect {kind} caller extent or alignment")
            pc = base + linked_at
            if (set(link) != {"instruction", "destination", "callEncoding"}
                or not re.fullmatch(r"[0-9a-f]{8}", link["callEncoding"])
                or link["instruction"] != hex(pc)):
                raise ValueError(f"{target}: incomplete {kind} {symbol} JAL evidence")
            word = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            displacement = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
            displacement |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
            destination = pc + (displacement ^ (1 << 20)) - (1 << 20)
            if word & 0xfff != 0xef or link["destination"] != hex(destination) or destination != LINKED_ADDR[kind][index]:
                raise ValueError(f"{target}: wrong {kind} {symbol} JAL destination")


def lean_bindings(record):
    check_receipt(TARGET, record)
    examples = []
    for kind in ("runner", "node"):
        for slot, child in (("copyCall", "copy"), ("importedCall", "sha")):
            link = record[slot][kind]
            inst = int(link["instruction"], 16)
            dest = int(link["destination"], 16)
            base = int(record[kind]["address"], 16)
            word = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            site = f"Discv5.Random.RISCV64.edge .{kind} .{child}"
            examples.extend((
                f"example : Discv5.Random.RISCV64.wrappedAddress .{kind} = {base:#x} := by decide +kernel",
                f"example : ({site}).offset = {inst - base} := by decide +kernel",
                f"example : ({site}).encoding = .base {word:#x} := by decide +kernel",
                f"example : Discv5.Random.RISCV64.callPC .{kind} .{child} = {inst:#x} := by decide +kernel",
                f"example : Discv5.Random.RISCV64.destination .{kind} .{child} = {dest:#x} := by decide +kernel",
            ))
    return examples
