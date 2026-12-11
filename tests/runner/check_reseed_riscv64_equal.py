"""Bind the RISC-V Reseed caller and both callees to independently checked images."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

FUNCTION = "discv5_reseed"
TARGET = "linux-riscv64"
NATIVE_REVISION = "6df4597fa0c3584d5eef4f89cbc647797316853d"
COPY_CALL = {"function": "discv5_copy", "offset": 76}
SHA256_RISCV64 = {
    "repository": "asm-crypto",
    "revision": "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91",
    "module": "Proofs.RISCV64.ModeledBaseline",
    "theorem": "Crypto.RISCV64.SailPort.sha_call_path",
    "requirements": "Crypto.RISCV64.modeledRequirements",
    "checkedRoot": "Crypto.RISCV64.modeled_baseline",
    "referenceTheorem": "Crypto.Reference.sha256_matches_fips",
    "symbol": "crypto_sha256",
    "abi": "lp64d-linux-user",
    "offset": 86,
    "textSHA256": "fedb577802d60a6a606fff69f6c51e418af8dcd7b35f114f3712f3601bde19d8",
}
OBJECT_SHA256 = "779898bfb34a549c0eda4826bee6c7c53db27e8b4830d1a92d11a44b8a372231"
OBJECT_TEXT_SHA256 = "6ba2b75758a4ce9a57354fdcffa03faabb9a2dcbc3c357485949df0458352f3a"
COPY_SHA256 = "7862f4d6d7d9346acae8d61e510e5d846f6f1a703b840c35e654d18b66665894"
ARCHIVE_CALLS = ((76, "discv5_copy"), (90, "crypto_sha256"))
LINKED_CALLS = ((76, "discv5_copy"), (86, "crypto_sha256"))
COPY_IMAGE = "lean/Models/Discv5CopyImage.lean"
CALLER_IMAGE = "lean/ImportedProofs/Discv5ReseedRISCV64/Image.lean"
CRYPTO_IMAGE = "lean/Models/RISCV64SHA256Image.lean"
RANGE = runpy.run_path(str(Path(__file__).with_name("check_reseed_x86_equal.py")))["native_range"]


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_bytes(path, marker):
    block = path.read_text().split(marker, 1)[1].split("]", 1)[0]
    return bytes.fromhex(" ".join(re.findall(r"0x([0-9a-fA-F]{2})\b", block)))


def exact_artifacts(build, trusted, owned, tools, source, riscv_calls):
    folder = build / TARGET
    wrapper = trusted / CALLER_IMAGE
    copy = lean_bytes(trusted / COPY_IMAGE, "def riscv64")
    sha = lean_bytes(source / CRYPTO_IMAGE, "#[")
    if (len(owned) != 128 or owned != lean_bytes(wrapper, "def archive")
        or len(copy) != 20 or hashlib.sha256(copy).hexdigest() != COPY_SHA256
        or len(sha) != 1344 or hashlib.sha256(sha).hexdigest() != SHA256_RISCV64["textSHA256"]):
        raise ValueError("RISC-V Reseed, Copy or SHA-256 model differs from the reviewed image")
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
    if text != owned or actual != want or undefined.count("crypto_sha256") != 1:
        raise ValueError("RISC-V archive text or direct-call relocation pair differs")
    record = {
        "profile": "linux-lp64d-user-position-independent-core-imported-call",
        "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
        "symbol": FUNCTION, "nativeSymbol": FUNCTION,
        "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": len(owned)},
    }
    for key, (at, symbol), digest in zip(("copyCall", "importedCall"), ARCHIVE_CALLS,
                                         (COPY_SHA256, SHA256_RISCV64["textSHA256"])):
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
        caller, linked = RANGE(path, ".text", FUNCTION, 120, tools)
        if (caller % 4 or linked != lean_bytes(wrapper, f"def {kind}Image")
            or (linked[:76], linked[80:86], linked[90:]) != (owned[:76], owned[84:90], owned[98:])):
            raise ValueError(f"{path}: wrapper differs beyond its exact two relaxed JALs")
        targets = riscv_calls(linked, [{"offset": at} for at, _ in LINKED_CALLS])
        ranges = [(caller, 120)]
        record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": 120,
                        "entryAlignment": 4, "executableExtent": 120}
        for key, (at, symbol), expect, alignment in zip(
            ("copyCall", "importedCall"), LINKED_CALLS, (copy, sha), (4, 8)
        ):
            destination, code = RANGE(path, ".text", symbol, len(expect), tools)
            if code != expect or destination % alignment or caller + targets[at] != destination:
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
        raise ValueError(f"{target}: expected Linux RISC-V Reseed")
    for key, (archive_at, symbol), (linked_at, _), digest in zip(
        ("copyCall", "importedCall"), ARCHIVE_CALLS, LINKED_CALLS,
        (COPY_SHA256, SHA256_RISCV64["textSHA256"])
    ):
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
            if (base % 4 or record[kind].get("entryAlignment") != 4
                or record[kind].get("executableExtent") != 120 or record[kind]["length"] != 120):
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
            if word & 0xfff != 0xef or link["destination"] != hex(destination):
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
            examples.extend((
                f"example : (callSite .{kind} .{child}).offset = {inst - base} := by decide +kernel",
                f"example : (callSite .{kind} .{child}).encoding = .base {word:#x} := by decide +kernel",
                f"example : ({base:#x} : BitVec 64) + childOffset .{kind} .{child} = {dest:#x} := by decide +kernel",
                f"example : (callSite .{kind} .{child}).instr = .JAL (callImmediate .{kind} .{child}, .Regidx 1) :="
                f" (call_site_linked .{kind} .{child}).2.1",
            ))
    return examples


def pinned_source(path, trusted, git):
    """Require the exact source theorem pin and the unchanged native SHA pin."""
    if git(path, "rev-parse", "HEAD") != SHA256_RISCV64["revision"]:
        raise ValueError("RISC-V proof source differs from the exact registered revision")
    if git(path, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("RISC-V proof source must be clean")
    if (path / "lean-toolchain").read_bytes() != (trusted / "lean-toolchain").read_bytes():
        raise ValueError("RISC-V proof and wrapper must use the same Lean toolchain")
    recipe = (trusted / "platform/deps.sh").read_text().splitlines()
    if recipe.count(f"fetch asm-crypto {NATIVE_REVISION}") != 1:
        raise ValueError("RISC-V native dependency must use the registered native revision")
    assembly = "asm/core/riscv64/sha256.s"
    for revision in ("HEAD", NATIVE_REVISION):
        if git(path, "rev-parse", f"{revision}:{assembly}") != "2d6b26a3bd05bf7963f8ca76c9c6374ae51deddd":
            raise ValueError("RISC-V native and proof SHA-256 sources must match the reviewed source")
    pins = {
        "lean/Imports/arm64": "b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b",
        "lean/Imports/sail-riscv-lean": "51c635c460125ac87955d061fcd902ce03b8011f",
    }
    for checkout in (path, trusted):
        for submodule, revision in pins.items():
            if (git(checkout, "ls-tree", "HEAD", submodule) != f"160000 commit {revision}\t{submodule}"
                or git(checkout / submodule, "rev-parse", "HEAD") != revision):
                raise ValueError(f"incorrect checkout for the exact RISC-V proof model {submodule}")



def pinned_sail(path, trusted, git):
    revision = "079463134b9c50450b8393e1566a09fc492a34d9"
    for checkout in (path, trusted):
        packages = json.loads((checkout / "lake-manifest.json").read_text())["packages"]
        expected = [("https://github.com/rems-project/lean-sail", revision)]
        package = checkout / ".lake/packages/Sail"
        if ([(item["url"], item["rev"]) for item in packages if item["name"] == "Sail"] != expected
            or git(package, "rev-parse", "HEAD") != revision
            or git(package, "status", "--porcelain", "--untracked-files=all")):
            raise ValueError("incorrect checkout for the transitive Lean Sail package")
