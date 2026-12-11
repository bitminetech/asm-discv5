"""Bind Linux RISC-V Hash to its reviewed archive, linked images, and proof source."""

from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess


RESEED = runpy.run_path(str(Path(__file__).with_name("check_reseed_riscv64_equal.py")))
SHA = {**RESEED["SHA256_RISCV64"], "offset": 62}
KECCAK = {
    "repository": "asm-crypto",
    "revision": SHA["revision"],
    "module": "Proofs.Keccak256.RISCV64Equal",
    "theorem": "Crypto.Keccak256.RISCV64.native_call_from_permissions",
    "requirements": "Crypto.Keccak256.RISCV64.keccak256.requirements",
    "checkedRoot": "Crypto.Keccak256.RISCV64.keccak256.equal",
    "publicTheorem": "Crypto.Keccak256.RISCV64.call_public",
    "symbol": "crypto_keccak256",
    "abi": "lp64d-linux-user",
    "offset": 68,
    "textSHA256": "cf248ca1ff2d0b0b7cb01be003e1fa278f0b048b8523b921133e933b96f34a6c",
}
HASH_RISCV64 = {"sha256": SHA, "keccak256": KECCAK}
COPY_CALL = {"function": "discv5_copy", "offset": 50}
FUNCTION = "discv5_hash"
TARGET = "linux-riscv64"
SOURCE_BLOB = "a648da23f9b16aba00c71c8c939921be261aec8f"
KECCAK_OBJECT = "5fb71f03e5227fb16783251e44349ba3a5692c964045db918ea3881d580e2dd6"
KECCAK_OBJECT_TEXT = "d8af145de6bad0cb5757d7592f9e3a56d0fdf7f73a64f2fe58e91f170b6b712e"
ARCHIVE_EXTENT = 114
LINKED_EXTENT = 102
FETCH_BOUND = 104
FETCH_TAIL = bytes.fromhex("1300")
RANGE = RESEED["RANGE"]

# Archive branch sites include the three unrelaxed AUIPC/JALR pairs. Both local
# selector relocations are independently bound to their linked instructions.
CALLS = (
    ("discv5_copy", 50, 50, RESEED["COPY_SHA256"], 4),
    ("crypto_sha256", 66, 62, SHA["textSHA256"], 8),
    ("crypto_keccak256", 76, 68, KECCAK["textSHA256"], 8),
)
OBJECTS = {
    "crypto_sha256": ("crypto-sha256.o", RESEED["OBJECT_SHA256"], RESEED["OBJECT_TEXT_SHA256"]),
    "crypto_keccak256": ("crypto-keccak.o", KECCAK_OBJECT, KECCAK_OBJECT_TEXT),
}
ARCHIVE_RELOCATIONS = (
    (50, "R_RISCV_CALL_PLT", "discv5_copy"), (50, "R_RISCV_RELAX", "*ABS*"),
    (62, "R_RISCV_BRANCH", ".Ltmp26"),
    (66, "R_RISCV_CALL_PLT", "crypto_sha256"), (66, "R_RISCV_RELAX", "*ABS*"),
    (74, "R_RISCV_RVC_JUMP", ".Ltmp27"),
    (76, "R_RISCV_CALL_PLT", "crypto_keccak256"), (76, "R_RISCV_RELAX", "*ABS*"),
)


def pinned_source(path, git):
    assembly = "asm/core/riscv64/keccak.s"
    for revision in ("HEAD", RESEED["NATIVE_REVISION"]):
        if git(path, "rev-parse", f"{revision}:{assembly}") != SOURCE_BLOB:
            raise ValueError("RISC-V Keccak proof and native pins differ from the reviewed assembly")


def octets(contents):
    return bytes.fromhex(" ".join(re.findall(r"0x([0-9a-fA-F]{2})\b", contents)))


def native_images(trusted, source):
    copy = RESEED["lean_bytes"](trusted / RESEED["COPY_IMAGE"], "def riscv64")
    sha = RESEED["lean_bytes"](source / RESEED["CRYPTO_IMAGE"], "#[")
    image = (source / "lean/Models/Keccak256Image.lean").read_text()
    region = image.split("namespace RISCV64\n", 1)[1].split("end RISCV64", 1)[0]
    tables = [re.search(rf"^def {name} : [^=]*? := (.*?)(?=^def |Z)", region, re.M | re.S)[1]
              for name in ("instructions", "padding", "constants")]
    keccak = b"".join(map(octets, tables))
    images = dict(zip((symbol for symbol, *_ in CALLS), (copy, sha, keccak)))
    for name, expected_length in zip(images, (20, 0x540, 0x620)):
        digest = next(digest for symbol, _, _, digest, _ in CALLS if symbol == name)
        if len(images[name]) != expected_length or sha256(images[name]).hexdigest() != digest:
            raise ValueError(f"{name}: pinned RISC-V symbol image differs")
    return images


def linked_caller_image(trusted, kind):
    image = (trusted / "lean/ImportedProofs/Discv5HashRISCV64/Image.lean").read_text()
    clauses = image.split("def image", 1)[1].split("theorem byte_extents")[0]
    return octets(clauses.split(f"| .{kind} =>", 1)[1].split("| .", 1)[0])


def check_elf_header(path, file_type):
    with path.open("rb") as stream:
        header = stream.read(64)
    if (len(header) != 64 or header[:7] != bytes.fromhex("7f454c46020101")
        or int.from_bytes(header[16:18], "little") != file_type
        or int.from_bytes(header[18:20], "little") != 243
        or int.from_bytes(header[48:52], "little") != 5):
        raise ValueError(f"{path}: expected an RV64 ELF with compressed instructions and the double-float ABI")


def local_relocations(path, start, size, tools):
    return [(at - start, kind, symbol) for at, kind, symbol in tools["text_relocations"](path, ".text")
            if start <= at < start + size]


def exact_artifacts(build, trusted, owned, tools, source, riscv_calls):
    folder = build / TARGET
    images = native_images(trusted, source)
    file_hash = RESEED["file_hash"]
    expected = RESEED["lean_bytes"](trusted / "lean/Requirements/Discv5HashRISCV64.lean", "def archive")
    if len(owned) != ARCHIVE_EXTENT or owned != expected:
        raise ValueError("RISC-V Hash archive model differs from the reviewed image")
    for symbol, (object_name, exact_object, exact_text) in OBJECTS.items():
        dependency = folder / object_name
        check_elf_header(dependency, 1)
        _, text = RANGE(dependency, ".text", symbol, len(images[symbol]), tools)
        if file_hash(dependency) != exact_object or sha256(text).hexdigest() != exact_text:
            raise ValueError(f"{symbol}: RISC-V dependency text or object differs")
    archive = folder / "libasm-discv5.a"
    obj = folder / "discv5.o"
    check_elf_header(obj, 1)
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if (sorted(members) != ["discv5.o", "shell.o"]
        or subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes()):
        raise ValueError("expected the reviewed discv5.o in the RISC-V archive")
    caller, text = RANGE(obj, ".text", FUNCTION, ARCHIVE_EXTENT, tools)
    if text != owned or tuple(local_relocations(obj, caller, ARCHIVE_EXTENT, tools)) != ARCHIVE_RELOCATIONS:
        raise ValueError("RISC-V Hash archive text or relocation differs")
    copy, copy_text = RANGE(obj, ".text", "discv5_copy", 20, tools)
    if (copy_text != bytes.fromhex("01c283c2050023005500050585057d1601a08280")
        or local_relocations(obj, copy, 20, tools) !=
        [(0, "R_RISCV_RVC_BRANCH", ".Ltmp1"), (16, "R_RISCV_RVC_JUMP", ".Ltmp0")]):
        raise ValueError("RISC-V Copy archive text or relocation differs")
    record = {
        "profile": "linux-lp64d-user-position-independent-core-imported-call",
        "loadMapping": "pc = linked ELF symbol address + byte offset",
        "symbol": FUNCTION, "nativeSymbol": FUNCTION,
        "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": ARCHIVE_EXTENT},
        "importedCalls": {},
    }
    by_symbol = {}
    for symbol, at, _, digest, _ in CALLS:
        binding = {"textSHA256": digest, "archive": {
            "instruction": hex(caller + at), "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX", "symbol": symbol}}
        if symbol in OBJECTS:
            _, object_hash, text_hash = OBJECTS[symbol]
            binding.update(dependencyObjectSHA256=object_hash, dependencyTextSHA256=text_hash)
            record["importedCalls"][symbol] = binding
        else:
            binding["archive"]["destination"] = hex(copy)
            record["copyCall"] = binding
        by_symbol[symbol] = binding
    for kind in ("runner", "node"):
        path = folder / kind
        check_elf_header(path, 2)
        caller, fetched = RANGE(path, ".text", FUNCTION, FETCH_BOUND, tools)
        if (caller % 4 or fetched[:LINKED_EXTENT] != linked_caller_image(trusted, kind)
            or fetched[LINKED_EXTENT:] != FETCH_TAIL):
            raise ValueError(f"{path}: exact Hash text or final fetch granule differs")
        branches = riscv_calls(fetched[:LINKED_EXTENT], [{"offset": at} for _, _, at, _, _ in CALLS])
        ranges = [(caller, FETCH_BOUND)]
        record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": LINKED_EXTENT,
                        "entryAlignment": 4, "executableExtent": FETCH_BOUND, "fetchTail": FETCH_TAIL.hex()}
        for symbol, _, at, _, alignment in CALLS:
            expected_child = images[symbol]
            address, child = RANGE(path, ".text", symbol, len(expected_child), tools)
            if child != expected_child or address % alignment or caller + branches[at] != address:
                raise ValueError(f"{path}: linked {symbol} text, alignment or destination differs")
            if any(max(a, address) < min(a + n, address + len(child)) for a, n in ranges):
                raise ValueError(f"{path}: overlapping linked Hash and child ranges")
            ranges.append((address, len(child)))
            by_symbol[symbol][kind] = {"instruction": hex(caller + at), "destination": hex(address),
                                       "callEncoding": fetched[at:at + 4].hex()}
        for at, size in ranges:
            tools["check_linked_mapping"](path, "linux", at, size)
    return {TARGET: record}


def check_receipt(target, record):
    if target != TARGET or record["archive"]["length"] != ARCHIVE_EXTENT:
        raise ValueError("unexpected RISC-V Hash receipt target or archive extent")
    if set(record["importedCalls"]) != set(OBJECTS):
        raise ValueError("unexpected RISC-V Hash child imports")
    for symbol, archive_at, linked_at, digest, alignment in CALLS:
        evidence = record["importedCalls"][symbol] if symbol in OBJECTS else record["copyCall"]
        archive = {"instruction": hex(int(record["archive"]["address"], 16) + archive_at),
                   "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX", "symbol": symbol}
        fields = {"archive", "runner", "node", "textSHA256"}
        if symbol in OBJECTS:
            fields.update(("dependencyObjectSHA256", "dependencyTextSHA256"))
            _, obj_hash, text_hash = OBJECTS[symbol]
            if evidence.get("dependencyObjectSHA256") != obj_hash or evidence.get("dependencyTextSHA256") != text_hash:
                raise ValueError(f"{target}: unexpected RISC-V {symbol} object")
        else:
            destination = evidence["archive"].get("destination", "")
            if not re.fullmatch(r"0x[0-9a-f]+", destination):
                raise ValueError(f"{target}: missing RISC-V Copy archive destination")
            archive["destination"] = destination
        if set(evidence) != fields or evidence["archive"] != archive or evidence["textSHA256"] != digest:
            raise ValueError(f"{target}: incomplete {symbol} call evidence")
        for kind in ("runner", "node"):
            link = evidence[kind]
            base = int(record[kind]["address"], 16)
            if (base % 4 or record[kind].get("entryAlignment") != 4
                or record[kind].get("executableExtent") != FETCH_BOUND
                or record[kind]["length"] != LINKED_EXTENT or record[kind].get("fetchTail") != FETCH_TAIL.hex()):
                raise ValueError(f"{target}: incorrect {kind} Hash fetch extent")
            pc = base + linked_at
            if (set(link) != {"instruction", "destination", "callEncoding"}
                or not re.fullmatch(r"[0-9a-f]{8}", link["callEncoding"]) or link["instruction"] != hex(pc)):
                raise ValueError(f"{target}: incomplete {kind} {symbol} JAL evidence")
            word = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            disp = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
            disp |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
            address = pc + (disp ^ (1 << 20)) - (1 << 20)
            if word & 0xfff != 0xef or address % alignment or link["destination"] != hex(address):
                raise ValueError(f"{target}: wrong {kind} {symbol} JAL destination")


def lean_bindings(record):
    check_receipt(TARGET, record)
    examples = []
    for kind in ("runner", "node"):
        caller = record[kind]["address"]
        for child, evidence in (("copy", record["copyCall"]), ("sha", record["importedCalls"]["crypto_sha256"]),
                                ("keccak", record["importedCalls"]["crypto_keccak256"])):
            link = evidence[kind]
            word = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            examples.extend((
                f"example : Discv5.Hash.RISCV64.wrappedAddress .{kind} = {caller}#64 := by decide +kernel",
                f"example : Discv5.Hash.RISCV64.callPC .{kind} .{child} = {link['instruction']}#64 := by decide +kernel",
                f"example : (Discv5.Hash.RISCV64.edge .{kind} .{child}).encoding = .base {word:#x} := by decide +kernel",
                f"example : Discv5.Hash.RISCV64.destination .{kind} .{child} = {link['destination']}#64 := by decide +kernel",
            ))
    return examples
