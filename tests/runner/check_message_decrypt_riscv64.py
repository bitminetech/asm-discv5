"""Bind Linux RISC-V MessageDecrypt to its LP64D User-mode proof and linked AES image."""

from pathlib import Path
import re
import runpy
import struct


COMMON = runpy.run_path(str(Path(__file__).with_name("check_message_decrypt_arm64.py")))
RESEED = runpy.run_path(str(Path(__file__).with_name("check_reseed_riscv64_equal.py")))
command, demand, digest = (COMMON[name] for name in ("command", "demand", "digest"))
RANGE, file_hash, lean_bytes = (RESEED[name] for name in ("RANGE", "file_hash", "lean_bytes"))
OPENER, COPY, GCM = (COMMON[name] for name in ("OPENER", "COPY", "GCM"))
CRYPTO_PROOF, CRYPTO_NATIVE = (COMMON[name] for name in ("CRYPTO_PROOF", "CRYPTO_NATIVE"))
GCM_RISCV64 = {
    "repository": "asm-crypto",
    "revision": CRYPTO_PROOF,
    "module": "Proofs.AES128GCMAD.RISCVEqual",
    "theorem": "Discv5.MessageDecrypt.RISCV64.Open.gcm_open_in_user_scope",
    "requirements": "Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad.requirements",
    "checkedRoot": "Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad.equal",
    "symbol": GCM,
    "abi": "lp64d-linux-user",
    "offset": 120,
}
TARGET = "linux-riscv64"
CALLER_IMAGE = "lean/ImportedProofs/Discv5MessageDecrypt/RISCV64/Image.lean"
ARCHIVE_EXTENT = 172
LINKED_EXTENT = 164
COPY_CALL = {"function": COPY, "offset": 102}
CALLS = (("copyCall", COPY, 102, 102), ("openCall", GCM, 124, 120))
RELOCATIONS = (
    (46, "R_RISCV_BRANCH", ".Ltmp62"),
    (56, "R_RISCV_BRANCH", ".Ltmp62"),
    (64, "R_RISCV_BRANCH", ".Ltmp62"),
    (102, "R_RISCV_CALL_PLT", COPY),
    (102, "R_RISCV_RELAX", "*ABS*"),
    (124, "R_RISCV_CALL_PLT", GCM),
    (124, "R_RISCV_RELAX", "*ABS*"),
    (134, "R_RISCV_BRANCH", ".Ltmp63"),
)
LINKED_ADDR = {"runner": (0x45F60, 0x45380, 0x4AAB0), "node": (0x41D20, 0x41140, 0x46D10)}
AES_OBJECT = "92ccf0ed84a16fe414aa4a14d2a67df9c91e6452515b8314a7b705e7ec2eeca7"
AES_ASSEMBLY = "asm/core/riscv64/aes.s"
TRANSITIVE = ("ctr", "expand", "ctrXor", "encrypt4", "bitslice", "sbox", "mix", "literals", "ghash", "open")


def check_crypto_source(source):
    demand(COMMON["repository_revision"](source) == CRYPTO_PROOF, "unexpected RISC-V AES proof pin")
    demand(not command("git", "-C", source, "status", "--porcelain", "--untracked-files=all"),
           "RISC-V AES provider must be a clean checkout")
    demand(command("git", "-C", source, "show", f"{CRYPTO_PROOF}:{AES_ASSEMBLY}")
           == command("git", "-C", source, "show", f"{CRYPTO_NATIVE}:{AES_ASSEMBLY}"),
           "pinned production and proof RISC-V AES assembly differ")


def relative_relocations(path, address, size, tools):
    return tuple((at - address, kind, symbol) for at, kind, symbol in tools["text_relocations"](path, ".text")
                 if address <= at < address + size)


def direct_target(word, pc):
    demand(word & 0xfff == 0xef, f"{pc:#x}: expected JAL ra")
    delta = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
    delta |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
    return pc + (delta ^ (1 << 20)) - (1 << 20)


def linked_aes(path, source, tools, scripts):
    """Compare the complete OPEN call graph to the declarations compiled from the pin."""
    gcm, ctr, ghash = scripts
    entry, direct, instructions, calls = gcm["inspect"](
        path, "linux", "riscv64", "llvm-nm", "llvm-objdump", gcm["OPEN"])
    model_dir = source / "lean/Models"

    def rv_model(name):
        raw = (model_dir / name).read_text()
        region, = re.findall(r"^namespace RISCV64\n(.*?)^end RISCV64$", raw, re.M | re.S)
        return raw, region

    def offset(model, name):
        value, = re.findall(rf"^def {name}Offset : Nat := (0x[0-9a-f]+|[0-9]+)$", model, re.M)
        return int(value, 0)

    def octets(text):
        return bytes(int(byte, 16) for byte in re.findall(r"0x([0-9a-f]{2})\b", text))

    _, gcm_model = rv_model("AES128GCMADImage.lean")
    image, = re.findall(r"^def instructions : List \(Array UInt8\) := \[\n(.*?)\n\]$", gcm_model, re.M | re.S)
    sites, = re.findall(r"^def callSites : List Nat := \[([0-9, ]+)\]$", gcm_model, re.M)
    demand(b"".join(instructions) == octets(image) and calls == [int(at) for at in sites.split(",")],
           f"{path}: OPEN wrapper does not match its checked image")
    demand(all(address == entry + offset(gcm_model, name)
               for name, (address, _) in direct.items() if name != "open"),
           f"{path}: an OPEN direct callee has an unexpected relative address")

    ctr_raw, ctr_model = rv_model("AES128CTRImage.lean")
    ctr_instructions = ctr["recorded_instructions"](ctr_raw)
    aesbase = direct["ctr"][0] - offset(ctr_model, "ctrXor")
    ranges = {"open": direct["open"], "ghash": direct["ghash"]}
    for key, (symbol, visibility) in ctr["ROUTINES"].items():
        data = b"".join(ctr_instructions["riscv64", key])
        address = aesbase + offset(ctr_model, key)
        demand(gcm["linked_symbol"](path, symbol, visibility, "llvm-nm") == address,
               f"{path}: unexpected address for {symbol}")
        actual = gcm["code_at"](path, "linux", "riscv64", address, len(data), symbol)
        demand(actual == data, f"{path}: checked AES routine {symbol} differs")
        ranges[key] = address, actual
    demand(direct["expand"] == ranges["expand"] and direct["encrypt"] == ranges["encrypt4"]
           and direct["ctr"] == ranges["ctrXor"], f"{path}: imported AES routine edges differ")
    raw, = re.findall(r"^def literals : Array UInt8 := #\[\n(.*?)\n\]$", ctr_model, re.M | re.S)
    expected_literals = octets(raw)
    literal_address = aesbase + offset(ctr_model, "literals")
    literals = gcm["code_at"](path, "linux", "riscv64", literal_address, len(expected_literals), "AES literals")
    demand(literals == expected_literals, f"{path}: AES literals differ")
    ranges["literals"] = literal_address, literals
    hash_extent = ghash["LAYOUT"]["riscv64"][1]
    hash_model = (source / ghash["IMAGE"]).read_text()
    hash_image = b"".join(ghash["model_chunks"](hash_model, "riscv64", hash_extent))
    demand(direct["ghash"][1] == hash_image, f"{path}: GHASH code differs")
    demand(set(ranges) == set(TRANSITIVE), f"{path}: incomplete transitive AES ranges")
    for key, (address, data) in ranges.items():
        tools["check_linked_mapping"](path, "linux", address, len(data) + (0 if key == "literals" else 2))
    return entry, {
        "callOffsets": calls,
        "ranges": {key: {"address": hex(address), "length": len(data), "sha256": digest(data)}
                   for key, (address, data) in sorted(ranges.items())},
    }


def lean_bytes_in_variant(path, variant):
    image = path.read_text().split("def image :", 1)[1]
    block = image.split(f"| .{variant} =>", 1)[1].split("]", 1)[0]
    return bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})\b", block))


def verify(build, trusted, owned, tools, source, riscv_calls):
    check_crypto_source(source)
    directory = build / TARGET
    archive, obj = (directory / name for name in ("libasm-discv5.a", "discv5.o"))
    wrapper = trusted / CALLER_IMAGE
    copy = lean_bytes(trusted / RESEED["COPY_IMAGE"], "def riscv64")
    demand(len(owned) == ARCHIVE_EXTENT and lean_bytes(wrapper, "def archive") == owned
           and digest(copy) == RESEED["COPY_SHA256"], "unexpected RISC-V MessageDecrypt archive or Copy model")
    demand(sorted(command("llvm-ar", "t", archive, text=True).splitlines()) == ["discv5.o", "shell.o"]
           and command("llvm-ar", "p", archive, "discv5.o") == obj.read_bytes(), "unexpected discv5 archive members")
    address, body = RANGE(obj, ".text", OPENER, ARCHIVE_EXTENT, tools)
    demand(body == owned and relative_relocations(obj, address, ARCHIVE_EXTENT, tools) == RELOCATIONS,
           "RISC-V MessageDecrypt archive code or relocation table differs")
    undefined = command("llvm-nm", "--undefined-only", "--format=just-symbols", obj, text=True).splitlines()
    demand(undefined.count(GCM) == 1, "expected exactly one undefined AES-GCM symbol")
    copy_at, copy_code = RANGE(obj, ".text", COPY, len(copy), tools)
    demand(copy_code == bytes.fromhex("01c283c2050023005500050585057d1601a08280")
           and relative_relocations(obj, copy_at, len(copy), tools) ==
           ((0, "R_RISCV_RVC_BRANCH", ".Ltmp1"), (16, "R_RISCV_RVC_JUMP", ".Ltmp0")),
           "RISC-V archive Copy bytes or internal branches differ")
    dependency = directory / "crypto-aes.o"
    demand(file_hash(dependency) == AES_OBJECT, "unexpected assembled RISC-V AES object")
    result = {
        "profile": "linux-lp64d-user-position-independent-core-imported-call",
        "loadMapping": "pc = fixed linked executable symbol address + byte offset",
        "symbol": OPENER, "nativeSymbol": OPENER,
        "archive": {"sha256": file_hash(archive), "address": hex(address), "length": ARCHIVE_EXTENT},
        "dependencyObjectSHA256": AES_OBJECT,
    }
    for key, symbol, at, _ in CALLS:
        result[key] = {"archive": {"instruction": hex(address + at), "symbol": symbol,
                                  "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"}}
    result["copyCall"]["archive"]["destination"] = hex(copy_at)
    with COMMON["crypto_checkers"](source):
        upstream = source / "tests/runner"
        scripts = tuple(runpy.run_path(str(upstream / f"check_aes128_{name}_linked_images.py"))
                        for name in ("gcm_ae", "ctr", "ghash"))
        for kind, (caller, copy_at, gcm_at) in LINKED_ADDR.items():
            binary = directory / kind
            with binary.open("rb") as binary_stream:
                header = binary_stream.read(64)
            demand(header[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", header, 16) == (2, 243)
                   and struct.unpack_from("<I", header, 48) == (5,), f"{binary}: expected fixed Linux RV64GC LP64D ELF")
            entry, code = RANGE(binary, ".text", OPENER, LINKED_EXTENT, tools)
            demand(entry == caller and code == lean_bytes_in_variant(wrapper, kind),
                   f"{binary}: caller symbol address or bytes differ")
            targets = riscv_calls(code, [{"offset": at} for _, _, _, at in CALLS])
            actual_copy, actual_code = RANGE(binary, ".text", COPY, len(copy), tools)
            actual_gcm, imports = linked_aes(binary, source, tools, scripts)
            demand((actual_copy, actual_code, actual_gcm) == (copy_at, copy, gcm_at),
                   f"{binary}: unexpected Copy or OPEN linked image")
            for (key, _, _, at), dest in zip(CALLS, (copy_at, gcm_at), strict=True):
                demand(entry + targets[at] == dest, f"{binary}: unexpected target at {at:#x}")
                result[key][kind] = {"instruction": hex(entry + at), "destination": hex(dest),
                                     "callEncoding": code[at:at + 4].hex()}
            for start, length in ((entry, LINKED_EXTENT), (copy_at, len(copy))):
                tools["check_linked_mapping"](binary, "linux", start, length)
            result[kind] = {"sha256": file_hash(binary), "address": hex(entry), "length": LINKED_EXTENT,
                            "entryAlignment": 4, "executableExtent": LINKED_EXTENT, "aes": imports}
    check_receipt(TARGET, result)
    return {TARGET: result}


def check_receipt(target, record):
    demand(target == TARGET and record["archive"]["length"] == ARCHIVE_EXTENT
           and record.get("dependencyObjectSHA256") == AES_OBJECT, "incorrect archive evidence")
    archive = int(record["archive"]["address"], 16)
    for key, symbol, at, linked in CALLS:
        evidence = record[key]
        fields = {"instruction": hex(archive + at), "symbol": symbol, "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"}
        if key == "copyCall":
            fields["destination"] = evidence["archive"].get("destination")
            demand(re.fullmatch(r"0x[0-9a-f]+", fields["destination"] or ""), "missing archive Copy destination")
        demand(evidence["archive"] == fields, f"incomplete archive evidence for {symbol}")
        for kind, (caller, copy, gcm) in LINKED_ADDR.items():
            read = evidence[kind]
            dest = copy if key == "copyCall" else gcm
            info = record[kind]
            word = read.get("callEncoding", "")
            imports = info["aes"]
            demand((info["address"], info["length"], info["executableExtent"], info["entryAlignment"]) ==
                   (hex(caller), LINKED_EXTENT, LINKED_EXTENT, 4), f"{kind}: incorrect native symbol geometry")
            demand(set(imports["ranges"]) == set(TRANSITIVE) and imports["ranges"]["open"]["address"] == hex(gcm)
                   and all(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) for row in imports["ranges"].values()),
                   f"{kind}: missing verified transitive AES ranges")
            demand(re.fullmatch(r"[0-9a-f]{8}", word) and read["instruction"] == hex(caller + linked)
                   and read["destination"] == hex(dest) and
                   direct_target(int.from_bytes(bytes.fromhex(word), "little"), caller + linked) == dest,
                   f"{kind}: incomplete linked evidence for {symbol}")


def lean_bindings(record):
    check_receipt(TARGET, record)
    root = "Discv5.MessageDecrypt.RISCV64"
    examples = []
    for kind, (caller, _, _) in LINKED_ADDR.items():
        examples.append(f"example : {root}.wrappedAddress .{kind} = {caller:#x} := by decide +kernel")
        for (key, _, _, at), child in zip(CALLS, ("copy", "gcm"), strict=True):
            link = record[key][kind]
            dest = int(link["destination"], 16)
            word = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            site = f"{root}.edge .{kind} .{child}"
            examples.extend((
                f"example : ({site}).offset = {at} := by decide +kernel",
                f"example : ({site}).encoding = .base {word:#x} := by decide +kernel",
                f"example : {root}.callPC .{kind} .{child} = {caller + at:#x} := by decide +kernel",
                f"example : {root}.destination .{kind} .{child} = {dest:#x} := by decide +kernel",
            ))
    return examples
