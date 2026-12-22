"""Check native Linux RISC-V WHOAREYOU linkages against the reviewed Lean images."""

from pathlib import Path
import re
import runpy
import struct


HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE / "check_message_decrypt_riscv64.py"))
RESEED = COMMON["RESEED"]
FETCH = COMMON["COMMON"]
CALLER_IMAGE = "lean/ImportedProofs/Discv5SendWhoareyouRISCV64/Image.lean"
CALLER = "discv5_send_whoareyou"
COPY = "discv5_copy"
CTR = "crypto_aes128_ctr"
SEND = "discv5_send_packet"
ACTION = "discv5_action"
ZERO = "discv5_zero"
ARCHIVE_EXTENT = 234
LINKED_EXTENT = 214
CALLS = ((98, 98, COPY), (116, 112, CTR), (166, 158, COPY), (182, 170, COPY), (196, 180, SEND))
LOCAL_CALLS = [{"function": symbol, "offset": site} for _, site, symbol in CALLS if symbol != CTR]
TARGET = "linux-riscv64"
LINKED = {"runner": (0x475f0, 12672), "node": (0x433b0, 13856)}
CTR_RISCV64 = {
    "repository": "asm-crypto",
    "revision": "8d5954e13d12a42427acdfe4004679ca1c569168",
    "module": "Proofs.AES128CTR.RISCV64WrapperBaseline",
    "theorem": "Discv5.SendWhoareyou.RISCV64.linked_mask_stage",
    "requirements": "Crypto.AES128CTR.RISCV64.aes128_ctr.requirements",
    "checkedRoot": "Crypto.AES128CTR.RISCV64.aes128_ctr.equal",
    "symbol": "crypto_aes128_ctr",
    "abi": "lp64d-linux-user",
    "offset": 112,
    "referenceTheorem": "Discv5.SendWhoareyou.reference_agrees",
    "publicTheorem": "Crypto.AES128CTR.RISCV64.wrapper_success_public_trace"
}
ARCHIVE_RELOCS = tuple(row for at, _, symbol in CALLS for row in
                       ((at, "R_RISCV_CALL_PLT", symbol), (at, "R_RISCV_RELAX", "*ABS*")))
CLOSURE = {
    SEND: (0, "lean/Models/Discv5SendPacketRISCV64Image.lean", "def image", 124,
           {54: ACTION, 72: COPY, 90: COPY}),
    ACTION: (-128, "lean/Models/Discv5ActionRISCV64.lean", "def sites", 120, {74: ZERO}),
    COPY: (-5696, RESEED["COPY_IMAGE"], "def riscv64", 20, {}),
    ZERO: (-5664, "lean/Models/Discv5ZeroRISCV64.lean", "def image", 16, {}),
}
command, demand, digest, relative_relocations, direct_target = (COMMON[n] for n in
    ("command", "demand", "digest", "relative_relocations", "direct_target"))


def word_bytes(path, field):
    block = path.read_text().split(f"def {field} : List Encoding := [", 1)[1].split("]", 1)[0]
    return b"".join(int(value, 16).to_bytes(2 if kind == "compressed" else 4, "little")
                    for kind, value in re.findall(r"\.(compressed|base) 0x([0-9a-f]{4,8})\b", block))


def action_bytes(path):
    block = path.read_text().split("def sites : List Site :=", 1)[1].split("def expand", 1)[0]
    return b"".join(int(value, 16).to_bytes(len(value) // 2, "little")
                    for value in re.findall(r"0x([0-9a-f]{4}|[0-9a-f]{8})\b", block))


def linked_aes(path, source, tools, ctr):
    raw = (source / ctr["IMAGE"]).read_text()
    model, = re.findall(r"^namespace RISCV64\n(.*?)^end RISCV64$", raw, re.M | re.S)
    instructions = ctr["recorded_instructions"](raw)
    images = ctr["linked_image"](path, "riscv64", "llvm-nm")
    base = images["ctr"][0]
    literals, = re.findall(r"^def literals : Array UInt8 := #\[\n(.*?)\n\]$", model, re.M | re.S)
    expected_literals = bytes(int(octet, 16) for octet in re.findall(r"0x([0-9a-f]{2})\b", literals))
    demand(set(images) == set(ctr["ROUTINES"]) | {"literals"}, "incomplete linked CTR graph")
    demand(images["literals"][0] == base + 0x187a and images["literals"][0] % 8 == 2
           and len(images["literals"][1]) == 30, f"{path}: invalid CTR literal region")
    for name, (address, code) in images.items():
        offset, = re.findall(rf"^def {name}Offset : Nat := (0x[0-9a-f]+|[0-9]+)$", model, re.M)
        expected = expected_literals if name == "literals" else b"".join(instructions["riscv64", name])
        demand(address == base + int(offset, 0) and code == expected,
               f"{path}: linked {name} bytes or relative address differs")
        tools["check_linked_mapping"](path, "linux", address, len(code) + (name != "literals") * 2)
    return base, {name: {"address": hex(address), "length": len(code), "sha256": digest(code)}
                  for name, (address, code) in sorted(images.items())}


def linked_callees(path, trusted, tools, riscv_calls):
    ranges = {}
    for symbol, (offset, source, field, extent, _) in CLOSURE.items():
        expected = (action_bytes(trusted / source) if symbol == ACTION
                    else RESEED["lean_bytes"](trusted / source, field))
        address, code = RESEED["RANGE"](path, ".text", symbol, len(expected), tools)
        demand(code == expected, f"{path}: linked {symbol} bytes differ")
        tools["check_linked_mapping"](path, "linux", address, extent)
        ranges[symbol] = address, code
    send = ranges[SEND][0]
    for symbol, (offset, _, _, _, calls) in CLOSURE.items():
        address, body = ranges[symbol]
        demand(address == send + offset, f"{path}: {symbol} relative address differs")
        targets = riscv_calls(body, [{"offset": index} for index in calls])
        demand(all(address + targets[at] == ranges[target][0] for at, target in calls.items()),
               f"{path}: {symbol} resolved call target differs")
    return {symbol: {"address": hex(address), "length": len(code), "sha256": digest(code)}
            for symbol, (address, code) in sorted(ranges.items())}


def verify(build, trusted, owned, tools, source, riscv_calls):
    COMMON["check_crypto_source"](source)
    directory = build / "linux-riscv64"
    obj, archive, dependency = (directory / path for path in ("discv5.o", "libasm-discv5.a", "crypto-aes.o"))
    demand(command("llvm-ar", "p", archive, "discv5.o") == obj.read_bytes()
           and sorted(command("llvm-ar", "t", archive, text=True).splitlines()) == ["discv5.o", "shell.o"],
           "RISC-V WHOAREYOU archive member differs")
    address, body = RESEED["RANGE"](obj, ".text", CALLER, ARCHIVE_EXTENT, tools)
    image = trusted / CALLER_IMAGE
    demand(body == owned == word_bytes(image, "archiveWords")
           and relative_relocations(obj, address, len(body), tools) == ARCHIVE_RELOCS,
           "RISC-V WHOAREYOU archive text or relaxed calls differ")
    undefined = command("llvm-nm", "--undefined-only", "--format=just-symbols", obj, text=True).splitlines()
    demand(undefined.count(CTR) == 1 and all(body[at:at + 8] == bytes.fromhex("97000000e7800000") for at, _, _ in CALLS),
           "RISC-V WHOAREYOU archive direct callee linkage differs")
    demand(RESEED["file_hash"](dependency) == COMMON["AES_OBJECT"], "RISC-V AES dependency bytes differ")
    result = {"profile": "linux-lp64d-user-position-independent-core-imported-call",
              "loadMapping": "pc = fixed linked executable symbol address + byte offset",
              "symbol": CALLER, "nativeSymbol": CALLER,
              "importedCall": {"archive": {"instruction": hex(address + 116), "symbol": CTR,
                                           "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"}},
              "archive": {"address": hex(address), "length": len(body), "sha256": RESEED["file_hash"](archive)},
              "dependencyObjectSHA256": COMMON["AES_OBJECT"]}
    entries = {name: RESEED["RANGE"](obj, ".text", name, 2, tools)[0] for name in (SEND, COPY)}
    result["archive"]["localBindings"] = {
        str(site): {"instruction": hex(address + at), "destination": hex(entries[symbol])}
        for at, site, symbol in CALLS if symbol != CTR}
    with FETCH["crypto_checkers"](source):
        ctr = runpy.run_path(str(source / "tests/runner/check_aes128_ctr_linked_images.py"))
        for kind, (caller, delta) in LINKED.items():
            path = directory / kind
            with path.open("rb") as stream:
                elf = stream.read(64)
            demand(elf[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", elf, 16) == (2, 243)
                   and struct.unpack_from("<I", elf, 48) == (5,), f"{path}: expected Linux RV64GC LP64D ELF")
            entry, text = RESEED["RANGE"](path, ".text", CALLER, LINKED_EXTENT, tools)
            demand(entry == caller and text == word_bytes(image, f"{kind}Words"), f"{path}: WHOAREYOU symbol bytes differ")
            tools["check_linked_mapping"](path, "linux", entry, LINKED_EXTENT + 2)
            aes, aes_graph = linked_aes(path, source, tools, ctr)
            children = linked_callees(path, trusted, tools, riscv_calls)
            expected = {COPY: entry - 8848, SEND: entry - 3152, CTR: entry + delta}
            targets = riscv_calls(text, [{"offset": offset} for _, offset, _ in CALLS])
            demand(aes == expected[CTR] and all(int(children[name]["address"], 16) == expected[name]
                   for name in (COPY, SEND)), f"{path}: WHOAREYOU symbol destinations differ")
            for _, offset, symbol in CALLS:
                demand(entry + targets[offset] == expected[symbol]
                       and direct_target(int.from_bytes(text[offset:offset + 4], "little"), entry + offset) == expected[symbol],
                       f"{path}: WHOAREYOU call does not resolve to {symbol}")
            calls = {str(site): {"instruction": hex(entry + site), "destination": hex(entry + targets[site]),
                                 "callEncoding": text[site:site + 4].hex()} for _, site, _ in CALLS}
            result["importedCall"][kind] = calls["112"]
            result[kind] = {"address": hex(entry), "length": len(text), "sha256": RESEED["file_hash"](path),
                            "entryAlignment": 4, "executableExtent": LINKED_EXTENT, "textSHA256": digest(text),
                            "aes": aes_graph, "callees": children, "calls": calls,
                            "localBindings": {k: v for k, v in calls.items() if k != "112"}}
    check_receipt(TARGET, result)
    return {TARGET: result}


def check_receipt(target, record):
    archive = record["archive"]
    demand(target == TARGET and archive["length"] == ARCHIVE_EXTENT
           and record["dependencyObjectSHA256"] == COMMON["AES_OBJECT"]
           and record["importedCall"]["archive"] == {
               "instruction": hex(int(archive["address"], 16) + 116), "symbol": CTR,
               "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"}, "incorrect WHOAREYOU archive binding")
    for kind, (base, delta) in LINKED.items():
        info = record[kind]
        demand((info["address"], info["length"], info["executableExtent"], info["entryAlignment"]) ==
               (hex(base), LINKED_EXTENT, LINKED_EXTENT, 4), f"{kind}: incorrect WHOAREYOU extent")
        aes, children = info["aes"], info["callees"]
        demand(set(aes) == {"ctr", "expand", "ctrXor", "encrypt4", "bitslice", "sbox", "mix", "literals"}
               and aes["ctr"]["address"] == hex(base + delta)
               and aes["literals"]["address"] == hex(base + delta + 0x187a)
               and (base + delta + 0x187a) % 8 == 2 and aes["literals"]["length"] == 30
               and set(children) == set(CLOSURE)
               and all(children[name]["address"] == hex(base - 3152 + layout[0])
                       for name, layout in CLOSURE.items())
               and all(row["length"] > 0 and re.fullmatch("[0-9a-f]{64}", row["sha256"])
                       for row in (*aes.values(), *children.values())), f"{kind}: incomplete linked ranges")
        demand(set(info["calls"]) == {str(site) for _, site, _ in CALLS}
               and record["importedCall"][kind] == info["calls"]["112"], f"{kind}: incomplete call sites")
        for _, site, symbol in CALLS:
            link = info["calls"][str(site)]
            dest = base + delta if symbol == CTR else int(children[symbol]["address"], 16)
            word = link["callEncoding"]
            demand(re.fullmatch("[0-9a-f]{8}", word) and link["instruction"] == hex(base + site)
                   and link["destination"] == hex(dest)
                   and direct_target(int.from_bytes(bytes.fromhex(word), "little"), base + site) == dest,
                   f"{kind}: incorrect WHOAREYOU call at {site}")


def lean_bindings(record):
    check_receipt(TARGET, record)
    root = "Discv5.SendWhoareyou.RISCV64"
    examples = []
    names = ("copyHeader", "ctr", "copyIV", "copyMasked", "sendPacket")
    for kind, (base, _) in LINKED.items():
        for (_, site, _), name in zip(CALLS, names, strict=True):
            link = record[kind]["calls"][str(site)]
            encoding = int.from_bytes(bytes.fromhex(link["callEncoding"]), "little")
            dest = int(link["destination"], 16)
            examples.extend((
                f"example : {root}.Callee.site .{name} = {site} := by decide +kernel",
                f"example : {root}.Callee.target .{kind} {base:#x} .{name} = {dest:#x} := by decide +kernel",
                f"example : Discv5.LoadBE.RISCV64.encodingAt {root}.{kind}Bytes {site} = "
                f"some (.base {encoding:#x}) := by decide +kernel",
            ))
    return examples
