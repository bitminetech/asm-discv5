"""Bind PacketDecode to the unrelaxed object and both Linux RV64GC ELF images."""

from pathlib import Path
import re
import runpy
import struct

RV = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_riscv64_images.py")))
COMMON, RESEED, FETCH = (RV[key] for key in ("COMMON", "RESEED", "FETCH"))
command, demand, digest = (RV[key] for key in ("command", "demand", "digest"))
TARGET = "linux-riscv64"
CALLER, COPY, LOAD, CTR = "discv5_packet_decode", "discv5_copy", "discv5_load_be", "crypto_aes128_ctr"
LINKED = {"runner": (0x45d20, 0x4a770), "node": (0x41ae0, 0x469d0)}
LINKED_EXTENT, ARCHIVE_EXTENT = 574, 626
SITES = (68, 138, 150, 232, 314, 324, 374, 400, 410, 484, 500, 516, 532)
CALLS = tuple((site + 4 * index, site, CTR if site == 150 else LOAD if site == 410 else COPY)
              for index, site in enumerate(SITES))
LOCAL_CALLS = [{"function": name, "offset": site} for _, site, name in CALLS if name != CTR]
ROOT = "Discv5.PacketDecode.RISCV64"
LOCAL_DATA = [{"name": "protocol", "site": 158, "view": ROOT + ".protocolImage"}]
PROTOCOL = {"name": "protocol", "site": 158, "offset": 0x508, "bytes": b"discv5"}
CTR_PACKET_RISCV64 = dict(RV["CTR_RISCV64"], theorem=ROOT + ".ctr_wrapper_success_linux",
                          offset=150, referenceTheorem="Discv5.PacketDecode.reference_matches_packet")


def literal(path, tools, address):
    base, text = tools["text_bytes"](path, ".text")
    pos = address - base
    demand(0 <= pos and text[pos:pos + 6] == PROTOCOL["bytes"], f"{path}: wrong protocol literal")
    demand(not RV["relative_relocations"](path, address, 6, tools), f"{path}: relocated protocol literal")
    return hex(address)


def verify(build, owned, tools, source, riscv_calls, copy, load, protocol):
    COMMON["check_crypto_source"](source)
    directory = build / TARGET
    obj, archive, dependency = (directory / path for path in ("discv5.o", "libasm-discv5.a", "crypto-aes.o"))
    demand(command("llvm-ar", "p", archive, "discv5.o") == obj.read_bytes()
           and sorted(command("llvm-ar", "t", archive, text=True).splitlines()) == ["discv5.o", "shell.o"],
           "RISC-V PacketDecode archive member differs")
    address, body = RESEED["RANGE"](obj, ".text", CALLER, ARCHIVE_EXTENT, tools)
    demand(body == owned and protocol == PROTOCOL, "RISC-V PacketDecode exported image differs")
    demand(RESEED["file_hash"](dependency) == COMMON["AES_OBJECT"], "RISC-V AES dependency bytes differ")
    undefined = command("llvm-nm", "--undefined-only", "--format=just-symbols", obj, text=True).splitlines()
    demand(undefined.count(CTR) == 1, "RISC-V PacketDecode must import AES-CTR")
    symbols = command("llvm-nm", "--defined-only", obj, text=True)
    dep_symbols = command("llvm-nm", "--defined-only", dependency, text=True)
    # Resolve the external symbol only against the checked AES object. The
    # linked addresses are checked independently in both consumers below.
    ctr_symbol, = re.findall(rf"^[0-9a-f]+ T {CTR}$", dep_symbols, re.M)
    symbols += "\n" + ctr_symbol + "\n"
    text_base, text = tools["text_bytes"](obj, ".text")
    relocations = tools["text_relocations"](obj, ".text")
    local = {COPY: copy, LOAD: load}
    entries = {name: RESEED["RANGE"](obj, ".text", name, len(code), tools)[0] for name, code in local.items()}
    result = {"profile": "linux-lp64d-user-position-independent-core-imported-call",
              "loadMapping": "pc = fixed linked executable symbol address + byte offset",
              "symbol": CALLER, "nativeSymbol": CALLER,
              "importedCall": {"archive": {"instruction": hex(address + 158), "symbol": CTR,
                                           "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"}},
              "archive": {"address": hex(address), "length": len(body), "sha256": RESEED["file_hash"](archive),
                          "protocolAddress": literal(obj, tools, address + 0x592),
                          "localBindings": {str(site): {"instruction": hex(address + raw),
                                                        "destination": hex(entries[name])}
                                            for raw, site, name in CALLS if name != CTR}},
              "dependencyObjectSHA256": COMMON["AES_OBJECT"]}
    sites = {site: target for _, site, target in CALLS}
    with FETCH["crypto_checkers"](source):
        ctr = runpy.run_path(str(source / "tests/runner/check_aes128_ctr_linked_images.py"))
        for kind, (entry, aes_addr) in LINKED.items():
            path = directory / kind
            with path.open("rb") as stream:
                elf = stream.read(64)
            demand(elf[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", elf, 16) == (2, 243)
                   and struct.unpack_from("<I", elf, 48) == (5,), f"{path}: expected Linux RV64GC LP64D ELF")
            pc, code = RESEED["RANGE"](path, ".text", CALLER, LINKED_EXTENT, tools)
            demand(pc == entry, f"{path}: PacketDecode address differs")
            normalized, _, literals = tools["normalize_riscv_calls"](
                obj, text, text_base, address, code, symbols, relocations, sites, [protocol])
            demand(normalized == code and literals == {"protocol": address + 0x592},
                   f"{path}: archive relaxation or protocol reference differs")
            tools["check_linked_mapping"](path, "linux", pc, LINKED_EXTENT + 2)
            tools["check_linked_mapping"](path, "linux", pc + 0x508, 6)
            demand(tools["data_offset"]("riscv64", code, 158) == 0x508, f"{path}: wrong protocol address")
            aes, aes_graph = RV["linked_aes"](path, source, tools, ctr)
            demand(aes == aes_addr, f"{path}: wrong AES-CTR entry")
            expected = {COPY: entry - 0x9a0, LOAD: entry - 0x900, CTR: aes}
            children = {}
            for name, image in local.items():
                start, actual = RESEED["RANGE"](path, ".text", name, len(image), tools)
                demand(start == expected[name] and actual == image, f"{path}: {name} range differs")
                tools["check_linked_mapping"](path, "linux", start, len(actual))
                children[name] = {"address": hex(start), "length": len(actual), "sha256": digest(actual)}
            targets = riscv_calls(code, [{"offset": site} for site in sites])
            demand(all(pc + targets[site] == expected[name] for site, name in sites.items()),
                   f"{path}: wrong PacketDecode linked call")
            calls = {str(site): {"instruction": hex(pc + site), "destination": hex(pc + targets[site]),
                                 "callEncoding": code[site:site + 4].hex()} for site in sites}
            result["importedCall"][kind] = calls["150"]
            result[kind] = {"address": hex(pc), "length": len(code), "sha256": RESEED["file_hash"](path),
                            "entryAlignment": 4, "executableExtent": LINKED_EXTENT, "textSHA256": digest(code),
                            "protocolAddress": literal(path, tools, pc + 0x508), "code": code.hex(),
                            "aes": aes_graph, "callees": children, "calls": calls,
                            "localBindings": {k: v for k, v in calls.items() if k != "150"}}
    check_receipt(TARGET, result)
    return {TARGET: result}


def check_receipt(target, record):
    obj = record["archive"]
    origin = int(obj["address"], 16)
    demand(target == TARGET and obj["length"] == ARCHIVE_EXTENT and obj["protocolAddress"] == hex(origin + 0x592)
           and record["dependencyObjectSHA256"] == COMMON["AES_OBJECT"]
           and record["importedCall"]["archive"] == {
               "instruction": hex(origin + 158), "symbol": CTR, "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX"},
           "incorrect PacketDecode archive binding")
    demand(set(obj["localBindings"]) == {str(s) for _, s, name in CALLS if name != CTR}
           and all(obj["localBindings"][str(s)]["instruction"] == hex(origin + raw)
                   for raw, s, name in CALLS if name != CTR), "incorrect archive call sites")
    for kind, (pc, ctr) in LINKED.items():
        info = record[kind]
        code = bytes.fromhex(info["code"])
        demand((info["address"], info["length"], info["executableExtent"], info["entryAlignment"]) ==
               (hex(pc), LINKED_EXTENT, LINKED_EXTENT, 4) and len(code) == LINKED_EXTENT
               and info["textSHA256"] == digest(code) and info["protocolAddress"] == hex(pc + 0x508),
               f"{kind}: incorrect PacketDecode text")
        aes, children = info["aes"], info["callees"]
        dest = {COPY: pc - 0x9a0, LOAD: pc - 0x900, CTR: ctr}
        demand(set(aes) == {"ctr", "expand", "ctrXor", "encrypt4", "bitslice", "sbox", "mix", "literals"}
               and aes["ctr"]["address"] == hex(ctr) and set(children) == {COPY, LOAD}
               and all(children[name]["address"] == hex(dest[name]) for name in children)
               and all(row["length"] > 0 and re.fullmatch("[0-9a-f]{64}", row["sha256"])
                       for row in (*aes.values(), *children.values())), f"{kind}: incomplete callee ranges")
        demand(set(info["calls"]) == set(map(str, SITES)) and record["importedCall"][kind] == info["calls"]["150"]
               and info["localBindings"] == {k: v for k, v in info["calls"].items() if k != "150"},
               f"{kind}: incomplete PacketDecode calls")
        for _, site, symbol in CALLS:
            word = code[site:site + 4]
            demand(info["calls"][str(site)] == {"instruction": hex(pc + site), "destination": hex(dest[symbol]),
                                                "callEncoding": word.hex()}
                   and RV["direct_target"](int.from_bytes(word, "little"), pc + site) == dest[symbol],
                   f"{kind}: incorrect PacketDecode call at {site}")


def lean_bindings(record):
    check_receipt(TARGET, record)
    examples = ["set_option maxRecDepth 30000", "set_option maxHeartbeats 5000000"]
    for kind, (pc, _) in LINKED.items():
        info = record[kind]
        octets = ", ".join(str(x) for x in bytes.fromhex(info["code"]))
        examples.extend((
            f"example : {ROOT}.linkedAddress .{kind} = {pc:#x} := by decide +kernel",
            f"example : {ROOT}.image .{kind} = [{octets}] := by decide +kernel",
            f"example : {ROOT}.literalAddress .{kind} = {info['protocolAddress']} := by decide +kernel",
            f"example : {ROOT}.externalCallSites = {list(SITES)} := by decide +kernel",
        ))
        for _, site, _ in CALLS:
            address = info["calls"][str(site)]["destination"]
            examples.append(f"example : {ROOT}.callDestination .{kind} {site} = {address} := by decide +kernel")
    return examples
