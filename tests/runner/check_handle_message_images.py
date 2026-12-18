"""Bind the message dispatcher, including the imported RLP decoder."""

from hashlib import sha256
from pathlib import Path
import runpy
import subprocess

PACKET = runpy.run_path(str(Path(__file__).with_name("check_packet_encode_images.py")))
Text, demand, TOOLS = (PACKET[k] for k in ("Text", "demand", "TOOLS"))
NAME = "discv5_handle_message"
DECODER = "rlp_decode"
EXTENTS = {"arm64": 356, "x86_64": 300, "riscv64": 314}
LENGTHS = {"arm64": 1320, "x86_64": 1394, "riscv64": 462}
SITES = {
    "arm64": (108, 132, 176, 244, 260, 276, 292, 308, 324),
    "x86_64": (92, 114, 154, 214, 228, 241, 254, 267, 280),
    "riscv64": (104, 128, 164, 220, 232, 244, 256, 268, 280),
}
CALLEES = ("discv5_copy", DECODER, "discv5_msg_field", "discv5_copy", "discv5_on_ping",
           "discv5_on_pong", "discv5_on_findnode", "discv5_on_nodes", "discv5_on_talkreq")


def local_calls(isa):
    return [{"function": name, "offset": site}
            for site, name in zip(SITES[isa], CALLEES, strict=True) if name != DECODER]


def specification(isa, enr):
    # The same supplier, baseline and text are also checked by the ENR call.
    leaf, = (item for item in enr["calls"] if item["symbol"] == DECODER)
    return {"abi": enr["abi"], "calls": [
        {**leaf, "offset": SITES[isa][1], "module": f"ImportedProofs.Discv5HandleMessage.{isa.upper()}ParserStep",
         "theorem": f"Discv5.HandleMessage.{isa.upper()}.Station.decode"}]}


def archive_site(isa, site):
    return site + (4 * SITES[isa].index(site) if isa == "riscv64" else 0)


def native(system):
    return "_rlp_decode" if system == "macos" else DECODER


def call_size(isa):
    return 5 if isa == "x86_64" else 4


def imports_at(system, isa):
    return {site: native(system) if name == DECODER else name
            for site, name in zip(SITES[isa], CALLEES, strict=True)}


def relocation(system, isa):
    if isa == "riscv64":
        return "R_RISCV_CALL_PLT+R_RISCV_RELAX"
    return PACKET["ARM" if isa == "arm64" else "X86"]["RELOCATIONS"][system]


def archive_binding(directory, system, isa, expected, decode):
    archive, obj = directory / "libasm-discv5.a", directory / "discv5.o"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    demand(members.count(obj.name) == 1 and
           subprocess.check_output(["llvm-ar", "p", archive, obj.name]) == obj.read_bytes(),
           f"{archive}: missing or mismatched core member")
    undefined = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj],
                                        text=True).splitlines()
    demand(undefined.count(native(system)) == 1, f"{obj}: missing RLP decoder import")
    image = Text(obj, system)
    entry = image.address(NAME)
    calls = imports_at(system, isa)
    rv = isa == "riscv64"
    width = len(expected) + (4 * len(calls) if rv else 0)
    raw = image.read(entry, width)
    relocs = TOOLS["text_relocations"](obj, image.section)
    bindings = {}
    if rv:
        normalized, _, _ = TOOLS["normalize_riscv_calls"](
            obj, image.data, image.base, entry, expected, image.symbols, relocs, calls, {},
            external=(DECODER,))
        demand(normalized == expected, f"{obj}: dispatcher relaxation differs from model")
    else:
        required = []
        rebuilt = bytearray(expected)
        intel = isa == "x86_64"
        size = call_size(isa)
        placeholder = PACKET["X86" if intel else "ARM"]["PLACEHOLDER"]
        for site, name in calls.items():
            if name == native(system) or system == "windows" or (system == "macos" and intel):
                operand = name + "-0x4" if intel and system == "linux" else name
                required.append((entry + site + int(intel), relocation(system, isa), operand))
                rebuilt[site:site + size] = placeholder
        actual = [(pc, typ, target) for pc, typ, target in relocs
                  if pc < entry + width and pc + TOOLS["relocation_width"](typ, target) > entry]
        demand(sorted(actual) == sorted(required) and rebuilt == raw,
               f"{obj}: unexpected bytes or relocations in {NAME}: {actual}")
    targets = decode(expected, [{"offset": site} for site in calls])
    for site, name in calls.items():
        if name == native(system):
            continue
        dest = image.address(name)
        if not rv:
            demand(entry + targets[site] == dest, f"{obj}: wrong target at {site}")
        bindings[str(site)] = {"instruction": hex(entry + archive_site(isa, site)), "destination": hex(dest)}
    site = archive_site(isa, SITES[isa][1])
    return {"address": hex(entry), "length": width, "sha256": PACKET["file_hash"](archive),
            "objectSHA256": PACKET["file_hash"](obj), "bytes": raw.hex(), "localBindings": bindings,
            "localRelocations": [{"offset": pc - entry, "type": typ, "symbol": name}
                                 for pc, typ, name in relocs if entry <= pc < entry + width]}, {
                "instruction": hex(entry + site), "type": relocation(system, isa),
                "symbol": native(system), "encoding": raw[site:site + (8 if rv else call_size(isa))].hex()}


def linked(path, system, isa, expected, decode, spec):
    image = Text(path, system)
    start = image.address(NAME)
    code = image.read(start, len(expected))
    calls = imports_at(system, isa)
    targets = decode(code, [{"offset": site} for site in calls])
    if isa == "x86_64":
        TOOLS["check_x86_calls"](path, start, code, calls)
    else:
        demand(start % 4 == 0, f"{path}: misaligned dispatcher")
    edges = {}
    for site, name in calls.items():
        demand(start + targets[site] == image.address(name), f"{path}: wrong {name} call at {site}")
        edges[str(site)] = {"instruction": hex(start + site), "destination": hex(image.address(name))}
    site = SITES[isa][1]
    size = call_size(isa)
    demand(code[:site] == expected[:site] and code[site + size:] == expected[site + size:],
           f"{path}: dispatcher bytes differ outside decoder displacement")
    parser = image.address(native(system))
    rlp = image.read(parser, LENGTHS[isa])
    digest = sha256(rlp).hexdigest()
    demand(digest == spec["calls"][0]["textSHA256"], f"{path}: RLP decoder image differs")
    for pc, count in ((start, len(code)), (parser, len(rlp))):
        TOOLS["check_linked_mapping"](path, system, pc, count)
    edge = edges.pop(str(site))
    return {"address": hex(start), "length": len(code), "sha256": PACKET["file_hash"](path),
            "bytes": code.hex(), "rlpImage": rlp.hex(), "localBindings": edges}, {
                **edge, "encoding": code[site:site + size].hex(), "length": len(rlp), "textSHA256": digest}


def check(build, isa, systems, expected, decode, spec):
    site = SITES[isa][1]
    blank = {"arm64": "00000094", "x86_64": "e800000000", "riscv64": "ef000000"}[isa]
    demand(len(expected) == EXTENTS[isa] and expected[site:site + call_size(isa)].hex() == blank,
           "unexpected dispatcher template")
    artifacts = {}
    for system in systems:
        target = f"{system}-{isa}"
        directory = build / target
        archive, fixup = archive_binding(directory, system, isa, expected, decode)
        evidence = {"archive": fixup, "textSHA256": spec["calls"][0]["textSHA256"]}
        record = {"profile": PACKET["profile"](system, isa),
                  "loadMapping": "linked virtual addresses plus a single executable loader slide",
                  "symbol": NAME, "nativeSymbol": NAME, "archive": archive,
                  "importedCalls": {DECODER: evidence}}
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if system == "windows" else ""))
            record[kind], evidence[kind] = linked(path, system, isa, expected, decode, spec)
        check_receipt(target, record, spec)
        artifacts[target] = record
    return artifacts


def check_receipt(target, record, spec):
    system, isa = target.split("-", 1)
    imports = record["importedCalls"]
    demand(set(imports) == {DECODER} and record["symbol"] == NAME and record["nativeSymbol"] == NAME,
           f"{target}: wrong dispatcher or imports")
    evidence = imports[DECODER]
    site = SITES[isa][1]
    digest = spec["calls"][0]["textSHA256"]
    demand(evidence["textSHA256"] == digest, f"{target}: wrong decoder digest")
    for kind in ("archive", "node", "runner"):
        row = record[kind]
        edge = evidence[kind]
        archive = kind == "archive"
        rv_object = archive and isa == "riscv64"
        width = EXTENTS[isa] + (4 * len(CALLEES) if rv_object else 0)
        code = bytes.fromhex(row["bytes"])
        start = int(row["address"], 16)
        off = archive_site(isa, site) if archive else site
        encoded = code[off:off + (8 if rv_object else call_size(isa))]
        demand(len(code) == row["length"] == width and edge["instruction"] == hex(start + off) and
               encoded.hex() == edge["encoding"], f"{target}/{kind}: incomplete dispatcher image")
        local = {int(k): v for k, v in row["localBindings"].items()}
        demand(set(local) == set(SITES[isa]) - {site}, f"{target}/{kind}: incomplete local edges")
        for k, data in local.items():
            pc = start + (archive_site(isa, k) if archive else k)
            demand(data["instruction"] == hex(pc), f"{target}/{kind}: incorrect call PC")
            if not archive:
                dest = PACKET["branch_destination"](isa, pc, code[k:k + call_size(isa)])
                demand(data["destination"] == hex(dest), f"{target}/{kind}: incorrect direct call")
        if archive:
            demand(edge["symbol"] == native(system) and edge["type"] == relocation(system, isa),
                   f"{target}: wrong decoder relocation")
            blank = {"arm64": "00000094", "x86_64": "e800000000", "riscv64": "97000000e7800000"}
            demand(encoded.hex() == blank[isa], f"{target}: unexpected decoder addend")
            loc = off + int(isa == "x86_64")
            operand = native(system) + ("-0x4" if system == "linux" and isa == "x86_64" else "")
            required = [(edge["type"], operand)] if not rv_object else [
                ("R_RISCV_CALL_PLT", operand), ("R_RISCV_RELAX", "*ABS*")]
            found = [(r["type"], r["symbol"]) for r in row["localRelocations"] if r["offset"] == loc]
            demand(sorted(found) == sorted(required), f"{target}: incomplete decoder relocations")
            continue
        dest = PACKET["branch_destination"](isa, start + site, encoded)
        rlp = bytes.fromhex(row["rlpImage"])
        demand(edge["destination"] == hex(dest) and len(rlp) == edge["length"] == LENGTHS[isa] and
               sha256(rlp).hexdigest() == edge["textSHA256"] == digest,
               f"{target}/{kind}: wrong decoder target or image")


def lean_bindings(isa, record):
    ns = "Discv5.HandleMessage." + isa.upper()
    site = SITES[isa][1]
    for kind in ("node", "runner"):
        row = record[kind]
        start = int(row["address"], 16)
        edge = record["importedCalls"][DECODER][kind]
        parser = int(edge["destination"], 16)
        code, rlp = bytes.fromhex(row["bytes"]), bytes.fromhex(row["rlpImage"])
        encoded = bytes.fromhex(edge["encoding"])
        if isa == "arm64":
            word = int.from_bytes(encoded, "little")
            yield f"example : Arm64.decode {word}#32 = some (.bl ({parser}#64 - {start+site}#64)) := by decide +kernel"
            words = [int.from_bytes(rlp[i:i+4], "little") for i in range(0, len(rlp), 4)]
            yield f"example : Rlp.ARM64.imageWords = #{words} := by decide +kernel"
        elif isa == "x86_64":
            rel = int.from_bytes(encoded[1:], "little")
            yield f"example : {start+site+5}#64 + ({rel}#32).signExtend 64 = {parser}#64 := by decide +kernel"
            yield f"example : Rlp.X86_64.image = #{list(rlp)} := by rfl"
        else:
            yield f"example : {ns}.imageBytes .{kind} = {list(code)} := by decide +kernel"
            yield (f"example : {start+site}#64 + ({ns}.decoderDelta .{kind}).signExtend 64 = "
                   f"{parser}#64 := by decide +kernel")
            yield f"example : Rlp.RISCV64.decodeInstructions.flatMap Array.toList = {list(rlp)} := by rfl"
