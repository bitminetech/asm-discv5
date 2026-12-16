"""Check PacketEncode's image, direct transfers and protocol literal against Lean exports."""

from pathlib import Path
import runpy
import subprocess

ARM = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_arm64_images.py")))
X86 = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_x86_images.py")))
TOOLS = ARM["TOOLS"]
Text = ARM["Text"]
demand = X86["demand"]
CALLER = "discv5_packet_encode"
COPY = "discv5_copy"
STORE = "discv5_store_be"
CTR = "crypto_aes128_ctr"
GCM = "crypto_aes128_gcm_ae"
CALLEES = (COPY,) * 8 + (STORE, COPY, CTR, COPY, COPY, GCM, COPY)
SITES = {
    "arm64": (188, 200, 232, 268, 304, 316, 336, 352, 364, 444, 464, 492, 504, 564, 584),
    "x86_64": (187, 207, 236, 285, 316, 336, 366, 382, 399, 521, 544, 581, 609, 684, 713),
    "riscv64": (140, 154, 180, 216, 252, 264, 278, 290, 298, 376, 388, 410, 420, 470, 488),
}
PROTOCOL = {"arm64": (192, 624), "x86_64": (195, 752), "riscv64": (144, 536)}
EXTENTS = {"arm64": 624, "x86_64": 745, "riscv64": 534}
RV_ADDRESS = {"runner": (0x46010, 0x4a770, 0x4a830), "node": (0x41dd0, 0x469d0, 0x46a90)}


def native(system, name):
    return "_" + name if system == "macos" and name in (CALLER, CTR, GCM) else name


def archive_members(directory, system):
    obj = directory / "discv5.o"
    dep = directory / "crypto-aes.o"
    archive = directory / "libasm-discv5.a"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    demand(sorted(members) == ["discv5.o", "shell.o"], f"{archive}: unexpected archive members")
    demand(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) == obj.read_bytes(),
           f"{archive}: wrong object member")
    undefined = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj],
                                        text=True).splitlines()
    demand(not subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", dep]),
           f"{dep}: unexpected unresolved imports")
    aes = Text(dep, system)
    for symbol in (CTR, GCM):
        label = native(system, symbol)
        demand(undefined.count(label) == 1, f"{obj}: missing imported symbol {label}")
        aes.address(label)
    return Text(obj, system), aes


def fixed_width_call_fields(image, isa, start, body, template, targets, archive):
    system = image.os_name
    profile = ARM if isa == "arm64" else X86
    field_offset = int(isa == "x86_64")
    replacement = profile["PLACEHOLDER"]
    calls = dict(zip(SITES[isa], CALLEES, strict=True))
    required = []
    edges = {}
    result = bytearray(body)
    for site, name in calls.items():
        label = native(system, name)
        if archive and (name in (CTR, GCM) or system == "windows" or
                        (system == "macos" and isa == "x86_64")):
            operand = label + "-0x4" if system == "linux" and isa == "x86_64" else label
            required.append((start + site + field_offset, profile["RELOCATIONS"][system], operand))
            demand(body[site:site + len(replacement)] == replacement,
                   f"{image.path}: unexpected addend at {site}")
            edges[site] = {"symbol": label, "relocation": required[-1][1]}
        else:
            actual = start + targets[site]
            demand(actual == image.address(label), f"{image.path}: call at {site} misses {name}")
            edges[site] = {"symbol": label, "destination": hex(actual)}
        result[site:site + len(replacement)] = replacement
    if archive:
        found = [(loc, kind, target) for loc, kind, target in TOOLS["text_relocations"](image.path, image.section)
                 if start - 15 <= loc < start + len(body) and
                 loc + TOOLS["relocation_width"](kind, target) > start]
        demand(sorted(found) == sorted(required), f"{image.path}: unexpected call relocations {found}")
    demand(result == template, f"{image.path}: instruction bytes differ from Lean")
    return edges


def literal(image, addr, expected, archive):
    demand(expected == b"discv5" and image.read(addr, 6) == expected, f"{image.path}: wrong protocol bytes")
    if archive:
        for loc, kind, target in TOOLS["text_relocations"](image.path, image.section):
            if addr - 15 <= loc < addr + 6:
                demand(loc + TOOLS["relocation_width"](kind, target) <= addr,
                       f"{image.path}: relocation intersects protocol bytes")
    else:
        TOOLS["check_linked_mapping"](image.path, image.os_name, addr, 6)


def bind_riscv(obj, aes, linked, code, kind, targets, exported):
    calls = dict(zip(SITES["riscv64"], CALLEES, strict=True))
    entry, ctr, gcm = RV_ADDRESS[kind]
    expected = {COPY: entry - 0xc90, STORE: entry - 0xbd0, CTR: ctr, GCM: gcm}
    demand(linked.address(CALLER) == entry, f"{linked.path}: unexpected PacketEncode entry")
    demand(code == exported[kind], f"{linked.path}: wrong relaxed image")
    for site, name in calls.items():
        demand(entry + targets[site] == linked.address(name) == expected[name],
               f"{linked.path}: wrong call to {name} at {site}")
    symbols = obj.symbols + "\n" + "\n".join(
        line for line in aes.symbols.splitlines() if line.split() and line.split()[-1] in (GCM, CTR))
    start = obj.address(CALLER)
    site, offset = PROTOCOL["riscv64"]
    binding = {"name": "protocol", "site": site, "offset": offset, "bytes": exported["protocol"]}
    normalized, _, literals = TOOLS["normalize_riscv_calls"](
        obj.path, obj.data, obj.base, start, code, symbols, TOOLS["text_relocations"](obj.path, obj.section),
        calls, [binding])
    demand(normalized == code and literals == {"protocol": start + 0x258},
           f"{obj.path}: incorrect relaxation or literal target")
    literal(obj, start + 0x258, exported["protocol"], True)
    return {site: {"symbol": name, "destination": hex(expected[name])} for site, name in calls.items()}


AES_NAMES = {
    "ctr": CTR, "gcm": GCM, "expand": "crypto_aes128_expand",
    "encrypt4": "crypto_aes128_encrypt4", "ctrXor": "crypto_aes128_ctr_xor",
    "bitslice": "crypto_aes128_bitslice", "sbox": "crypto_aes128_sbox",
    "mix": "crypto_aes128_mix", "ghash": "crypto_aes128_ghash",
}


def aes_regions(image, isa, exports):
    """Both wrappers share one linked key schedule and encryption primitive."""
    start = image.address(native(image.os_name, CTR))
    demand(set(exports) == set(AES_NAMES) | {"literals"}, f"{image.path}: incomplete AES exports")
    regions = []
    for name, (delta, body) in exports.items():
        addr = start + delta
        if name != "literals":
            symbol = native(image.os_name, AES_NAMES[name])
            demand(addr == image.address(symbol), f"{image.path}: misplaced {symbol}")
        demand(body and image.read(addr, len(body)) == body, f"{image.path}: wrong AES {name} bytes")
        # The RISC-V supplier contracts require two extra bytes of fetch space.
        window = 2 if isa == "riscv64" and name != "literals" else 0
        TOOLS["check_linked_mapping"](image.path, image.os_name, addr, len(body) + window)
        regions.append((addr, len(body)))
    return regions


def check_images(isa, obj, aes, artifacts, exported, aes_exports, decode_calls):
    system = obj.os_name
    site, offset = PROTOCOL[isa]
    result = {}
    for kind, image in artifacts.items():
        archive = kind == "archive"
        start = image.address(native(system, CALLER))
        code = image.read(start, EXTENTS[isa])
        targets = decode_calls(code, [{"offset": at} for at in SITES[isa]])
        if isa == "riscv64":
            edges = bind_riscv(obj, aes, image, code, kind, targets, exported)
        else:
            edges = fixed_width_call_fields(image, isa, start, code, exported["normalized"], targets, archive)
        demand(TOOLS["data_offset"](isa, code, site) == offset, f"{image.path}: protocol offset differs")
        literal(image, start + offset, exported["protocol"], archive)
        regions = [(start, len(code) + (2 if isa == "riscv64" else 0)), (start + offset, 6)]
        for name, expected in ((COPY, exported["copy"]), (STORE, exported["store"])):
            addr = image.address(name)
            demand(image.read(addr, len(expected)) == expected, f"{image.path}: wrong {name} image")
            regions.append((addr, len(expected)))
        if not archive:
            for addr, size in regions:
                TOOLS["check_linked_mapping"](image.path, system, addr, size)
            regions.extend(aes_regions(image, isa, aes_exports))
        regions.sort()
        demand(all(a + n <= b for (a, n), (b, _) in zip(regions, regions[1:])),
               f"{image.path}: overlapping code or data")
        result[kind] = {"address": hex(start), "protocol": hex(start + offset), "calls": edges}
    return result


def verify_target(directory, exported, aes_exports, decode_calls):
    system, isa = directory.name.split("-")
    obj, aes = archive_members(directory, system)
    artifacts = {} if isa == "riscv64" else {"archive": obj}
    for kind in ("runner", "node"):
        binary = directory / (kind + (".exe" if system == "windows" else ""))
        artifacts[kind] = Text(binary, system)
    return check_images(isa, obj, aes, artifacts, exported, aes_exports, decode_calls)
