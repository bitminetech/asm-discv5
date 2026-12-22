"""Check PacketEncode's image, direct transfers and protocol literal against Lean exports."""

import hashlib
from pathlib import Path
import re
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
RV_ADDRESS = {"runner": (0x45ff0, 0x4a770, 0x4a830), "node": (0x41db0, 0x469d0, 0x46a90)}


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


RV = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_riscv64_images.py")))
PROVIDERS = {"arm64": ARM, "x86_64": X86, "riscv64": RV}
ABIS = {"arm64": "aapcs64", "x86_64": "sysv-amd64", "riscv64": "lp64d-linux-user"}
CTR_SUFFIX = {"arm64": "ARM64", "x86_64": "X86", "riscv64": "RISCV64"}
GCM_SUFFIX = {"arm64": "ARM", "x86_64": "X86", "riscv64": "RISCV"}
LOCAL_CALLS = {
    isa: [{"function": name, "offset": site} for site, name in zip(sites, CALLEES, strict=True)
          if name in (COPY, STORE)] for isa, sites in SITES.items()
}


def specification(isa):
    arch = isa.upper()
    imports = []
    for symbol, module, root, operation, trace, reference in (
            (CTR, f"Proofs.AES128CTR.{CTR_SUFFIX[isa]}WrapperBaseline",
             f"Crypto.AES128CTR.{arch}.aes128_ctr", "mask", "MaskTrace", "masked"),
            (GCM, f"Proofs.AES128GCMAE.{GCM_SUFFIX[isa]}Equal",
             f"Crypto.AES128GCMAE.{arch}", "seal", "SealTrace", "sealed_agrees")):
        scope = f"Discv5.PacketEncode.{arch}" if isa != "riscv64" else "Discv5.PacketSeal.RISCV64"
        leaf = {"repository": "asm-crypto", "revision": ARM["AES_PROOF_PIN"],
                "module": module, "theorem": f"{root}.equal", "requirements": f"{root}.requirements",
                "symbol": symbol, "abi": ABIS[isa], "offset": SITES[isa][CALLEES.index(symbol)],
                "referenceTheorem": f"Discv5.PacketEncode.{reference}",
                "publicTheorem": f"{scope}.{trace}.public_events"}
        if isa == "riscv64":
            leaf["checkedRoot"] = leaf["theorem"]
            leaf["theorem"] = f"{scope}.call_{operation}_linux"
        imports.append(leaf)
    return {"imports": imports}


SPEC = {isa: specification(isa) for isa in SITES}


def data_binding(isa):
    return [{"name": "protocol", "site": PROTOCOL[isa][0],
             "view": f"Discv5.PacketEncode.{isa.upper()}.protocolImage"}]


def export_source(isa):
    """Read all nine routines and the shared constants from the supplier's Lean models."""
    arch = isa.upper()
    node = ('  emit "node" 0 [Discv5.PacketEncode.RISCV64.nodeImage.toArray]'
            if isa == "riscv64" else "")
    return f"""import Requirements.Discv5PacketEncode{arch}
import Models.AES128CTRImage
import Models.AES128GCMAEImage
import Models.AES128GHASHImage
open Crypto.AES128CTR.{arch}

private def emit (name : String) (offset : Nat) (rows : List (Array UInt8)) : IO Unit :=
  IO.println (name ++ " " ++ toString offset ++ " " ++
    String.intercalate " " ((rows.flatMap Array.toList).map (fun b => toString b.toNat)))

def main : IO Unit := do
  emit "ctr" ctrOffset ctrInstructions
  emit "expand" expandOffset expandInstructions
  emit "ctrXor" ctrXorOffset ctrXorInstructions
  emit "encrypt4" encrypt4Offset encrypt4Instructions
  emit "bitslice" bitsliceOffset bitsliceInstructions
  emit "sbox" sboxOffset sboxInstructions
  emit "mix" mixOffset mixInstructions
  emit "literals" literalsOffset [literals]
  let delta := expandOffset - Crypto.AES128GCMAE.{arch}.expandOffset
  emit "gcm" delta Crypto.AES128GCMAE.{arch}.instructions
  emit "ghash" (delta + Crypto.AES128GCMAE.{arch}.ghashOffset)
    (AES128GHASH.Image.{isa}.map Prod.snd)
{node}
"""


def read_exports(path, isa):
    data = {}
    for row in path.read_text().splitlines():
        name, offset, encoded = row.split(maxsplit=2)
        body = bytes(map(int, encoded.split()))
        demand(name not in data and body and 0 <= int(offset) < 2**64, f"{path}: invalid export {name}")
        data[name] = int(offset), body
    expected = set(AES_NAMES) | {"literals"} | ({"node"} if isa == "riscv64" else set())
    demand(data.keys() == expected and data["ctr"][0] == 0, f"{path}: wrong image set")
    return data


def profile(system, isa):
    abi = "lp64d-user" if isa == "riscv64" else ABIS[isa]
    return f"{system}-{abi}-position-independent-core-imported-call"


def archive_site(isa, site):
    return site + (4 * SITES[isa].index(site) if isa == "riscv64" else 0)


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence(image, isa, kind, archive, exports):
    system = image.os_name
    entry = image.address(native(system, CALLER))
    relocatable = kind == "archive"
    rv_object = relocatable and isa == "riscv64"
    width = 594 if rv_object else EXTENTS[isa]
    code = image.read(entry, width)
    record = {"sha256": file_hash(archive if relocatable else image.path), "address": hex(entry),
              "length": width, "textSHA256": hashlib.sha256(code).hexdigest(),
              "entryAlignment": 1 if isa == "x86_64" else 4, "executableExtent": width,
              "protocolAddress": hex(entry + (600 if rv_object else PROTOCOL[isa][1])),
              "localBindings": {}, "sites": {}}
    if relocatable:
        record["objectSHA256"] = file_hash(image.path)
    else:
        base = image.address(native(system, CTR))
        record["aes"] = {name: {"address": hex(base + delta), "length": len(data),
                                "sha256": hashlib.sha256(data).hexdigest()}
                         for name, (delta, data) in exports.items()}
    for site, name in zip(SITES[isa], CALLEES, strict=True):
        relative = archive_site(isa, site) if relocatable else site
        length = 8 if rv_object else 5 if isa == "x86_64" else 4
        pc = entry + relative
        edge = {"instruction": hex(pc), "symbol": native(system, name),
                "encoding": image.read(pc, length).hex()}
        if name in (COPY, STORE) or not relocatable:
            edge["destination"] = hex(image.address(edge["symbol"]))
        if name in (COPY, STORE):
            record["localBindings"][str(site)] = {key: edge[key] for key in ("instruction", "destination")}
        if relocatable and (rv_object or name in (CTR, GCM) or system == "windows" or
                            (system == "macos" and isa == "x86_64")):
            edge["relocation"] = ("R_RISCV_CALL_PLT+R_RISCV_RELAX" if rv_object else
                                  (ARM if isa == "arm64" else X86)["RELOCATIONS"][system])
        record["sites"][str(site)] = edge
    return record


def check_target(directory, exported, aes_exports, decoder):
    system, isa = directory.name.split("-")
    obj, aes = archive_members(directory, system)
    images = {"archive": obj}
    for kind in ("runner", "node"):
        images[kind] = Text(directory / (kind + (".exe" if system == "windows" else "")), system)
    # Both RISC-V linked images are independently checked against the same
    # unrelaxed object. Each includes all 15 relocation pairs and the literal.
    selected = {key: image for key, image in images.items() if isa != "riscv64" or key != "archive"}
    check_images(isa, obj, aes, selected, exported, aes_exports, decoder)
    archive = directory / "libasm-discv5.a"
    result = {key: evidence(image, isa, key, archive, aes_exports) for key, image in images.items()}
    result.update(profile=profile(system, isa), dependencyObjectSHA256=file_hash(aes.path))
    result["importedCalls"] = {
        name: {kind: result[kind]["sites"][str(SITES[isa][CALLEES.index(name)])]
               for kind in ("archive", "runner", "node")} for name in (CTR, GCM)}
    check_receipt(directory.name, result)
    return result


def check(build, source, isa, systems, body, copy, store, protocol, exports, decoder):
    helper = RV["COMMON"] if isa == "riscv64" else PROVIDERS[isa]
    helper["check_crypto_source"](source)
    site, offset = PROTOCOL[isa]
    demand(protocol == {"name": "protocol", "site": site, "offset": offset, "bytes": b"discv5"},
           f"{isa}: unrecognized exported protocol")
    demand(len(body) == EXTENTS[isa] and copy and store, f"{isa}: invalid native exports")
    exported = {"copy": copy, "store": store, "protocol": protocol["bytes"]}
    aes_exports = read_exports(exports, isa)
    if isa == "riscv64":
        zero, node = aes_exports.pop("node")
        demand(zero == 0 and len(node) == EXTENTS[isa], "RISC-V node export differs")
        exported.update(runner=body, node=node)
    else:
        exported["normalized"] = body
    return {f"{os}-{isa}": check_target(build / f"{os}-{isa}", exported, aes_exports, decoder)
            for os in systems}


def branch_destination(isa, pc, data):
    word = int.from_bytes(data, "little")
    if isa == "x86_64":
        demand(len(data) == 5 and data[0] == 0xe8, "invalid x86 CALL")
        return pc + 5 + int.from_bytes(data[1:], "little", signed=True)
    demand(len(data) == 4, "wrong call width")
    if isa == "arm64":
        demand(word >> 26 == 37, "invalid ARM BL")
        delta = word & 0x3ffffff
        return pc + 4 * (delta - (1 << 26) if delta >= 1 << 25 else delta)
    demand(word & 0xfff == 0xef, "invalid RISC-V JAL")
    delta = ((word >> 31) << 20 | (word & 0xff000) | (word >> 20 & 1) << 11 |
             (word >> 21 & 1023) << 1)
    return pc + (delta - (1 << 21) if delta >= 1 << 20 else delta)


def check_receipt(target, record):
    system, isa = target.split("-")
    demand(isa in SITES and system in ("linux", "macos", "windows") and
           (isa != "riscv64" or system == "linux") and record["profile"] == profile(system, isa),
           f"{target}: incorrect PacketEncode target")
    demand(set(record["importedCalls"]) == {CTR, GCM} and
           all(set(row) == {"archive", "node", "runner"} for row in record["importedCalls"].values()),
           f"{target}: incomplete AES calls")
    demand(re.fullmatch("[a-f0-9]{64}", record["dependencyObjectSHA256"]), "missing AES object hash")
    if isa == "riscv64":
        demand(record["dependencyObjectSHA256"] == RV["COMMON"]["AES_OBJECT"], "wrong AES object")
    for kind in ("archive", "runner", "node"):
        row = record[kind]
        entry = int(row["address"], 16)
        archive = kind == "archive"
        rv_object = archive and isa == "riscv64"
        width = 594 if rv_object else EXTENTS[isa]
        alignment = 1 if isa == "x86_64" else 4
        demand(entry % alignment == 0 and row["length"] == row["executableExtent"] == width and
               row["entryAlignment"] == alignment and row["protocolAddress"] ==
               hex(entry + (600 if rv_object else PROTOCOL[isa][1])), f"{target}/{kind}: wrong geometry")
        for field in ("sha256", "textSHA256", *(("objectSHA256",) if archive else ())):
            demand(re.fullmatch("[0-9a-f]{64}", row[field]), f"{target}/{kind}: wrong {field}")
        demand(set(row["sites"]) == set(map(str, SITES[isa])) and
               set(row["localBindings"]) == {str(call["offset"]) for call in LOCAL_CALLS[isa]},
               f"{target}/{kind}: incomplete sites")
        if not archive:
            demand(set(row["aes"]) == set(AES_NAMES) | {"literals"} and
                   all(d["length"] > 0 and re.fullmatch("[0-9a-f]{64}", d["sha256"])
                       for d in row["aes"].values()), f"{target}/{kind}: incomplete AES regions")
        bound = {}
        for site, symbol in zip(SITES[isa], CALLEES, strict=True):
            pc = entry + (archive_site(isa, site) if archive else site)
            edge = row["sites"][str(site)]
            demand(edge["instruction"] == hex(pc) and edge["symbol"] == native(system, symbol),
                   f"{target}/{kind}: wrong call at {site}")
            data = bytes.fromhex(edge["encoding"])
            if symbol in (CTR, GCM):
                demand(record["importedCalls"][symbol][kind] == edge, f"{kind}: AES site differs")
                if not archive:
                    key = "ctr" if symbol == CTR else "gcm"
                    demand(edge["destination"] == row["aes"][key]["address"], f"{kind}: wrong {key} target")
            else:
                demand(row["localBindings"][str(site)] ==
                       {"instruction": hex(pc), "destination": edge["destination"]},
                       f"{kind}: unexpected local site at {site}")
            if "destination" in edge:
                demand(bound.setdefault(symbol, edge["destination"]) == edge["destination"],
                       f"{kind}: inconsistent callee address")
            if archive and (rv_object or symbol in (CTR, GCM) or system == "windows" or
                            (system == "macos" and isa == "x86_64")):
                if rv_object:
                    demand(edge["relocation"] == "R_RISCV_CALL_PLT+R_RISCV_RELAX" and
                           data.hex() == "97000000e7800000", f"{kind}: invalid unrelaxed site")
                else:
                    model = ARM if isa == "arm64" else X86
                    demand(edge["relocation"] == model["RELOCATIONS"][system] and
                           data == model["PLACEHOLDER"], f"{kind}: invalid relocation")
            else:
                demand("relocation" not in edge and hex(branch_destination(isa, pc, data)) == edge["destination"],
                       f"{kind}: incorrect transfer at {site}")
        if not archive and isa == "riscv64":
            base, mask, seal = RV_ADDRESS[kind]
            demand(entry == base and bound == {COPY: hex(base - 0xc90), STORE: hex(base - 0xbd0),
                                               CTR: hex(mask), GCM: hex(seal)}, "wrong relaxed layout")


def lean_bindings(isa, record):
    scope = f"Discv5.PacketEncode.{isa.upper()}"
    for kind in ("runner", "node"):
        row = record[kind]
        if isa == "riscv64":
            yield f'example : {scope}.linkedAddress .{kind} = {row["address"]} := by decide +kernel'
            continue
        edges = [row["sites"][str(site)] for site in SITES[isa]]
        children = ", ".join(edges[CALLEES.index(name)]["destination"] for name in (COPY, STORE, CTR, GCM))
        operands = ", ".join(hex(int.from_bytes(bytes.fromhex(e["encoding"])[-4:], "little")) for e in edges)
        yield (f'example : {scope}.Relocations {row["address"]} ⟨{children}⟩ ⟨{operands}⟩ := by\n'
               '  constructor <;> decide +kernel')
