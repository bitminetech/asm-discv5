"""Match the discv5 curve calls and their pinned asm-crypto executable images."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TOOLS = runpy.run_path(str(ROOT / "tests/runner/check_byte_helper_images.py"))
STEP_STACK = runpy.run_path(str(ROOT / "tests/runner/check_step_stack.py"))
PIN = "8d5954e13d12a42427acdfe4004679ca1c569168"
SIGN = "crypto_secp256k1_sign"
CALLERS = (
    ("discv5_enr_decode", "decompress"),
    ("discv5_enr_decode", "verify"),
    ("discv5_derive_keys", "ecdh"),
    ("discv5_id_sign", "sign"),
    ("discv5_id_verify", "verify"),
    ("discv5_record_build", "sign"),
    ("discv5_init", "public_key"),
    ("discv5_init", "decompress"),
    ("discv5_on_whoareyou", "public_key"),
)
# Offsets are relative to the caller. RISC-V CALL_PLT relaxation changes the final sites.
SITES = {
    "arm64": [(i, i) for i in (0x3dc, 0x478, 0x58, 0x88, 0x90, 0xb8, 0x40, 0x64, 0x68)],
    "x86_64": [(i, i) for i in (0x3ba, 0x46e, 0x45, 0x89, 0x94, 0xce, 0x30, 0x59, 0x60)],
    "riscv64": ((0x376, 0x356), (0x412, 0x3da), (0x48, 0x48), (0x78, 0x64), (0x84, 0x70),
                (0xbe, 0xa6), (0x40, 0x3c), (0x62, 0x56), (0x6e, 0x66)),
}
TYPES = {
    "arm64": {"linux": "R_AARCH64_CALL26", "macos": "ARM64_RELOC_BRANCH26",
              "windows": "IMAGE_REL_ARM64_BRANCH26"},
    "x86_64": {"linux": "R_X86_64_PLT32", "macos": "X86_64_RELOC_BRANCH",
               "windows": "IMAGE_REL_AMD64_REL32"},
    "riscv64": {"linux": "R_RISCV_CALL_PLT"},
}
IMAGES = {SIGN, "crypto_secp256k1_verify", "crypto_secp256k1_public_key", "crypto_secp256k1_ecdh",
          "crypto_secp256k1_decompress", "crypto_hmac_key", "crypto_hmac_finish", "crypto_hmac_sha256",
          "crypto_sha256"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


LAYOUTS = {
    isa: (("linuxNode", "linuxRunner") if isa == "riscv64" else
          ("linuxNode", "unixRunner", "macosNode", "windows"))
    for isa in SITES
}
LOCAL = {
    "arm64": ((64, 76, 88, 100, 120), -0x198),
    "x86_64": ((47, 63, 79, 95, 118), -0x1f8),
    "riscv64": ((46, 56, 66, 76, 90), -0x170),
}


NAME = "discv5_id_sign"
ABI = {"arm64": "aapcs64", "x86_64": "sysv-amd64", "riscv64": "rv64gc-lp64d"}
EXTENT = {"arm64": 184, "x86_64": 171, "riscv64": 138}
SIGN_DIGEST = {
    "arm64": "2a267829b6a674eb745f4f8cfc5117834a9cd12437bd71f737ad813f9b9ea4fa",
    "x86_64": "1391fe088631f632dfcc1f4a7d8d5706943bf25f83212583559ae9466b88385c",
    "riscv64": "2b11d06e859397c988a3ebc4a588370f0ce2df9a31b0f8815e1e8a8faa452e74",
}
CHILDREN = ("discv5_copy",) * 4 + ("discv5_hash",)
UNRELAXED = dict(zip(LOCAL["riscv64"][0], (0x2e, 0x3c, 0x4a, 0x58, 0x6a), strict=True))


def registration(isa):
    arch = isa.upper()
    ns = f"Discv5.IDSign.{arch}"
    return {
        "function": NAME, "isa": isa, **({"macosSymbol": "_" + NAME} if isa != "riscv64" else {}),
        "profile": "position-independent-core-imported-call",
        "entryAlignment": 1 if isa == "x86_64" else 4,
        "executableExtent": EXTENT[isa],
        "localCalls": [{"function": name, "offset": pc}
                       for name, pc in zip(CHILDREN, LOCAL[isa][0], strict=True)],
        "importedCall": {
            "repository": "asm-crypto", "revision": PIN,
            "module": f"ImportedProofs.Secp256k1Sign.Launch{arch}",
            "theorem": f"{ns}.launch_pair",
            "requirements": f"Crypto.Secp256k1.Sign.{arch}.secp256k1_sign.requirements",
            "publicTheorem": f"Crypto.Secp256k1.Sign.{arch}.Invocation.paired",
            "referenceTheorem": f"{ns}.Launch.resumed",
            "symbol": SIGN, "abi": ABI[isa], "offset": SITES[isa][3][1], "textSHA256": SIGN_DIGEST[isa],
        },
        "document": "handshake.md",
        "expectedModule": f"Requirements.Discv5IDSign{arch}",
        "requirements": f"{arch}.{NAME}.requirements",
        "proofModule": f"Equal.Discv5IDSign{arch}",
    }


def record_registration(isa):
    arch = isa.upper()
    ns = f"Discv5.RecordBuild.{arch}"
    arm = isa == "arm64"
    return {
        "function": RECORD, "isa": isa,
        "profile": "position-independent-core-imported-call",
        "entryAlignment": 1 if isa == "x86_64" else 4,
        "executableExtent": RECORD_SIZE[isa],
        "localCalls": [{"function": name, "offset": pc}
                       for name, pc in zip(RECORD_CALLEES, RECORD_SITES[isa], strict=True) if name != SIGN],
        "importedCall": {
            **registration(isa)["importedCall"],
            "module": f"ImportedProofs.Secp256k1Sign.Record{'SignSchedule' if arm else 'Pair'}{arch}",
            "theorem": f"{ns}.sign_pair_readable" if arm else f"{ns}.sign_pair",
            "publicTheorem": f"{ns}.serial_pair" if arm else f"Crypto.Secp256k1.Sign.{arch}.Invocation.paired",
            "referenceTheorem": f"{ns}.response",
            "offset": RECORD_SITES[isa][RECORD_CALLEES.index(SIGN)],
        },
        "document": "enr.md",
        "expectedModule": f"Requirements.Discv5RecordBuild{arch}",
        "requirements": f"{arch}.{RECORD}.requirements",
        "proofModule": f"Equal.Discv5RecordBuild{arch}",
    }


def archive_site(isa, caller, site):
    if isa != "riscv64":
        return site
    if caller in NODE_WRAPPERS:
        return site + 4 * NODE_WRAPPERS[caller][isa][1].index(site)
    if caller == INIT:
        return site + 4 * INIT_SITES[isa].index(site)
    if caller == CHANGE:
        return site + 4 * CHANGE_SITES[isa].index(site)
    if caller == RECORD:
        return site + 4 * RECORD_SITES[isa].index(site)
    return UNRELAXED[site]


def signing_claim(isa, caller):
    if caller in DIRECT_NODES:
        return node_registration(isa, caller)
    if caller == WHO:
        return who_registration(isa)
    if caller == INIT:
        return init_registration(isa)
    if caller == CHANGE:
        return change_registration(isa)
    if caller == RECORD:
        return record_registration(isa)
    require(caller == NAME, f"{isa}: unexpected signing caller {caller}")
    return registration(isa)


def archive_layout(isa, system):
    return "archive" if isa == "riscv64" else system + ".archive"


def archive_evidence(archive, isa, system, models, caller=NAME):
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        table = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
    start = (TOOLS["symbol_address"](table, node_symbol(system, caller)) if caller in NODE_WRAPPERS
             else address(table, system, caller))
    code = models[isa, caller + "." + archive_layout(isa, system)]
    bindings = {}
    for call in signing_claim(isa, caller)["localCalls"]:
        site, name = call["offset"], call["function"]
        raw = archive_site(isa, caller, site)
        dest = TOOLS["symbol_address"](table, node_symbol(system, name) if caller in NODE_WRAPPERS else name)
        if caller in NODE_WRAPPERS and system == "linux" and name in NODE_EXPORTS:
            # The archive relocation is checked by check_node_object.
            bindings[site] = {"instruction": hex(start + raw), "destination": hex(dest)}
            continue
        if isa == "arm64" and system != "windows":
            word = int.from_bytes(code[raw:raw+4], "little")
            require(word >> 26 == 0x25 and call_target(isa, start + raw, code[raw:raw+4]) == dest,
                    f"{archive}: wrong local BL target")
        if isa == "x86_64" and system == "linux":
            require(code[raw] == 0xe8 and start + raw + 5 +
                    int.from_bytes(code[raw+1:raw+5], "little", signed=True) == dest,
                    f"{archive}: wrong local CALL target")
        bindings[site] = {"instruction": hex(start + raw), "destination": hex(dest)}
    return {"sha256": sha256(archive.read_bytes()).hexdigest(), "address": hex(start),
            "bytes": code.hex(), "length": len(code), "localBindings": bindings}


def sign_relocation(isa, system, caller=NAME):
    name = ("_" if system == "macos" else "") + SIGN
    if (isa, system) == ("x86_64", "linux"):
        name += "-0x4"
    return {"offset": SITES[isa][CALLERS.index((caller, 'sign'))][0] + int(isa == "x86_64"), "type": TYPES[isa][system], "symbol": name}


def check_registered(build, expected, source, export, isa):
    models = read_models(export)
    return signing_receipts(build, expected, models, isa, check(build, source, models, isa))


def signing_receipts(build, expected, models, isa, verified, caller=NAME):
    if caller in (INIT, WHO):
        return key_receipts(build, expected, models, isa, verified, caller)
    claim = signing_claim(isa, caller)
    normalized = archive_layout(isa, "windows" if isa == "arm64" and caller == NAME else "linux")
    require(expected == models[isa, caller + "." + normalized], f"wrong {caller} requirements image")
    result = {}
    for target, checked in verified.items():
        system = target.split("-")[0]
        archive = build / target / "libasm-discv5.a"
        evidence = archive_evidence(archive, isa, system, models, caller)
        require(evidence["sha256"] == checked["archive"], f"{target}: inconsistent archive")
        imported = {"archive": sign_relocation(isa, system, caller), "textSHA256": SIGN_DIGEST[isa]}
        record = {"profile": f"{system}-{ABI[isa]}-position-independent-core-imported-call",
                  "loadMapping": ("linked ELF address" if isa == "riscv64" else "linked virtual address plus loader slide"),
                  "symbol": caller, "nativeSymbol": claim.get("macosSymbol", caller) if system == "macos" else caller,
                  "archive": evidence, "importedCall": imported}
        for kind in ("node", "runner"):
            row = checked[kind]
            symbols = row["symbols"]
            owner = symbols[caller]
            pc = owner["entry"]
            layout = owner["layout"]
            code = models[isa, caller + "." + layout]
            width = 5 if isa == "x86_64" else 4
            binary = build / target / (kind + (".exe" if system == "windows" else ""))
            TOOLS["check_linked_mapping"](binary, system, pc, len(code))
            if caller == NAME:
                TOOLS["check_linked_mapping"](binary, system, pc + LOCAL[isa][1], 27)
            for sym, child in symbols.items():
                if sym.startswith("crypto_"):
                    TOOLS["check_linked_mapping"](binary, system, child["entry"], child["size"])
            sites = {site: {"instruction": hex(pc + site), "destination": hex(dest),
                            "callEncoding": code[site:site+width].hex()} for site, dest in owner["localCalls"].items()}
            call = owner["curveCalls"]["sign"]
            imported[kind] = {"instruction": hex(call["site"]), "destination": hex(call["target"]),
                              "callEncoding": call["instruction"],
                              "provider": {name: value for name, value in symbols.items() if name.startswith("crypto_")}}
            record[kind] = {"sha256": row["executable"], "address": hex(pc), "length": claim["executableExtent"],
                            "bytes": code.hex(), "layout": layout, "localBindings": sites,
                            "digests": symbols[NAME]["digests"]}
            if caller == NAME:
                record[kind]["domain"] = hex(owner["domain"])
        check_receipt(target, record, claim["importedCall"])
        result[target] = record
    return result


def call_target(isa, pc, code):
    word = int.from_bytes(code, "little")
    if isa == "x86_64":
        require(len(code) == 5 and code[0] == 0xe8, "expected x86-64 CALL rel32")
        return pc + 5 + int.from_bytes(code[1:], "little", signed=True)
    if isa == "arm64":
        require(len(code) == 4 and word >> 26 == 0x25, "expected ARM64 BL")
        return pc + (((word & 0x3ffffff) ^ (1 << 25)) - (1 << 25)) * 4
    require(len(code) == 4 and word & 0xfff == 0xef, "expected RV64 JAL RA")
    offset = ((word >> 31) << 20) | (((word >> 12) & 255) << 12) | (
        ((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
    return pc + ((offset ^ (1 << 20)) - (1 << 20))


def check_receipt(target, record, spec):
    system, isa = target.split("-")
    caller = record["symbol"]
    claim = signing_claim(isa, caller)
    extent = claim["executableExtent"]
    local = {c["offset"] for c in claim["localCalls"]}
    require(spec == claim["importedCall"], f"{target}: unregistered signer")
    require(record["nativeSymbol"] == (claim.get("macosSymbol", caller) if system == "macos" else caller),
            f"{target}: incorrect native signing caller")
    imported = record["importedCall"]
    require(set(imported) == {"archive", "textSHA256", "node", "runner"} and
            imported["textSHA256"] == spec["textSHA256"] and imported["archive"] == sign_relocation(isa, system, caller),
            f"{target}: wrong signer relocation")
    archive = record["archive"]
    expected = (164 if caller == NAME else 328) if isa == "riscv64" else extent
    require(archive["length"] == expected == len(bytes.fromhex(archive["bytes"])) and
            set(map(int, archive["localBindings"])) == local, f"{target}: wrong object")
    for kind in ("node", "runner"):
        row, called = record[kind], imported[kind]
        start = int(row["address"], 16)
        code = bytes.fromhex(row["bytes"])
        layout = ("windows" if system == "windows" else system + "Node" if kind == "node"
                  else "linuxRunner" if isa == "riscv64" else "unixRunner")
        require(row["layout"] == layout and row["length"] == extent and
                len(code) == extent + (2 if isa == "riscv64" else 0) and
                (row["domain"] == hex(start + LOCAL[isa][1]) if caller == NAME else "domain" not in row) and
                start % claim["entryAlignment"] == 0,
                f"{target}/{kind}: invalid signing layout")
        sites = {int(pc): binding for pc, binding in row["localBindings"].items()}
        require(len(sites) == len(row["localBindings"]) and set(sites) == local,
                f"{target}: missing local signing call")
        sites[spec["offset"]] = called
        for pc, binding in sites.items():
            data = bytes.fromhex(binding["callEncoding"])
            require(data == code[pc:pc + len(data)] and binding["instruction"] == hex(start + pc) and
                    binding["destination"] == hex(call_target(isa, start + pc, data)),
                    f"{target}/{kind}: wrong signing call at {pc:#x}")
        provider = called["provider"]
        require(IMAGES <= provider.keys() and called["destination"] == hex(provider[SIGN]["entry"]) and
                provider[SIGN]["sha256"] == SIGN_DIGEST[isa] and
                row["digests"]["crypto_sha256"] == provider["crypto_sha256"]["entry"],
                f"{target}: inconsistent signing provider")
        require(all(row["entry"] % 16 == 0 and row["size"] > 0 and len(bytes.fromhex(row["sha256"])) == 32
                    for row in provider.values()), f"{target}: missing signer image")


def record_bindings(target, record):
    system, isa = target.split("-")
    scope = "Discv5.RecordBuild." + isa.upper()
    fmt = "" if isa == "riscv64" else " true" if (
        system == "windows" or (isa == "x86_64" and system == "macos")) else " false"
    raw = list(bytes.fromhex(record["archive"]["bytes"]))
    yield f"example : {scope}.archiveBytes{fmt} = {raw} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        base, layout = int(row["address"], 16), row["layout"]
        image = list(bytes.fromhex(row["bytes"]))
        yield f"example : {scope}.bytes .{layout} = {image} := by decide +kernel"
        yield (f"example : {scope}.archiveFrom{fmt} .{layout} = {scope}.archiveBytes{fmt} "
               f":= {scope}.archive_from_layout{fmt} .{layout}")
        calls = {int(pc): binding for pc, binding in row["localBindings"].items()}
        calls[record_registration(isa)["importedCall"]["offset"]] = record["importedCall"][kind]
        for site, edge in zip(RECORD_SITES[isa], RECORD_EDGES, strict=True):
            dest = int(calls[site]["destination"], 16)
            yield (f"example : {scope}.site .{edge} = {site} ∧ "
                   f"{scope}.targetOffset .{layout} .{edge} = ({dest - base} : Int) := by decide +kernel")
        if isa == "riscv64":
            yield f"example : {scope}.linkedAddress .{layout} = {base:#x}#64 := by decide +kernel"
        for name, pc in row["digests"].items():
            field = "sha" if name == "crypto_sha256" else "keccak"
            if isa == "riscv64":
                expr = f"Discv5.Hash.RISCV64.{field}Address (Discv5.IDSign.RISCV64.hashImage .{layout})"
            else:
                expr = f"({scope}.linkedDigest .{layout} {base:#x}#64).{field}"
            yield f"example : {expr} = {pc:#x}#64 := by decide +kernel"


def lean_bindings(target, record):
    if record["symbol"] in (INIT, WHO):
        yield from key_bindings(target, record)
        return
    if record["symbol"] == RECORD:
        yield from record_bindings(target, record)
        return
    system, isa = target.split("-")
    scope = "Discv5.IDSign." + isa.upper()
    if isa == "riscv64":
        fmt = ""
    elif isa == "arm64":
        fmt = " true" if system == "windows" else " false"
    else:
        fmt = " ." + {"linux": "elf", "macos": "macho", "windows": "coff"}[system]
    raw = list(bytes.fromhex(record["archive"]["bytes"]))
    yield f"example : {scope}.archiveBytes{fmt} = {raw} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        base, layout = int(row["address"], 16), row["layout"]
        image = list(bytes.fromhex(row["bytes"]))
        yield f"example : {scope}.bytes .{layout} = {image} := by decide +kernel"
        yield (f"example : {scope}.archiveFrom{fmt} .{layout} = {scope}.archiveBytes{fmt} "
               f":= {scope}.archive_from_layout{fmt} .{layout}")
        calls = {int(pc): binding for pc, binding in row["localBindings"].items()}
        calls[SITES[isa][3][1]] = record["importedCall"][kind]
        for site, edge in zip(sorted(calls), ("domain", "challenge", "ephemeral", "destination", "digest", "sign"),
                              strict=True):
            dest = int(calls[site]["destination"], 16)
            if isa == "arm64":
                condition = (f"{scope}.Call.{edge}.offset = {site} ∧ "
                             f"{scope}.Call.{edge}.target .{layout} {base:#x}#64 = {dest:#x}#64")
            elif isa == "x86_64":
                condition = (f"{scope}.Edge.{edge}.offset = {site} ∧ "
                             f"{scope}.Edge.{edge}.destinationOffset .{layout} = ({dest - base} : Int) ∧ "
                             f"{scope}.decodeAt .{layout} {site} = some ({scope}.Edge.{edge}.branch .{layout})")
            else:
                condition = (f"({scope}.Edge.{edge}.site .{layout}).offset = {site} ∧ "
                             f"{scope}.linkedAddress .{layout} + {scope}.Edge.{edge}.targetOffset .{layout} = "
                             f"{dest:#x}#64")
            yield f"example : {condition} := by decide +kernel"
        if isa == "riscv64":
            yield f"example : {scope}.linkedAddress .{layout} = {base:#x}#64 := by decide +kernel"
        for name, pc in row["digests"].items():
            digest = "Sha" if name == "crypto_sha256" else "Keccak"
            if isa == "arm64":
                expr = f"{scope}.hash{digest}Address .{layout} {base:#x}#64"
            elif isa == "x86_64":
                expr = f"{scope}.linked{'SHA' if digest == 'Sha' else digest} .{layout} {base:#x}#64"
            else:
                expr = f"Discv5.Hash.RISCV64.{digest.lower()}Address ({scope}.hashImage .{layout})"
            yield f"example : {expr} = {pc:#x}#64 := by decide +kernel"


def read_models(path):
    result = {}
    for line in path.read_text().splitlines():
        isa, name, *data = line.split()
        require((isa, name) not in result and data, f"duplicate or empty model {isa}/{name}")
        result[isa, name] = bytes(map(int, data))
    expected = {(isa, name) for isa in SITES for name in IMAGES}
    expected.update((isa, "discv5_on_whoareyou.draw") for isa in SITES)
    expected.update((isa, f"discv5_id_sign.{layout}") for isa in SITES for layout in LAYOUTS[isa])
    expected.add(("riscv64", "discv5_id_sign.archive"))
    expected.update((isa, f"discv5_id_sign.{system}.archive")
                    for isa in ("arm64", "x86_64") for system in TYPES[isa])
    expected.update((isa, name.replace(NAME, RECORD)) for isa, name in list(expected) if name.startswith(NAME + "."))
    expected.update((isa, name.replace(NAME, INIT)) for isa, name in list(expected) if name.startswith(NAME + "."))
    expected.update((isa, name.replace(NAME, wrapper)) for wrapper in NODE_WRAPPERS
                    for isa, name in list(expected) if name.startswith(NAME + "."))
    expected.update((isa, INIT + ".pool") for isa in SITES)
    expected.update((isa, CHANGE) for isa in SITES)
    expected.update((isa, f"{CHANGE}.{archive_layout(isa, system)}")
                    for isa in SITES for system in TYPES[isa])
    require(set(result) == expected, "wrong signing image inventory")
    return result


def address(table, system, name):
    prefix = "_" if system == "macos" and name not in (RECORD, CHANGE, "discv5_on_whoareyou") else ""
    return TOOLS["symbol_address"](table, prefix + name)


def check_riscv_sign_object(archive, table, base, text, relocs, expected):
    start = address(table, "linux", "discv5_id_sign")
    off = start - base
    require(len(expected) == 164 and off >= 0 and text[off:off + 164] == expected,
            f"{archive}: wrong RISC-V IDSign object or fetch padding")
    literal = b"discovery v5 identity proof"
    require(off >= 0x1a8 and text[off - 0x1a8:off - 0x1a8 + len(literal)] == literal,
            f"{archive}: wrong IDSign domain in object")
    # Resolve local labels by address. The assembler can renumber temporary symbols.
    actual = []
    for pc, kind, target in relocs:
        if start <= pc < start + 162:
            if kind in ("R_RISCV_PCREL_HI20", "R_RISCV_PCREL_LO12_I", "R_RISCV_BRANCH"):
                target = TOOLS["symbol_address"](table, target) - start
            actual.append((pc - start, kind, target))
    wanted = [(0x24, "R_RISCV_PCREL_HI20", -0x1a8),
              (0x28, "R_RISCV_PCREL_LO12_I", 0x24), (0x82, "R_RISCV_BRANCH", 0x88)]
    calls = (0x2e, 0x3c, 0x4a, 0x58, 0x6a, 0x78)
    names = ("discv5_copy",) * 4 + ("discv5_hash", SIGN)
    wanted.extend((pc, "R_RISCV_CALL_PLT", name) for pc, name in zip(calls, names, strict=True))
    wanted.extend((pc, "R_RISCV_RELAX", "*ABS*") for pc in (0x24, 0x28, *calls))
    require(sorted(actual) == sorted(wanted), f"{archive}: wrong IDSign relocations")


def check_sign_object(archive, isa, system, table, base, text, relocs, expected):
    start = address(table, system, "discv5_id_sign")
    off = start - base
    size = 184 if isa == "arm64" else 171
    require(len(expected) == size and off >= 0 and text[off:off + size] == expected,
            f"{archive}: wrong {isa} IDSign object")
    sites, delta = LOCAL[isa]
    literal = b"discovery v5 identity proof"
    pos = off + delta
    require(pos >= 0 and text[pos:pos + len(literal)] == literal, f"{archive}: wrong IDSign domain")
    kind = TYPES[isa][system]
    addend = int(isa == "x86_64")
    target = ("_" if system == "macos" else "") + SIGN
    if isa == "x86_64" and system == "linux":
        target += "-0x4"
    wanted = [(SITES[isa][3][0] + addend, kind, target)]
    if system == "windows" or (isa, system) == ("x86_64", "macos"):
        names = ("discv5_copy",) * 4 + ("discv5_hash",)
        wanted.extend((pc + addend, kind, name) for pc, name in zip(sites, names, strict=True))
    if (isa, system) == ("x86_64", "macos"):
        wanted.append((38, "X86_64_RELOC_SIGNED", "_discv5_packet_encode"))
        displacement = int.from_bytes(expected[38:42], "little", signed=True)
        require(address(table, system, "discv5_packet_encode") + displacement == start + delta,
                f"{archive}: wrong IDSign domain relocation")
    actual = [(pc - start, kind, name) for pc, kind, name in relocs if start <= pc < start + size]
    require(sorted(actual) == sorted(wanted), f"{archive}: wrong {isa} IDSign relocations")


RECORD = "discv5_record_build"
RECORD_EDGES = ("sequence", "key", "value", "contentHeader", "contentCopy", "digest", "sign",
                "recordHeader", "signature", "payload", "publish")
RECORD_CALLEES = ("discv5_rlp_uint", "discv5_rlp_bytes", "discv5_rlp_bytes", "discv5_rlp_header",
                  "discv5_copy", "discv5_hash", SIGN, "discv5_rlp_header", "discv5_rlp_bytes",
                  "discv5_copy", "discv5_copy")
RECORD_SITES = {
    "arm64": (44, 68, 80, 128, 140, 168, 184, 216, 228, 240, 280),
    "x86_64": (27, 68, 85, 135, 150, 182, 206, 242, 263, 278, 320),
    "riscv64": (36, 74, 86, 122, 130, 152, 166, 192, 204, 212, 244),
}
RECORD_SIZE = {"arm64": 320, "x86_64": 345, "riscv64": 282}


CHANGE = "discv5_record_change"
CHANGE_CALLEES = ("discv5_copy", "discv5_set_endpoint", "discv5_entry_set", RECORD,
                  "discv5_emit_record", "discv5_copy")
CHANGE_SITES = {"arm64": (60, 84, 112, 136, 148, 180), "x86_64": (46, 65, 91, 108, 121, 147),
                "riscv64": (56, 76, 96, 114, 122, 148)}
CHANGE_SIZE = {"arm64": 212, "x86_64": 167, "riscv64": 182}


def change_registration(isa):
    arch = isa.upper()
    return {
        "function": CHANGE, "isa": isa,
        "profile": "position-independent-core-direct-call",
        "entryAlignment": 1 if isa == "x86_64" else 4,
        "executableExtent": CHANGE_SIZE[isa],
        "localCalls": [{"function": name, "offset": site}
                       for name, site in zip(CHANGE_CALLEES, CHANGE_SITES[isa], strict=True)],
        "document": "node.md",
        "expectedModule": f"Requirements.Discv5RecordChange{arch}",
        "requirements": f"{arch}.{CHANGE}.requirements",
        "proofModule": f"Equal.Discv5RecordChange{arch}",
    }


def change_receipts(build, expected, models, isa, verified):
    """Join the checked relocation and linker evidence with the six local callee claims."""
    claim = change_registration(isa)
    require(expected == models[isa, CHANGE + "." + archive_layout(isa, "linux")],
            f"{isa}: wrong RecordChange requirements image")
    code = models[isa, CHANGE]
    width = 5 if isa == "x86_64" else 4
    result = {}
    for target, checked in verified.items():
        system = target.split("-")[0]
        archive = build / target / "libasm-discv5.a"
        evidence = archive_evidence(archive, isa, system, models, CHANGE)
        require(evidence["sha256"] == checked["archive"], f"{target}: inconsistent archive")
        record = {"profile": f"{system}-{ABI[isa]}-{claim['profile']}",
                  "loadMapping": "linked ELF address" if isa == "riscv64" else "linked virtual address plus loader slide",
                  "symbol": CHANGE, "nativeSymbol": CHANGE, "archive": evidence}
        for kind in ("node", "runner"):
            row = checked[kind]
            owner = row["symbols"][CHANGE]
            pc = owner["entry"]
            require(owner["sha256"] == sha256(code).hexdigest() and owner["size"] == CHANGE_SIZE[isa],
                    f"{target}: incorrect RecordChange image")
            sites = {int(site): {"instruction": hex(pc + int(site)), "destination": hex(dest),
                                 "callEncoding": code[int(site):int(site)+width].hex()}
                     for site, dest in owner["localCalls"].items()}
            require(set(sites) == set(CHANGE_SITES[isa]), f"{target}: incomplete RecordChange call sites")
            for site, call in sites.items():
                require(call_target(isa, pc + site, bytes.fromhex(call["callEncoding"])) ==
                        int(call["destination"], 16), f"{target}: wrong RecordChange call at {site}")
            record[kind] = {"sha256": row["executable"], "address": hex(pc), "length": CHANGE_SIZE[isa],
                            "bytes": code.hex(), "localBindings": sites}
        result[target] = record
    return result


def check_record_object(archive, isa, system, table, base, text, relocs, expected, caller=RECORD):
    start = TOOLS["symbol_address"](table, caller)
    off = start - base
    if caller == RECORD:
        sites, children = RECORD_SITES[isa], RECORD_CALLEES
        size = 328 if isa == "riscv64" else RECORD_SIZE[isa]
    else:
        require(caller == CHANGE, f"unexpected record caller {caller}")
        sites, children = CHANGE_SITES[isa], CHANGE_CALLEES
        size = 208 if isa == "riscv64" else CHANGE_SIZE[isa]
    require(len(expected) == size and off >= 0 and text[off:off + size] == expected,
            f"{archive}: wrong {caller} object or fetch padding")
    actual = []
    for pc, kind, dest in relocs:
        if start <= pc < start + size:
            if kind in ("R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"):
                dest = TOOLS["symbol_address"](table, dest) - start
            actual.append((pc - start, kind, dest))
    wanted = []
    if isa == "riscv64" and caller == CHANGE:
        wanted.extend(((70, "R_RISCV_BRANCH", 90), (88, "R_RISCV_RVC_JUMP", 112),
                       (112, "R_RISCV_RVC_BRANCH", 158), (134, "R_RISCV_RVC_BRANCH", 148),
                       (146, "R_RISCV_RVC_JUMP", 176), (206, "R_RISCV_ALIGN", "*ABS*+0xe")))
    elif isa == "riscv64":
        wanted.extend(((50, "R_RISCV_BRANCH", 106), (104, "R_RISCV_RVC_JUMP", 46),
                       (120, "R_RISCV_BRANCH", 294), (200, "R_RISCV_BRANCH", 206),
                       (206, "R_RISCV_RVC_BRANCH", 294), (270, "R_RISCV_BRANCH", 294),
                       (326, "R_RISCV_ALIGN", "*ABS*+0xe")))
    for i, (site, name) in enumerate(zip(sites, children, strict=True)):
        if isa == "riscv64":
            site += i * 4
            wanted.append((site, "R_RISCV_RELAX", "*ABS*"))
        elif name != SIGN and (system == "linux" or (system == "macos" and isa == "arm64")):
            width = 5 if isa == "x86_64" else 4
            dest = call_target(isa, start + site, expected[site:site + width])
            require(dest == TOOLS["symbol_address"](table, name), f"{archive}: wrong local {name} call")
            continue
        symbol = sign_relocation(isa, system)["symbol"] if name == SIGN else name
        wanted.append((site + int(isa == "x86_64"), TYPES[isa][system], symbol))
    require(sorted(actual) == sorted(wanted), f"{archive}: wrong {caller} relocations")


def check_record_link(binary, isa, system, layout, table, read, models):
    start = address(table, system, RECORD)
    code = models[isa, f"{RECORD}.{layout}"]
    require(len(code) == RECORD_SIZE[isa] + (2 if isa == "riscv64" else 0) and
            read(start, len(code)) == code, f"{binary}: incorrect RecordBuild code or fetch suffix")
    if isa == "riscv64":
        require(start == {"linuxNode": 0x42390, "linuxRunner": 0x465d0}[layout],
                f"{binary}: wrong RecordBuild address")
    TOOLS["check_linked_mapping"](binary, system, start, len(code))
    calls = {}
    width = 5 if isa == "x86_64" else 4
    for site, name in zip(RECORD_SITES[isa], RECORD_CALLEES, strict=True):
        dest = call_target(isa, start + site, code[site:site + width])
        expected = address(table, system, name) if name == SIGN else TOOLS["symbol_address"](table, name)
        require(dest == expected, f"{binary}: RecordBuild misses {name} at {site:#x}")
        calls[site] = dest
    return dict(entry=start, layout=layout, size=len(code), sha256=sha256(code).hexdigest(), calls=calls)


def check_change_link(binary, isa, system, table, read, models):
    start = TOOLS["symbol_address"](table, CHANGE)
    code = models[isa, CHANGE]
    size = CHANGE_SIZE[isa]
    require(start % (1 if isa == "x86_64" else 4) == 0 and
            len(code) == size + (2 if isa == "riscv64" else 0) and read(start, len(code)) == code,
            f"{binary}: incorrect RecordChange code or fetch suffix")
    TOOLS["check_linked_mapping"](binary, system, start, len(code))
    calls = {}
    width = 5 if isa == "x86_64" else 4
    for site, name in zip(CHANGE_SITES[isa], CHANGE_CALLEES, strict=True):
        dest = call_target(isa, start + site, code[site:site + width])
        require(dest == TOOLS["symbol_address"](table, name), f"{binary}: RecordChange misses {name} at {site:#x}")
        calls[site] = dest
    return dict(entry=start, size=size, sha256=sha256(code).hexdigest(), localCalls=calls)


INIT = "discv5_init"
INIT_CALLEES = ("discv5_zero", "crypto_secp256k1_public_key", "discv5_copy",
                "crypto_secp256k1_decompress", "discv5_hash", "discv5_reseed",
                "discv5_entry_set", "discv5_entry_set", "discv5_set_endpoint", RECORD,
                "discv5_copy", "discv5_zero")
INIT_SITES = {"arm64": (52, 64, 92, 100, 120, 204, 244, 268, 280, 288, 308, 320),
              "x86_64": (36, 48, 78, 89, 111, 211, 262, 292, 304, 312, 333, 346),
              "riscv64": (50, 60, 80, 86, 102, 194, 236, 260, 270, 276, 292, 304)}
INIT_SIZE = {"arm64": 360, "x86_64": 371, "riscv64": 346}
INIT_POOL_DISTANCE = {"arm64": 3744, "x86_64": 3952, "riscv64": 3280}
INIT_EDGES = ("stage", "publicKey", "secret", "decompress", "hash", "reseed", "identity",
              "publicEntry", "endpoint", "build", "publish", "clear")
INIT_HASHES = {
    "arm64": ("e0ce45e4d57c7e39f467678b3602238e13f02bc7a2e8e7de7c490be701b581a8",
              "33afb004c285598a73c6c3cf4e0e60d56c5d3e8b0a4cddc6309592dd60134e79"),
    "x86_64": ("8231eeb083ffe8cbd87ba278cc34889d3287f7db2cdaa9ba740ea164b80bb920",
               "7dcf91e01732fb3d4fe5b8a4b4e00852ed919e5d6c8fe1605558308c6d16631e"),
    "riscv64": ("fd48af2c3d619c635b893737dc7bf0bee825e8bcac941bd964ad9aa552acb5e8",
                "276f83bf018a97a1257e13ba9502fe571d0f04f6c92f2b026df032a2d28246bd"),
}


def init_registration(isa):
    arch = isa.upper()
    calls = []
    for (index, part), digest in zip(((1, "Key"), (3, "Expand")), INIT_HASHES[isa], strict=True):
        calls.append({"symbol": INIT_CALLEES[index], "offset": INIT_SITES[isa][index], "abi": ABI[isa],
                      "module": f"ImportedProofs.Secp256k1Sign.Init{part}Access{arch}",
                      "theorem": f"Discv5.Init.{arch}.{part}Site.pair",
                      "publicTheorem": f"Discv5.Init.{arch}.Resources.pair", "textSHA256": digest})
    return {"function": INIT, "isa": isa, **({"macosSymbol": "_" + INIT} if isa != "riscv64" else {}),
            "profile": "position-independent-core-imported-call",
            "entryAlignment": 1 if isa == "x86_64" else 4, "executableExtent": INIT_SIZE[isa],
            "localCalls": [{"function": name, "offset": pc}
                           for name, pc in zip(INIT_CALLEES, INIT_SITES[isa], strict=True)
                           if name.startswith("discv5_")],
            "importedCall": {"repository": "asm-crypto", "revision": PIN, "calls": calls},
            "document": "node.md", "expectedModule": f"Requirements.Discv5Init{arch}",
            "requirements": f"{arch}.{INIT}.requirements", "proofModule": f"Equal.Discv5Init{arch}"}


WHO = "discv5_on_whoareyou"
WHO_EDGES = ("findRequest", "drawKey", "publicKey", "copyLocal", "copyRemote", "derive", "sign",
             "copyPoint", "install", "drawIV", "copyId", "storeCounter", "drawTail", "copyRecord",
             "message", "encode", "send", "copyNonce", "resend")


def who_registration(isa):
    arch = isa.upper()
    size, sites = NODE_WRAPPERS[WHO][isa]
    children = NODE_WRAPPERS[WHO]["callees"]
    imported = {"symbol": children[2], "offset": sites[2], "abi": ABI[isa],
                "module": f"ImportedProofs.Secp256k1Sign.WhoKey{arch}",
                "theorem": f"Discv5.OnWhoareyou.{arch}.key_pair",
                "publicTheorem": f"Discv5.OnWhoareyou.{arch}.Resources.pair",
                "textSHA256": INIT_HASHES[isa][0]}
    return {"function": WHO, "isa": isa, "profile": "position-independent-core-imported-call",
            "entryAlignment": 1 if isa == "x86_64" else 4, "executableExtent": size,
            "localCalls": [{"function": name, "offset": pc}
                           for name, pc in zip(children, sites, strict=True) if name.startswith("discv5_")],
            "importedCall": {"repository": "asm-crypto", "revision": PIN, "calls": [imported]},
            "document": "node.md", "expectedModule": f"Requirements.Discv5OnWhoareyou{arch}",
            "requirements": f"{arch}.{WHO}.requirements", "proofModule": f"Equal.Discv5OnWhoareyou{arch}"}


def key_relocation(isa, system, caller, leaf):
    name = ("_" if system == "macos" else "") + leaf["symbol"]
    if (isa, system) == ("x86_64", "linux"):
        name += "-0x4"
    return {"offset": archive_site(isa, caller, leaf["offset"]) + int(isa == "x86_64"),
            "type": TYPES[isa][system], "symbol": name}


def key_receipts(build, expected, models, isa, verified, caller):
    claim = signing_claim(isa, caller)
    require(expected == models[isa, caller + "." + archive_layout(isa, "linux")],
            f"{isa}: wrong {caller} requirements image")
    result = {}
    for target, checked in verified.items():
        system = target.split("-")[0]
        archive = build / target / "libasm-discv5.a"
        evidence = archive_evidence(archive, isa, system, models, caller)
        require(evidence["sha256"] == checked["archive"], f"{target}: inconsistent archive")
        imports = {leaf["symbol"]: {"archive": key_relocation(isa, system, caller, leaf)}
                   for leaf in claim["importedCall"]["calls"]}
        record = {"profile": f"{system}-{ABI[isa]}-position-independent-core-imported-call",
                  "loadMapping": ("linked ELF address" if isa == "riscv64" else "linked virtual address plus loader slide"),
                  "symbol": caller, "nativeSymbol": claim.get("macosSymbol", caller) if system == "macos" else caller,
                  "archive": evidence, "importedCalls": imports}
        if caller == INIT:
            record["poolBytes"] = models[isa, INIT + ".pool"].hex()
        for kind in ("node", "runner"):
            row = checked[kind]
            symbols = row["symbols"]
            owner = symbols[caller]
            pc = owner["entry"]
            code = models[isa, caller + "." + owner["layout"]]
            width = 5 if isa == "x86_64" else 4
            local = {}
            sites, children = ((INIT_SITES[isa], INIT_CALLEES) if caller == INIT else
                               (NODE_WRAPPERS[WHO][isa][1], NODE_WRAPPERS[WHO]["callees"]))
            for site, name in zip(sites, children, strict=True):
                call = {"instruction": hex(pc + site), "destination": hex(owner["calls"][site]),
                        "callEncoding": code[site:site+width].hex()}
                if name in imports:
                    imports[name][kind] = {**call, "provider": symbols[name]}
                else:
                    local[site] = call
            record[kind] = {"sha256": row["executable"], "address": hex(pc), "length": claim["executableExtent"],
                            "bytes": code.hex(), "layout": owner["layout"], "localBindings": local}
            if caller == INIT:
                record[kind]["pool"] = hex(owner["pool"])
        check_key_receipt(target, record, claim["importedCall"])
        result[target] = record
    return result


def check_key_receipt(target, record, spec):
    system, isa = target.split("-")
    caller = record["symbol"]
    require(caller in (INIT, WHO), f"{target}: unknown public key caller")
    claim = signing_claim(isa, caller)
    require(spec == claim["importedCall"] and
            record["nativeSymbol"] == (claim.get("macosSymbol", caller) if system == "macos" else caller),
            f"{target}: unregistered {caller} binding")
    local = {c["offset"] for c in claim["localCalls"]}
    archive = record["archive"]
    raw_size = claim["executableExtent"]
    if isa == "riscv64":
        raw_size = 396 if caller == INIT else raw_size + 4 * len(WHO_EDGES)
    require(archive["length"] == raw_size == len(bytes.fromhex(archive["bytes"])) and
            set(map(int, archive["localBindings"])) == local, f"{target}: incomplete {caller} archive")
    imports = record["importedCalls"]
    require(set(imports) == {leaf["symbol"] for leaf in spec["calls"]} and
            (caller != INIT or len(bytes.fromhex(record["poolBytes"])) == 33),
            f"{target}: incomplete {caller} imports or pool")
    for kind in ("node", "runner"):
        row = record[kind]
        pc, code = int(row["address"], 16), bytes.fromhex(row["bytes"])
        layout = ("windows" if system == "windows" else system + "Node" if kind == "node"
                  else "linuxRunner" if isa == "riscv64" else "unixRunner")
        sites = {int(site): call for site, call in row["localBindings"].items()}
        require(row["layout"] == layout and row["length"] == claim["executableExtent"] and
                len(code) == claim["executableExtent"] + (2 if isa == "riscv64" else 0) and
                pc % claim["entryAlignment"] == 0 and
                (caller != INIT or row["pool"] == hex(pc - INIT_POOL_DISTANCE[isa])) and
                set(sites) == local and len(sites) == len(row["localBindings"]), f"{target}/{kind}: wrong {caller} image")
        for leaf in spec["calls"]:
            item = imports[leaf["symbol"]]
            call = item[kind]
            provider = call["provider"]
            require(set(item) == {"archive", "node", "runner"} and
                    item["archive"] == key_relocation(isa, system, caller, leaf) and
                    provider["sha256"] == leaf["textSHA256"] and provider["size"] > 0 and
                    call["destination"] == hex(provider["entry"]), f"{target}: wrong {caller} provider")
            sites[leaf["offset"]] = call
        for site, call in sites.items():
            data = bytes.fromhex(call["callEncoding"])
            require(data == code[site:site+len(data)] and call["instruction"] == hex(pc + site) and
                    call["destination"] == hex(call_target(isa, pc + site, data)),
                    f"{target}/{kind}: incorrect {caller} call at {site:#x}")


def key_bindings(target, record):
    system, isa = target.split("-")
    caller = record["symbol"]
    scope = ("Discv5.Init." if caller == INIT else "Discv5.OnWhoareyou.") + isa.upper()
    sites, edges = ((INIT_SITES[isa], INIT_EDGES) if caller == INIT else
                    (NODE_WRAPPERS[WHO][isa][1], WHO_EDGES))
    offset = "callOffset" if caller == WHO and isa == "riscv64" else "site"
    if isa == "riscv64":
        fmt = ""
    elif caller == WHO and isa == "arm64":
        fmt = {"windows": " true false", "macos": " false true", "linux": " false false"}[system]
    elif caller == WHO:
        fmt = " false" if system == "linux" else " true"
    elif isa == "arm64":
        fmt = " true" if system == "windows" else " false"
    else:
        fmt = {"windows": " true false", "macos": " true true", "linux": " false false"}[system]
    raw = list(bytes.fromhex(record["archive"]["bytes"]))
    yield f"example : {scope}.archiveBytes{fmt} = {raw} := by decide +kernel"
    if caller == INIT:
        yield f"example : Discv5.Init.labels = {list(bytes.fromhex(record['poolBytes']))} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        base, layout = int(row["address"], 16), row["layout"]
        yield f"example : {scope}.bytes .{layout} = {list(bytes.fromhex(row['bytes']))} := by decide +kernel"
        if caller == INIT:
            yield f"example : {scope}.poolDistance = {base - int(row['pool'], 16)} := by decide +kernel"
        calls = {int(pc): binding for pc, binding in row["localBindings"].items()}
        for leaf in signing_claim(isa, caller)["importedCall"]["calls"]:
            calls[leaf["offset"]] = record["importedCalls"][leaf["symbol"]][kind]
        for site, edge in zip(sites, edges, strict=True):
            dest = int(calls[site]["destination"], 16)
            yield (f"example : {scope}.{offset} .{edge} = {site} ∧ "
                   f"{scope}.targetOffset .{layout} .{edge} = ({dest - base} : Int) := by decide +kernel")
        if isa == "riscv64":
            yield f"example : {scope}.linkedAddress .{layout} = {base:#x}#64 := by decide +kernel"


def check_init_object(archive, isa, system, table, base, text, relocs, models):
    start = address(table, system, INIT)
    code = models[isa, f"{INIT}.{archive_layout(isa, system)}"]
    size = 396 if isa == "riscv64" else INIT_SIZE[isa]
    require(start >= base and len(code) == size and text[start-base:start-base+size] == code,
            f"{archive}: different Init object")
    labels = models[isa, INIT + ".pool"]
    pool = start - (3666 if isa == "riscv64" else INIT_POOL_DISTANCE[isa])
    require(pool >= base and len(labels) == 33 and text[pool-base:pool-base+33] == labels,
            f"{archive}: different Init literal pool")
    wanted = []
    if isa == "riscv64":
        wanted.extend(((76, "R_RISCV_BRANCH", 358), (168, "R_RISCV_BRANCH", 174),
                       (186, "R_RISCV_BRANCH", 192), (320, "R_RISCV_RVC_BRANCH", 358),
                       (394, "R_RISCV_ALIGN", "*ABS*+0xe")))
        for site, delta in ((240, 0), (250, 2), (270, 24)):
            wanted.extend(((site, "R_RISCV_PCREL_HI20", pool + delta - start),
                           (site + 4, "R_RISCV_PCREL_LO12_I", site),
                           (site, "R_RISCV_RELAX", "*ABS*"), (site + 4, "R_RISCV_RELAX", "*ABS*")))
    if isa == "x86_64" and system == "macos":
        for site, delta in ((246, 0), (273, 24)):
            wanted.append((site, "X86_64_RELOC_SIGNED", "_discv5_enr_decode"))
            addend = int.from_bytes(code[site:site+4], "little", signed=True)
            require(address(table, system, "discv5_enr_decode") + addend == pool + delta,
                    f"{archive}: wrong Init literal addend")
    for i, (site, name) in enumerate(zip(INIT_SITES[isa], INIT_CALLEES, strict=True)):
        if isa == "riscv64":
            site += 4 * i
            wanted.append((site, "R_RISCV_RELAX", "*ABS*"))
        elif not name.startswith("crypto_") and (system == "linux" or (system == "macos" and isa == "arm64")):
            width = 5 if isa == "x86_64" else 4
            target = call_target(isa, start + site, code[site:site+width])
            require(target == TOOLS["symbol_address"](table, name), f"{archive}: wrong Init call to {name}")
            continue
        if name.startswith("crypto_"):
            if system == "macos":
                name = "_" + name
            if system == "linux" and isa == "x86_64":
                name += "-0x4"
        wanted.append((site + int(isa == "x86_64"), TYPES[isa][system], name))
    actual = []
    for pc, kind, dest in relocs:
        require(not pool <= pc < pool + 33, f"{archive}: relocation in Init literal pool")
        if start <= pc < start + size:
            if kind in ("R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_PCREL_HI20", "R_RISCV_PCREL_LO12_I"):
                label, _, addend = dest.partition("+")
                dest = TOOLS["symbol_address"](table, label) + int(addend or "0", 0) - start
            actual.append((pc - start, kind, dest))
    require(sorted(wanted) == sorted(actual), f"{archive}: wrong Init relocations")


def check_init_link(binary, isa, system, layout, table, read, models):
    start = address(table, system, INIT)
    code = models[isa, f"{INIT}.{layout}"]
    require(len(code) == INIT_SIZE[isa] + (2 if isa == "riscv64" else 0) and
            read(start, len(code)) == code, f"{binary}: different Init code or fetch suffix")
    if isa == "riscv64":
        require(start == {"linuxNode": 0x42580, "linuxRunner": 0x467c0}[layout],
                f"{binary}: wrong Init address")
    pool = start - INIT_POOL_DISTANCE[isa]
    require(read(pool, 33) == models[isa, INIT + ".pool"], f"{binary}: different Init literal pool")
    TOOLS["check_linked_mapping"](binary, system, start, len(code))
    TOOLS["check_linked_mapping"](binary, system, pool, 33)
    calls = {}
    width = 5 if isa == "x86_64" else 4
    for site, name in zip(INIT_SITES[isa], INIT_CALLEES, strict=True):
        dest = call_target(isa, start + site, code[site:site+width])
        expected = (address(table, system, name) if name.startswith("crypto_")
                    else TOOLS["symbol_address"](table, name))
        require(dest == expected, f"{binary}: Init misses {name} at {site:#x}")
        calls[site] = dest
    return dict(entry=start, layout=layout, size=len(code), sha256=sha256(code).hexdigest(),
                pool=pool, calls=calls)


NODE_WRAPPERS = {
    "discv5_on_whoareyou": {
        "callees": (
            "discv5_request_find",
            "discv5_random",
            "crypto_secp256k1_public_key",
            "discv5_copy",
            "discv5_copy",
            "discv5_derive_keys",
            "discv5_id_sign",
            "discv5_copy",
            "discv5_session_put",
            "discv5_random",
            "discv5_copy",
            "discv5_store_be",
            "discv5_random",
            "discv5_copy",
            "discv5_request_message",
            "discv5_packet_encode",
            "discv5_send_packet",
            "discv5_copy",
            "discv5_requests_resend",
        ),
        "arm64": (584, (36, 84, 104, 128, 140, 176, 216, 240, 272, 308, 324, 340, 356, 416, 428, 488, 504, 520, 552)),
        "x86_64": (608, (24, 77, 96, 126, 142, 175, 217, 251, 277, 314, 333, 353, 371, 450, 461, 520, 537, 556, 588)),
        "riscv64": (540, (34, 78, 102, 128, 138, 178, 210, 236, 268, 292, 308, 320, 332, 386, 394, 454, 466, 480, 506)),
        "branches": (
            (38, "BRANCH", 510),
            (50, "BRANCH", 510),
            (106, "BRANCH", 510),
            (182, "BRANCH", 510),
            (214, "BRANCH", 510),
            (366, "BRANCH", 390),
            (458, "RVC_BRANCH", 510),
        ),
    },
    "discv5_on_datagram": {
        "callees": (
            "discv5_copy",
            "discv5_copy",
            "discv5_packet_decode",
            "discv5_on_message_packet",
            "discv5_on_whoareyou",
            "discv5_on_handshake",
        ),
        "arm64": (244, (48, 116, 136, 188, 204, 212)),
        "x86_64": (223, (33, 104, 127, 183, 196, 203)),
        "riscv64": (222, (44, 108, 126, 170, 182, 188)),
        "branches": (
            (54, "BRANCH", 66),
            (130, "RVC_BRANCH", 192),
            (166, "BRANCH", 176),
            (174, "RVC_JUMP", 192),
            (178, "BRANCH", 188),
            (186, "RVC_JUMP", 192),
        ),
    },
    "discv5_step": {
        "callees": (
            "discv5_owned_key",
            "discv5_reseed",
            "discv5_on_datagram",
            "discv5_on_add_node",
            "discv5_lookup_start",
            "discv5_record_change",
            "discv5_timers",
            "discv5_wakeup",
        ),
        "arm64": (708, (380, 536, 600, 616, 636, 652, 664, 672)),
        "x86_64": (725, (406, 581, 642, 655, 672, 685, 695, 703)),
        "riscv64": (560, (300, 422, 470, 482, 498, 510, 518, 524)),
        "branches": (
            (46, "BRANCH", 530),
            (70, "BRANCH", 358),
            (80, "BRANCH", 530),
            (90, "BRANCH", 530),
            (98, "BRANCH", 530),
            (102, "BRANCH", 530),
            (112, "BRANCH", 162),
            (120, "BRANCH", 530),
            (132, "BRANCH", 530),
            (140, "BRANCH", 530),
            (150, "BRANCH", 348),
            (156, "BRANCH", 348),
            (160, "RVC_JUMP", 530),
            (164, "BRANCH", 188),
            (170, "BRANCH", 530),
            (182, "BRANCH", 530),
            (186, "RVC_JUMP", 348),
            (190, "BRANCH", 204),
            (198, "BRANCH", 530),
            (202, "RVC_JUMP", 348),
            (206, "BRANCH", 246),
            (214, "BRANCH", 530),
            (224, "BRANCH", 234),
            (230, "BRANCH", 530),
            (240, "BRANCH", 530),
            (244, "RVC_JUMP", 348),
            (248, "BRANCH", 314),
            (256, "BRANCH", 530),
            (264, "BRANCH", 530),
            (270, "BRANCH", 530),
            (282, "BRANCH", 530),
            (290, "BRANCH", 530),
            (308, "BRANCH", 530),
            (312, "RVC_JUMP", 348),
            (316, "BRANCH", 330),
            (324, "BRANCH", 530),
            (328, "RVC_JUMP", 348),
            (332, "BRANCH", 530),
            (338, "BRANCH", 530),
            (344, "BRANCH", 530),
            (356, "RVC_JUMP", 68),
            (370, "BRANCH", 530),
            (382, "BRANCH", 530),
            (394, "BRANCH", 400),
            (444, "BRANCH", 516),
            (466, "BRANCH", 476),
            (474, "RVC_JUMP", 444),
            (478, "BRANCH", 488),
            (486, "RVC_JUMP", 444),
            (490, "BRANCH", 504),
            (502, "RVC_JUMP", 444),
            (506, "BRANCH", 444),
            (514, "RVC_JUMP", 444),
        ),
    },
}

NODE_EXPORTS = {"discv5_step", "discv5_packet_decode", "discv5_packet_encode",
                "discv5_derive_keys", "discv5_id_sign", "crypto_secp256k1_public_key"}


def node_symbol(system, name):
    return "_" + name if system == "macos" and name in NODE_EXPORTS else name


DATAGRAM = "discv5_on_datagram"
STEP = "discv5_step"
DIRECT_NODES = {
    DATAGRAM: ("OnDatagram", ("copyEndpoint", "copyPacket", "packetDecode", "messagePacket", "whoareyou", "handshake")),
    STEP: ("Step", ("ownedKey", "reseed", "datagram", "addNode", "lookup", "change", "timers", "wakeup")),
}


def node_registration(isa, caller):
    module, _ = DIRECT_NODES[caller]
    arch = isa.upper()
    spec = NODE_WRAPPERS[caller]
    size, sites = spec[isa]
    return {
        "function": caller, "isa": isa, "profile": "position-independent-core-direct-call",
        "entryAlignment": 1 if isa == "x86_64" else 4,
        "executableExtent": size,
        "localCalls": [{"function": name, "offset": site}
                       for name, site in zip(spec["callees"], sites, strict=True)],
        "document": "node.md",
        "expectedModule": f"Requirements.Discv5{module}{arch}",
        "requirements": f"{arch}.{caller}.requirements",
        "proofModule": f"Equal.Discv5{module}{arch}",
    }


def node_bindings(caller, target, record):
    module, edges = DIRECT_NODES[caller]
    system, isa = target.split("-")
    scope = f"Discv5.{module}.{isa.upper()}"
    fmt = ""
    if isa == "arm64" and caller == STEP:
        fmt = " true" if system == "windows" else " false"
    elif isa == "arm64":
        fmt = {"windows": " true false", "macos": " false true", "linux": " false false"}[system]
    elif isa == "x86_64":
        fmt = " false" if system == "linux" else " true"
    raw = list(bytes.fromhex(record["archive"]["bytes"]))
    yield f"example : {scope}.archiveBytes{fmt} = {raw} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        if caller == STEP:
            profile = row["stack"]
            frames = [tuple(x) for x in profile["frames"]]
            yield (f"example : {scope}.stackProfile.calls = {frames} ∧ "
                   f"{scope}.stackProfile.limit = {profile['peak']} := by decide +kernel")
        base, layout = int(row["address"], 16), row["layout"]
        yield f"example : {scope}.bytes .{layout} = {list(bytes.fromhex(row['bytes']))} := by decide +kernel"
        calls = {int(pc): binding for pc, binding in row["localBindings"].items()}
        for site, edge in zip(NODE_WRAPPERS[caller][isa][1], edges, strict=True):
            dest = int(calls[site]["destination"], 16)
            yield (f"example : {scope}.site .{edge} = {site} ∧ "
                   f"{scope}.targetOffset .{layout} .{edge} = ({dest - base} : Int) := by decide +kernel")
        if isa == "riscv64":
            yield f"example : {scope}.linkedAddress .{layout} = {base:#x}#64 := by decide +kernel"


def node_receipts(build, expected, models, isa, verified, caller):
    """Bind the reviewed caller and every local edge to the checked node and runner."""
    claim = node_registration(isa, caller)
    size, sites = NODE_WRAPPERS[caller][isa]
    require(expected == models[isa, caller + "." + archive_layout(isa, "linux")],
            f"{isa}: wrong {caller} requirements image")
    result = {}
    for target, checked in verified.items():
        system = target.split("-")[0]
        archive = build / target / "libasm-discv5.a"
        evidence = archive_evidence(archive, isa, system, models, caller)
        require(evidence["sha256"] == checked["archive"], f"{target}: inconsistent archive")
        record = {"profile": f"{system}-{ABI[isa]}-{claim['profile']}",
                  "loadMapping": "linked ELF address" if isa == "riscv64" else "linked virtual address plus loader slide",
                  "symbol": caller, "nativeSymbol": node_symbol(system, caller), "archive": evidence}
        for kind in ("node", "runner"):
            row = checked[kind]
            owner = row["symbols"][caller]
            pc = owner["entry"]
            code = models[isa, caller + "." + owner["layout"]]
            require(owner["sha256"] == sha256(code).hexdigest() and
                    owner["size"] == len(code) == size + (2 if isa == "riscv64" else 0) and
                    pc % claim["entryAlignment"] == 0,
                    f"{target}/{kind}: incorrect {caller} image or address")
            calls = {int(k): v for k, v in owner["calls"].items()}
            require(set(calls) == set(sites), f"{target}/{kind}: incomplete {caller} call sites")
            local = {}
            for site in sites:
                encoding = code[site:site+(5 if isa == "x86_64" else 4)]
                require(call_target(isa, pc + site, encoding) == calls[site],
                        f"{target}/{kind}: wrong {caller} call at {site}")
                local[site] = {"instruction": hex(pc + site), "destination": hex(calls[site]),
                               "callEncoding": encoding.hex()}
            record[kind] = {"sha256": row["executable"], "address": hex(pc), "length": size,
                            "bytes": code.hex(), "layout": owner["layout"], "localBindings": local}
            if caller == STEP:
                binary = build / target / (kind + (".exe" if system == "windows" else ""))
                require(sha256(binary.read_bytes()).hexdigest() == row["executable"],
                        f"{target}/{kind}: executable changed before stack analysis")
                record[kind]["stack"] = STEP_STACK["stack_profile"](binary, isa, pc, calls)
        result[target] = record
    return result


def check_node_object(archive, isa, system, table, base, text, relocs, models, caller):
    info = NODE_WRAPPERS[caller]
    size, sites = info[isa]
    start = TOOLS["symbol_address"](table, node_symbol(system, caller))
    code = models[isa, caller + "." + archive_layout(isa, system)]
    require(len(code) == size + (4 * len(sites) if isa == "riscv64" else 0) and start >= base and
            text[start-base:start-base+len(code)] == code, f"{archive}: different {caller} archive bytes")
    wanted = []
    for index, (pc, child) in enumerate(zip(sites, info["callees"], strict=True)):
        name = node_symbol(system, child)
        if isa == "riscv64":
            pc += 4 * index
            wanted.append((pc, "R_RISCV_RELAX", "*ABS*"))
        elif ((system == "linux" and child not in NODE_EXPORTS) or
              (system == "macos" and isa == "arm64" and not child.startswith("crypto_"))):
            width = 5 if isa == "x86_64" else 4
            target = call_target(isa, start + pc, code[pc:pc+width])
            require(target == TOOLS["symbol_address"](table, name), f"{archive}: {caller} misses {child}")
            continue
        if system == "linux" and isa == "x86_64":
            name += "-0x4"
        wanted.append((pc + int(isa == "x86_64"), TYPES[isa][system], name))
    if isa == "riscv64":
        # Every earlier relaxed AUIPC/JALR pair contributes four extra object bytes.
        def unrelaxed(pc):
            return pc + 4 * sum(site < pc for site in sites)
        for pc, kind, target in info["branches"]:
            wanted.append((unrelaxed(pc), "R_RISCV_" + kind, unrelaxed(target)))
    actual = []
    for pc, kind, target in relocs:
        if start <= pc < start + len(code):
            if kind in ("R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"):
                label, _, addend = target.partition("+")
                target = TOOLS["symbol_address"](table, label) + int(addend or "0", 0) - start
            actual.append((pc - start, kind, target))
    require(sorted(wanted) == sorted(actual), f"{archive}: wrong {caller} relocations")


def check_node_link(binary, isa, system, layout, table, read, models, caller):
    info = NODE_WRAPPERS[caller]
    size, sites = info[isa]
    start = TOOLS["symbol_address"](table, node_symbol(system, caller))
    code = models[isa, f"{caller}.{layout}"]
    require(len(code) == size + (2 if isa == "riscv64" else 0) and
            read(start, len(code)) == code, f"{binary}: different {caller} instructions or fetch suffix")
    TOOLS["check_linked_mapping"](binary, system, start, len(code))
    width = 5 if isa == "x86_64" else 4
    calls = {}
    for pc, child in zip(sites, info["callees"], strict=True):
        dest = call_target(isa, start + pc, code[pc:pc+width])
        require(dest == TOOLS["symbol_address"](table, node_symbol(system, child)),
                f"{binary}: {caller} misses {child} at {pc:#x}")
        calls[pc] = dest
    return dict(entry=start, layout=layout, size=len(code), sha256=sha256(code).hexdigest(), calls=calls)


def archive_calls(archive, isa, system, models):
    section = "__text" if system == "macos" else ".text"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    require(members.count("discv5.o") == 1, f"{archive}: ambiguous core member")
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        table = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        relocs = TOOLS["text_relocations"](obj, section)
        base, text = TOOLS["text_bytes"](obj, section)
    if isa == "riscv64":
        check_riscv_sign_object(archive, table, base, text, relocs, models[isa, "discv5_id_sign.archive"])
    else:
        check_sign_object(archive, isa, system, table, base, text, relocs,
                          models[isa, f"discv5_id_sign.{system}.archive"])
    check_record_object(archive, isa, system, table, base, text, relocs,
                        models[isa, RECORD + "." + archive_layout(isa, system)])
    check_record_object(archive, isa, system, table, base, text, relocs,
                        models[isa, CHANGE + "." + archive_layout(isa, system)], CHANGE)
    check_init_object(archive, isa, system, table, base, text, relocs, models)
    for caller in NODE_WRAPPERS:
        check_node_object(archive, isa, system, table, base, text, relocs, models, caller)
    required = []
    placeholder = {"x86_64": "e800000000", "arm64": "00000094", "riscv64": "97000000e7800000"}[isa]
    for (name, op), (site, _) in zip(CALLERS, SITES[isa], strict=True):
        target = ("_" if system == "macos" else "") + "crypto_secp256k1_" + op
        if isa == "x86_64" and system == "linux":
            target += "-0x4"
        pc = address(table, system, name) + site
        off = pc - base
        require(off >= 0 and text[off:off + len(placeholder) // 2].hex() == placeholder,
                f"{archive}: unexpected curve call at {pc:#x}")
        required.append((pc + int(isa == "x86_64"), TYPES[isa][system], target))
        if isa == "riscv64":
            require(relocs.count((pc, "R_RISCV_RELAX", "*ABS*")) == 1, f"{archive}: missing relaxation")
    require(sorted(r for r in relocs if "crypto_secp256k1_" in r[2]) == sorted(required),
            f"{archive}: curve relocations differ")
    return required


def bind_curve(binary, isa, read, syms, images, pool, constants, bound):
    import check_secp256k1_projective_linked_images as point
    import check_secp256k1_point_affine_linked_images as affine

    def bind(name, targets, offsets=(), registers=(), tables=()):
        raw, pc = images[name], syms[name]
        if isa == "riscv64":
            suffix = bytes.fromhex("0100" if name == "crypto_secp256k1_mod_sub" else "1300")
            require(read(pc + len(raw), 2) == suffix, f"{binary}: wrong {name} fetch suffix")
            bound[name]["fetchSuffix"] = suffix.hex()
        code = point.chunks(binary, pc, raw, isa, "llvm-objdump")
        calls = point.calls(code, pc, isa)
        require([target for _, target in calls] == [syms[t] for t in targets],
                f"{binary}: wrong {name} child targets")
        literals = []
        for site, reg, table in zip(offsets, registers, tables, strict=True):
            address = point.literal_address(isa, raw, pc, site, reg)
            delta = address - pool
            require(0 <= delta and constants[delta:delta + len(table)] == table,
                    f"{binary}: {name} literal at {site:#x} misses the checked constant pool")
            literals.append((site, address))
        bound[name].update(calls=calls, literals=literals)

    for op in ("public_key", "ecdh", "decompress", "lift_x", "mul", "double", "add"):
        name = point.entry_symbol(op)
        require(len(images[name]) == point.SIZES[op][isa], f"{binary}: wrong {name} extent")
        tables = point.tables_for(op)
        regs = point.REGS[isa]
        if op == "lift_x":
            regs = point.LIFT_LITERALS[isa][1]
        elif op in ("public_key", "ecdh"):
            regs = point.PUBLIC_SITES[isa][1]
        bind(name, point.children_of(op), point.literal_sites(op, isa), regs[:len(tables)], tables)
    bind(affine.ENTRY, [affine.POW] + [affine.MUL] * 3,
         affine.LITERALS[isa], affine.REGS[isa], affine.TABLES)
    bind(affine.POW, [affine.MUL] * 2)
    for name in point.LEAVES:
        bind(name, ())


def linked(binary, isa, system, models, source, signer, hmac, key, finish):
    syms = signer.symbols(binary)
    table = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    images = {name: models[isa, name] for name in IMAGES}
    images.update(signer.child_images(source, isa))

    def read(pc, size):
        return signer.executable(binary, system, isa, pc, size)

    bound = {}
    for name, code in images.items():
        if name not in syms:
            syms[name] = address(table, system, name)
        pc = syms[name]
        require(pc % 16 == 0 and read(pc, len(code)) == code, f"{binary}: different image at {name}")
        bound[name] = {"entry": pc, "size": len(code), "sha256": sha256(code).hexdigest()}
    pool = syms[signer.PREFIX + "public_key"] + signer.PUBLIC_SITES[isa][4]
    constants = signer.constants()
    require(read(pool, len(constants)) == constants, f"{binary}: curve constants differ")
    bind_curve(binary, isa, read, syms, images, pool, constants, bound)
    bound["crypto_secp256k1_ecdh"]["pool"] = pool
    for op in ("sign", "verify"):
        name = signer.PREFIX + op
        pc = syms[name]
        body = images[name][:signer.SIZES[op][isa]]
        instructions = signer.chunks(binary, pc, body, isa, "llvm-objdump")
        signer.literal_references(isa, op, pc, instructions, pool)
        calls = signer.calls(instructions, pc, isa)
        require([dest for _, dest in calls] == [syms[s] for s in signer.expected_calls(op, isa)],
                f"{binary}: incorrect {op} destinations")
        bound[name]["calls"] = calls
    sites, suffix = hmac.layout(source, isa)
    hmac.verify_entry(isa, syms[signer.HMAC], images[signer.HMAC], key.modeled(source, isa, "entry"),
                      suffix, sites, syms)
    for helper, positions in ((key.KEY, [key.CALL_AT[isa]]),
                              (finish.FINISH, finish.layout(source, isa, "linux", "")[0])):
        for site in positions:
            require(key.call_target(isa, images[helper], site, syms[helper]) == syms["crypto_sha256"],
                    f"{binary}: incorrect SHA-256 destination in {helper}")
    for (name, op), (_, site) in zip(CALLERS, SITES[isa], strict=True):
        pc = address(table, system, name) + site
        insn = read(pc, 5 if isa == "x86_64" else 4)
        dest = syms[signer.PREFIX + op]
        require(key.call_target(isa, insn, 0, pc) == dest, f"{binary}: {name} misses {op}")
        edges = bound.setdefault(name, {"curveCalls": {}})["curveCalls"]
        edges[op] = {"site": pc, "instruction": insn.hex(), "target": dest}
    caller = "discv5_on_whoareyou"
    gate = models[isa, caller + ".draw"]
    site = bound[caller]["curveCalls"]["public_key"]["site"]
    resume = site + (5 if isa == "x86_64" else 4)
    require(read(resume, len(gate)) == gate, f"{binary}: invalid ephemeral rejection branch")
    bound[caller].update(drawReturn=resume, drawBranch=gate.hex())
    layout = ("windows" if system == "windows" else system + "Node" if binary.stem == "node"
              else "linuxRunner" if isa == "riscv64" else "unixRunner")
    built = check_record_link(binary, isa, system, layout, table, read, models)
    built["localCalls"] = {pc: dest for pc, dest in built["calls"].items()
                           if pc != record_registration(isa)["importedCall"]["offset"]}
    bound[RECORD].update(built)
    bound[CHANGE] = check_change_link(binary, isa, system, table, read, models)
    bound[INIT].update(check_init_link(binary, isa, system, layout, table, read, models))
    for owner in NODE_WRAPPERS:
        bound.setdefault(owner, {}).update(check_node_link(binary, isa, system, layout, table, read, models, owner))
    caller = "discv5_id_sign"
    start = address(table, system, caller)
    if isa == "riscv64":
        expected_pc = {"linuxNode": 0x42160, "linuxRunner": 0x463a0}[layout]
        require(start == expected_pc, f"{binary}: wrong IDSign load address")
    wrapper = models[isa, f"{caller}.{layout}"]
    require(read(start, len(wrapper)) == wrapper, f"{binary}: different IDSign wrapper or fetch padding")
    offsets, delta = LOCAL[isa]
    literal = b"discovery v5 identity proof"
    require(read(start + delta, len(literal)) == literal, f"{binary}: wrong IDSign domain separator")
    calls = {}
    for site, name in zip(offsets, ["discv5_copy"] * 4 + ["discv5_hash"], strict=True):
        target = key.call_target(isa, wrapper, site, start)
        require(target == TOOLS["symbol_address"](table, name), f"{binary}: wrong {name} call at {site}")
        calls[site] = target
    digests = {name: address(table, system, name) for name in ("crypto_sha256", "crypto_keccak256")}
    bound[caller].update(digests=digests, entry=start, layout=layout, localCalls=calls, domain=start + delta,
                         sha256=sha256(wrapper).hexdigest(), size=len(wrapper))
    return {"executable": sha256(binary.read_bytes()).hexdigest(), "symbols": bound}


def verifier_providers(build, isa, spec, checked, image, llvm, caller="discv5_id_verify"):
    """Attach the checked verifier graph to the exact native text and call site."""
    rows = []
    symbol = spec["symbol"]
    for target, artifacts in checked.items():
        require(target.endswith("-" + isa), f"{target}: wrong curve architecture")
        for kind in ("runner", "node"):
            name = kind + (".exe" if target.startswith("windows-") else "")
            path = build / target / name
            data = path.read_bytes()
            record = artifacts[kind]
            require(sha256(data).hexdigest() == record["executable"], f"{path}: changed image")
            symbols = record["symbols"]
            bound = symbols[symbol]
            base, text = image(path, llvm)
            file_offset = data.find(text)
            require(file_offset >= 0 and data.find(text, file_offset + 1) == -1,
                    f"{path}: ambiguous executable mapping")
            start = bound["entry"] - base
            end = start + bound["size"]
            require(0 <= start < end <= len(text) and
                    sha256(text[start:end]).hexdigest() == bound["sha256"] == spec["textSHA256"],
                    f"{path}: wrong verifier text")
            calls = symbols[caller]["curveCalls"]
            call = calls["verify"]
            require(call["target"] == bound["entry"], f"{path}: verifier target mismatch")
            closure = {k: v for k, v in symbols.items() if k.startswith("crypto_secp256k1_")}
            for routine, body in closure.items():
                offset = body["entry"] - base
                limit = offset + body["size"]
                require(0 <= offset < limit <= len(text) and
                        sha256(text[offset:limit]).hexdigest() == body["sha256"],
                        f"{path}: {routine} outside checked text")
            rows.append(dict(target=target, artifact=name, sha256=record["executable"],
                             mapped_text=[base, base + len(text)], file_offset=file_offset,
                             entry_offset=start, curve=closure, call=call))
            if caller == "discv5_enr_decode":
                rows[-1]["calls"] = calls
    return rows


def check_verifier_provider(provider, binding, spec):
    check_curve_call(provider, binding, spec, provider["call"])


def check_curve_call(provider, binding, spec, call):
    name = spec["symbol"]
    entry = int(binding["destination"], 16)
    body = provider["curve"][name]
    require(body["entry"] == entry and body["sha256"] == spec["textSHA256"],
            "curve receipt does not match pinned text")
    require(call == dict(site=int(binding["instruction"], 16), instruction=binding["callEncoding"], target=entry),
            "curve call is not the checked caller instruction")
    for suffix in ("lift_x", "point_mul", "point_add", "point_double", "point_affine",
                   "mod_pow", "mod_mul", "mod_add", "mod_sub"):
        child = provider["curve"]["crypto_secp256k1_" + suffix]
        begin, end = provider["mapped_text"]
        require(begin <= child["entry"] < child["entry"] + child["size"] <= end,
                f"{suffix} lies outside the checked executable")


def check(build, source, models, isa):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True).strip()
    require(git("rev-parse", "HEAD") == PIN and not git("status", "--porcelain", "--untracked-files=all"),
            "the supplier must be at the clean reviewed pin")
    require((ROOT / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-crypto {PIN}") == 1,
            "the crypto build pin differs")
    sys.path.insert(0, str(source / "tests/runner"))
    import check_secp256k1_sign_linked_images as signer
    import check_hmac_entry_linked_images as hmac
    import check_hmac_key_linked_images as key
    import check_hmac_finish_linked_images as finish
    records = {}
    for system in TYPES[isa]:
        directory = build / f"{system}-{isa}"
        archive = directory / "libasm-discv5.a"
        entry = {"archive": sha256(archive.read_bytes()).hexdigest(),
                 "relocations": archive_calls(archive, isa, system, models)}
        for exe in ("node", "runner"):
            binary = directory / (exe + (".exe" if system == "windows" else ""))
            entry[exe] = linked(binary, isa, system, models, source, signer, hmac, key, finish)
        records[directory.name] = entry
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("isa", choices=SITES)
    args = parser.parse_args()
    print(json.dumps(check(args.build.resolve(), args.source.resolve(), read_models(args.images), args.isa),
                     sort_keys=True))
