"""Bind the six derive_keys call sites and protocol literal to each checked build."""
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "lean/ImportedProofs"
HKDF = runpy.run_path(str(PROOFS / "Discv5HKDFExtract/check-linked.py"))
NAME = "discv5_derive_keys"
COPY = "discv5_copy"
SYMBOLS = ("crypto_secp256k1_ecdh", COPY, "crypto_hkdf_extract", COPY, COPY, "crypto_hkdf_expand")
SITES = {"arm64": (88, 140, 192, 232, 244, 308),
         "x86_64": (69, 123, 201, 262, 278, 378),
         "riscv64": (72, 112, 156, 198, 208, 260)}
EXTENTS = {"arm64": 368, "x86_64": 457, "riscv64": 334}
ABI = {"arm64": "aapcs64", "x86_64": "sysv-amd64", "riscv64": "rv64gc-lp64d"}
REVISION = "8d5954e13d12a42427acdfe4004679ca1c569168"
HASHES = {
    "arm64": ("218ae32c610b80b5220bc45f3c44e239bb44cf61ab1df49c674a48f3d0754919",
              "7abcb08cb9026a7c626267dee4061a6af5e8a495eb6b407294f19a420f4f7391",
              "f0ddd6c1f47d4ef3ce571b8c86d6bbc1dc1d35728ec498160875c3d470ee588f"),
    "x86_64": ("0e149a37939567ba09933a38dbeb5d20eba7feece541825a6317078c6b7b248b",
               "c0b786c18f94bd7a934b74e954bd140da1ea7432178a81d83ab676c9f413c02c",
               "aa3210dbc5cac60534769d421ef075dc9faa1d747010af5a62fdf16cf650356d"),
    "riscv64": ("a469c189696da2075edd57cd32535fa08c085a1807a1f5070393ae5d4df5aca2",
                "71c766e4d09d7e58f9198607e974a49672d63a0f200dff234daaa0eeb097b140",
                "d634dffea97d107ac903378eb0283b1a9ec88e1bfd9e210c321bec8d1e6e3907"),
}


def registration(isa):
    arch = isa.upper()
    proof = f"Discv5.DeriveKeys.{arch}"
    ecdh = f"Discv5.Imported.Secp256k1ECDH.{arch}"
    prefix = f"Proofs.Discv5DeriveKeys{arch}"
    expand = "ExpandSerial" if isa == "riscv64" else "ExpandResume"
    roots = [(0, f"ImportedProofs.Secp256k1ECDH.{arch}.Call", f"{ecdh}.Resources.call", f"{ecdh}.Call.public"),
             (2, prefix + "HashRun", f"{proof}.ExtractSite.invoke", f"{proof}.Success.extract_public"),
             (5, prefix + expand, f"{proof}.expand_execution", f"{proof}.Success.expand_public")]
    if isa in CURVE:
        roots[0] = (0, prefix + "Admission", f"{proof}.Entered.call", f"Discv5.DeriveKeys.Supplier.{arch}.paired_returns")
    calls = [{"symbol": SYMBOLS[i], "offset": SITES[isa][i], "abi": ABI[isa],
              "module": module, "theorem": theorem, "publicTheorem": public, "textSHA256": digest}
             for (i, module, theorem, public), digest in zip(roots, HASHES[isa], strict=True)]
    return {"function": NAME, "isa": isa, **({"macosSymbol": "_" + NAME} if isa != "riscv64" else {}),
            "profile": "position-independent-core-imported-call",
            "entryAlignment": 1 if isa == "x86_64" else 4, "executableExtent": EXTENTS[isa],
            "localCalls": [{"function": COPY, "offset": SITES[isa][i]} for i in (1, 3, 4)],
            "importedCall": {"repository": "asm-crypto", "revision": REVISION,
                             "replacement": "secp256k1-ecdh", "calls": calls},
            "document": "handshake.md", "expectedModule": f"Requirements.Discv5DeriveKeys{arch}",
            "requirements": f"{arch}.{NAME}.requirements", "proofModule": f"Equal.Discv5DeriveKeys{arch}"}


def archive_site(isa, site):
    return site + (4 * SITES[isa].index(site) if isa == "riscv64" else 0)


def relocations(isa, os_name):
    edges = tuple(zip(SITES[isa], SYMBOLS, strict=True))
    if isa == "riscv64":
        return [(archive_site(isa, site), kind, name) for site, symbol in edges
                for kind, name in (("R_RISCV_CALL_PLT", symbol), ("R_RISCV_RELAX", "*ABS*"))] + [
            (0x50, "R_RISCV_RVC_BRANCH", ".Ltmp73"), (0xc8, "R_RISCV_PCREL_HI20", ".Ltmp71"),
            (0xc8, "R_RISCV_RELAX", "*ABS*"), (0xcc, "R_RISCV_PCREL_LO12_I", ".Lpcrel_hi3"),
            (0xcc, "R_RISCV_RELAX", "*ABS*"), (0x142, "R_RISCV_RVC_JUMP", ".Ltmp74")]
    if isa == "arm64":
        kind = {"linux": "R_AARCH64_CALL26", "windows": "IMAGE_REL_ARM64_BRANCH26",
                "macos": "ARM64_RELOC_BRANCH26"}[os_name]
        return [(site, kind, ("_" if os_name == "macos" else "") + symbol)
                for site, symbol in edges if symbol != COPY or os_name == "windows"]
    if os_name == "macos":
        return [(0xfd, "X86_64_RELOC_SIGNED", "_discv5_packet_encode")] + [
            (site + 1, "X86_64_RELOC_BRANCH", symbol if symbol == COPY else "_" + symbol)
            for site, symbol in edges]
    if os_name == "linux":
        return [(site + 1, "R_X86_64_PLT32", symbol + "-0x4") for site, symbol in edges if symbol != COPY]
    return [(site + 1, "IMAGE_REL_AMD64_REL32", symbol) for site, symbol in edges]


def archive_model(isa, os_name, body):
    code = bytearray(body)
    if isa == "arm64" and os_name != "windows":
        linked = HKDF["modeled_caller"]("ARM64", "linuxNode")[0]
        for i in (1, 3, 4):
            site = SITES[isa][i]
            code[site:site + 4] = linked[site:site + 4]
    if isa == "x86_64" and os_name != "linux":
        for i in (1, 3, 4):
            site = SITES[isa][i]
            code[site + 1:site + 5] = bytes(4)
        if os_name == "macos":
            code[0xfd:0x101] = bytes.fromhex("f8020000")
    return bytes(code)


def check_archive(directory, expected, llvm, tools):
    os_name, isa = directory.name.split("-", 1)
    obj = directory / "discv5.o"
    archive = directory / "libasm-discv5.a"
    members = subprocess.check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines()
    if members.count(obj.name) != 1 or subprocess.check_output(
            [llvm / "llvm-ar", "p", archive, obj.name]) != obj.read_bytes():
        raise ValueError(f"{archive}: wrong derive_keys object")
    section = "__text" if os_name == "macos" else ".text"
    start, data = tools["text_bytes"](obj, section)
    symbols = subprocess.check_output([llvm / "llvm-nm", "-an", obj], text=True)

    def address(symbol):
        name, = re.findall(rf"^([0-9a-f]+) [tT] {re.escape(symbol)}$", symbols, re.M)
        return int(name, 16)

    entry = address(("_" if os_name == "macos" else "") + NAME)
    copy = address(COPY)
    size = EXTENTS[isa] + (24 if isa == "riscv64" else 0)
    code = data[entry - start:entry - start + size]
    if entry < start or len(code) != size or code != archive_model(isa, os_name, expected):
        raise ValueError(f"{archive}: wrong derive_keys archive image")
    relocs = tools["text_relocations"](obj, section)
    actual = sorted((pc - entry, kind, symbol.rstrip()) for pc, kind, symbol in relocs
                    if entry <= pc < entry + size)
    if actual != sorted(relocations(isa, os_name)):
        raise ValueError(f"{archive}: wrong derive_keys relocations {actual}")
    if isa == "riscv64":
        literal = address(".Ltmp71")
        if (address(".Ltmp73"), address(".Ltmp74"), address(".Lpcrel_hi3")) != (
                entry + 0x144, entry + 0x146, entry + 0xc8):
            raise ValueError(f"{archive}: wrong internal branch or label")
    elif isa == "x86_64" and os_name == "macos":
        literal = address("_discv5_packet_encode") + int.from_bytes(code[0xfd:0x101], "little", signed=True)
    else:
        literal = entry + HKDF["modeled_caller"](isa.upper(), "linuxNode")[3]
    if literal < start or data[literal - start:literal - start + 26] != b"discovery v5 key agreement" or any(
            pc < literal + 26 and literal < pc + tools["relocation_width"](kind, symbol)
            for pc, kind, symbol in relocs):
        raise ValueError(f"{archive}: wrong key agreement label")
    bindings = {}
    for index in (1, 3, 4):
        offset = SITES[isa][index]
        pc = entry + archive_site(isa, offset)
        if os_name == "linux" and isa != "riscv64" or (os_name, isa) == ("macos", "arm64"):
            if HKDF["branch_target"](start, data, pc, isa.upper()) != copy:
                raise ValueError(f"{archive}: wrong local copy target")
        bindings[offset] = {"instruction": hex(pc), "destination": hex(copy)}
    return {"sha256": sha256(archive.read_bytes()).hexdigest(), "address": hex(entry),
            "length": size, "bytes": code.hex(), "label": hex(literal), "localBindings": bindings,
            "localRelocations": [{"offset": i, "type": k, "symbol": n} for i, k, n in actual]}


def providers(build, supplier, llvm):
    """Authenticate the same artifacts through the full linked curve closure."""
    if not __debug__:
        raise RuntimeError("curve checks require Python assertions")
    checker = runpy.run_path(str(PROOFS / "Secp256k1ECDH/check_native.py"))
    with tempfile.TemporaryDirectory(prefix="derive-keys-") as temporary:
        images = Path(temporary) / "native"
        images.mkdir()
        entries = []
        for target in checker["multiply"].addition.TARGETS:
            (images / target).symlink_to((build / target).resolve(), target_is_directory=True)
            for kind in ("node", "runner"):
                name = kind + (".exe" if target.startswith("windows-") else "")
                digest = sha256((images / target / name).read_bytes()).hexdigest()
                entries.append(f"{digest}  native/{target}/{name}\n")
        manifest = images.parent / "executables.sha256"
        manifest.write_text("".join(entries))
        with redirect_stdout(sys.stderr):
            rows = checker["check"](images, manifest, supplier, llvm)
    return {(row["target"], row["artifact"]): row for row in rows}


CURVE = {
    "arm64": (268, 0x1940, 100, ((52, 0xa10), (160, 0xbf0), (172, 0x1370))),
    "x86_64": (317, 0x2228, 90, ((34, 3792), (179, 4384), (200, 7120))),
}


def check_curve(isa, curve):
    base = curve["entry"]
    size, pool, order, calls = CURVE[isa]
    if (curve["size"] != size or curve["pool"] != base + pool or base % 16
            or curve["textSHA256"] != HASHES[isa][0]
            or [tuple(pair) for pair in curve["literals"]] != [(order, base + pool + 104)]
            or [tuple(pair) for pair in curve["calls"]] != [(pc, base + delta) for pc, delta in calls]):
        raise ValueError(f"wrong {isa} ECDH code, call edges or constant pool")


def linked_curve(isa, checked, tools, path, target, kind):
    source = checked[target][kind]
    child = source["symbols"][SYMBOLS[0]]
    call = source["symbols"][NAME]["curveCalls"]["ecdh"]
    if call["target"] != child["entry"]:
        raise ValueError(f"{path}: incorrect ECDH destination")
    system = target.split("-")[0]
    start, body = tools["text_bytes"](path, "__text" if system == "macos" else ".text")
    tools["check_linked_mapping"](path, system, child["entry"], child["size"])
    tools["check_linked_mapping"](path, system, child["pool"], 400)
    curve = {**child, "target": target, "artifact": path.name, "textSHA256": child["sha256"],
             "sha256": source["executable"], "mapped_text": [start, start + len(body)]}
    check_curve(isa, curve)
    return curve


def check_registered(build, expected, tools, llvm, supplier, isa, verified=None):
    arch = isa.upper()
    models = HKDF["expected_images"](supplier / "lean/Models", arch)
    if isa in CURVE and not verified:
        raise ValueError("missing pinned ECDH images")
    native = providers(build, supplier, llvm) if isa not in CURVE else None
    specification = registration(isa)
    results = {}
    for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
        target = f"{system}-{isa}"
        archive = check_archive(build / target, expected, llvm, tools)
        imported = {row["symbol"]: {"textSHA256": row["textSHA256"]}
                    for row in specification["importedCall"]["calls"]}
        record = {"profile": f"{system}-{ABI[isa]}-{specification['profile']}",
                  "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                  "symbol": NAME, "nativeSymbol": ("_" if system == "macos" else "") + NAME,
                  "archive": archive, "importedCalls": imported}
        for kind in ("node", "runner"):
            name = kind + (".exe" if system == "windows" else "")
            path = build / target / name
            curve = (linked_curve(isa, verified, tools, path, target, kind) if isa in CURVE
                     else native[target, name])
            symbols, span, layout, digest, _, _, padding = HKDF["check_executable"](
                llvm, path, system, arch, kind, models)
            base = symbols[NAME]
            if (curve["sha256"] != sha256(path.read_bytes()).hexdigest() or tuple(curve["mapped_text"]) != span
                    or curve["entry"] != symbols[SYMBOLS[0]] or base % specification["entryAlignment"]):
                raise ValueError(f"{path}: mismatched provider or alignment")
            start, data = tools["text_bytes"](path, "__text" if system == "macos" else ".text")
            if (start, start + len(data)) != span:
                raise ValueError(f"{path}: divergent text views")
            body = data[base - start:base - start + EXTENTS[isa]]
            if sha256(body).hexdigest() != digest:
                raise ValueError(f"{path}: inconsistent wrapper bytes")
            width = 5 if isa == "x86_64" else 4
            local = {}
            for site, symbol in zip(SITES[isa], SYMBOLS, strict=True):
                address = symbols[symbol]
                binding = {"instruction": hex(base + site), "destination": hex(address),
                           "callEncoding": body[site:site + width].hex()}
                if symbol == COPY:
                    local[site] = binding
                    continue
                size = curve["size"] if symbol == SYMBOLS[0] else len(models[symbol][1])
                offset = address - start
                if sha256(data[offset:offset + size]).hexdigest() != imported[symbol]["textSHA256"]:
                    raise ValueError(f"{path}: wrong code for {symbol}")
                imported[symbol][kind] = {**binding, "sha256": curve["sha256"], "length": size}
                if isa in CURVE:
                    imported[symbol][kind]["bytes"] = data[offset:offset + size].hex()
            record[kind] = {"sha256": curve["sha256"], "address": hex(base), "length": len(body),
                            "layout": layout, "bytes": body.hex(), "localBindings": local,
                            "mapped_text": list(span), "curve": curve, "padding": padding,
                            "label": hex(base + HKDF["modeled_caller"](arch, layout)[3])}
        check_receipt(target, record)
        results[target] = record
    return results


def check_archive_receipt(isa, system, archive):
    """Undo linking and compare every recorded object byte, including relaxed calls."""
    body, sites, offsets, label, _ = HKDF["modeled_caller"](isa.upper(), "linuxNode")
    code = bytearray(body)
    copy = offsets[COPY]
    if isa == "riscv64":
        # The linker resolves the compressed branches and the low part of the label.
        code[76:78], code[298:300], code[194:196] = b"\x01\xe1", b"\x01\xa0", b"\x05\0"
        for site in reversed(sites):
            code[site:site + 4] = bytes.fromhex("97000000e7800000")
        copy, label = -0x1054, -0x54
    elif isa == "arm64":
        for site in sites:
            code[site:site + 4] = bytes.fromhex("00000094")
    else:
        for index in (0, 2, 5):
            site = sites[index]
            code[site + 1:site + 5] = bytes(4)
    entry = int(archive["address"], 16)
    if (entry % registration(isa)["entryAlignment"] or archive["length"] != len(code)
            or bytes.fromhex(archive["bytes"]) != archive_model(isa, system, code)
            or archive["label"] != hex(entry + label)):
        raise ValueError("incorrect derive_keys archive image or label")
    local = {int(site): edge for site, edge in archive["localBindings"].items()}
    if local != {site: {"instruction": hex(entry + archive_site(isa, site)), "destination": hex(entry + copy)}
                 for site, symbol in zip(sites, SYMBOLS, strict=True) if symbol == COPY}:
        raise ValueError("incorrect derive_keys archive copy binding")


def check_receipt(target, record):
    system, isa = target.split("-", 1)
    spec = registration(isa)
    imports = record["importedCalls"]
    archive = record["archive"]
    expected = [{"offset": i, "type": k, "symbol": n} for i, k, n in sorted(relocations(isa, system))]
    if set(imports) != set(SYMBOLS) - {COPY} or archive["localRelocations"] != expected:
        raise ValueError(f"{target}: incomplete derive_keys relocation evidence")
    check_archive_receipt(isa, system, archive)
    for leaf in spec["importedCall"]["calls"]:
        if imports[leaf["symbol"]]["textSHA256"] != leaf["textSHA256"]:
            raise ValueError(f"{target}: wrong recorded callee digest")
    for kind in ("node", "runner"):
        row = record[kind]
        layout = ("windows" if system == "windows" else system + "Node" if kind == "node"
                  else "linuxRunner" if isa == "riscv64" else "unixRunner")
        body, sites, offsets, label, _ = HKDF["modeled_caller"](isa.upper(), layout)
        base = int(row["address"], 16)
        curve = row["curve"]
        if isa in CURVE:
            check_curve(isa, curve)
        if (row["layout"] != layout or bytes.fromhex(row["bytes"]) != body or row["length"] != len(body)
                or row["label"] != hex(base + label) or tuple(sites) != SITES[isa]
                or row["sha256"] != curve["sha256"] or row["mapped_text"] != curve["mapped_text"]
                or curve["entry"] != base + offsets[SYMBOLS[0]] or curve["target"] != target
                or curve["artifact"] != kind + (".exe" if system == "windows" else "")):
            raise ValueError(f"{target}/{kind}: inconsistent derive_keys provider identity")
        local = {int(site): edge for site, edge in row["localBindings"].items()}
        if set(local) != {sites[i] for i in (1, 3, 4)}:
            raise ValueError(f"{target}/{kind}: missing copy edge")
        width = 5 if isa == "x86_64" else 4
        for site, symbol in zip(sites, SYMBOLS, strict=True):
            edge = local[site] if symbol == COPY else imports[symbol][kind]
            if isa in CURVE and symbol != COPY:
                code = bytes.fromhex(edge["bytes"])
                if len(code) != edge["length"] or sha256(code).hexdigest() != imports[symbol]["textSHA256"]:
                    raise ValueError(f"{target}/{kind}: wrong imported bytes for {symbol}")
            if (edge["instruction"] != hex(base + site) or edge["destination"] != hex(base + offsets[symbol])
                    or edge["callEncoding"] != body[site:site + width].hex()
                    or (symbol != COPY and (edge["sha256"] != row["sha256"] or edge["length"] <= 0))):
                raise ValueError(f"{target}/{kind}: wrong {symbol} binding at {site}")


def lean_bindings(target, record):
    system, isa = target.split("-", 1)
    prefix = f"Discv5.DeriveKeys.{isa.upper()}"
    if isa == "x86_64":
        fmt = {"linux": "elf", "windows": "coff", "macos": "macho"}[system]
        view = f"{prefix}.archiveFor .{fmt} .linuxNode"
    elif isa == "arm64":
        view = f"{prefix}.archive .linuxNode" if system == "windows" else f"{prefix}.unixArchive .linuxNode"
    else:
        view = f"{prefix}.archiveBytes"
    yield f"example : {view} = {list(bytes.fromhex(record['archive']['bytes']))} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        layout = row["layout"]
        base = int(row["address"], 16)
        yield f"example : {prefix}.bytes .{layout} = {list(bytes.fromhex(row['bytes']))} := by decide +kernel"
        for symbol, offset in zip((SYMBOLS[0], SYMBOLS[2], SYMBOLS[5]),
                                  ("ecdhOffset", "extractOffset", "expandOffset"), strict=True):
            destination = int(record["importedCalls"][symbol][kind]["destination"], 16)
            yield f"example : {prefix}.{offset} .{layout} = ({destination - base} : Int) := by decide +kernel"
        if isa == "arm64":
            for symbol, program in (
                (SYMBOLS[0], "Crypto.Secp256k1.ECDH.ARM64.imagesAt 0 .main"),
                (SYMBOLS[2], "Crypto.HMACSHA256.ARM64.programAt Crypto.HKDFSHA256.ARM64.extract 0"),
                (SYMBOLS[5], "Crypto.HMACSHA256.ARM64.programAt Crypto.HKDFSHA256.ARM64.expand 0"),
            ):
                code = list(bytes.fromhex(record["importedCalls"][symbol][kind]["bytes"]))
                yield f"example : ({program}).code = {code} := by decide +kernel"
            yield (f"example : (Crypto.Secp256k1.ECDH.ARM64.constants {row['curve']['entry']}).base"
                   f" = {row['curve']['pool']} := by decide +kernel")
        elif isa == "x86_64":
            for symbol, expression in (
                (SYMBOLS[0], "((Crypto.Secp256k1.ECDH.X86_64.family 0).bytes .main).flatMap Array.toList"),
                (SYMBOLS[2], "Crypto.HKDFSHA256.X86_64.extract.image.toList"),
                (SYMBOLS[5], "Crypto.HKDFSHA256.X86_64.expand.image.toList"),
            ):
                code = list(bytes.fromhex(record["importedCalls"][symbol][kind]["bytes"]))
                yield f"example : {expression} = {code} := by decide +kernel"
            yield (f"example : (Crypto.Secp256k1.ECDH.X86_64.constants {row['curve']['entry']}).base"
                   f" = {row['curve']['pool']} := by decide +kernel")
        for edge in row["localBindings"].values():
            delta = int(edge["destination"], 16) - base
            yield f"example : {prefix}.copyOffset = ({delta} : Int) := by decide +kernel"
        label = int(row["label"], 16) - base
        yield f"example : {prefix}.labelOffset = ({label} : Int) := by decide +kernel"
