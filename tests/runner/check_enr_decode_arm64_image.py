"""Check the linked A64 ENR decoder entry, its key table and direct calls."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
from struct import unpack_from
from subprocess import check_output

ROOT = Path(__file__).resolve().parents[2]
LOADER = runpy.run_path(str(ROOT / "lean/ImportedProofs/Discv5RLPDecode/validation/loader.py"))
SYMBOLS = {
    "zero": "discv5_zero",
    "rlpDecode": "rlp_decode",
    "loadBE": "discv5_load_be",
    "copy": "discv5_copy",
    "decompress": "crypto_secp256k1_decompress",
    "hash": "discv5_hash",
    "rlpHeader": "discv5_rlp_header",
    "verify": "crypto_secp256k1_verify",
}


def read_model(path):
    source = path.read_text()

    def body(name):
        return re.search(rf"^def {name} : [^\n]+ :=\n\s*\[([^\]]+)\]", source, re.M)[1]

    def numbers(name):
        return [int(value, 0) for value in re.findall(r"0x[0-9a-f]+|\b[0-9]+\b", body(name))]

    words = numbers("fixedWords")
    keys = bytes(numbers("keyTable"))
    sites = {
        int(offset, 16): SYMBOLS[callee]
        for offset, callee in re.findall(r"\((0x[0-9a-f]+), \.(\w+)\)", body("callSites"))
    }
    key_offset = int(re.search(r"^def keyTableOffset : Nat := (0x[0-9a-f]+)$", source, re.M)[1], 16)
    if key_offset != 4 * len(words):
        raise ValueError("key table does not follow the instruction extent")
    if set(sites) != {4 * i for i, word in enumerate(words) if word >> 26 == 0b100101}:
        raise ValueError("call sites differ from the BL instructions")
    return words, keys, sites, key_offset


def relocations(path, blob, platform, llvm):
    base = 0
    if platform == "linux":
        listing = check_output(
            [llvm / "llvm-readobj", "--relocations", "--dyn-relocations", "--dynamic-table", path], text=True
        )
        if "TEXTREL" in listing:
            raise ValueError(f"{path}: text relocations")
        pattern = r"^\s*0x([a-f0-9]+) R_"
    elif platform == "windows":
        listing = check_output([llvm / "llvm-readobj", "--coff-basereloc", path], text=True)
        pattern = r"Address: 0x([a-f0-9]+)"
        pe = unpack_from("<I", blob, 60)[0]
        base = unpack_from("<Q", blob, pe + 24 + 24)[0]
    else:
        headers = check_output([llvm / "llvm-objdump", "--macho", "--private-headers", path], text=True)
        if "LC_DYLD_CHAINED_FIXUPS" in headers:
            raise ValueError(f"{path}: unsupported chained fixups")
        listing = check_output(
            [llvm / "llvm-objdump", "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind", path],
            text=True,
        )
        pattern = r"^\s*__\S+\s+__\S+\s+0x([a-f0-9]+)"
    return [base + int(offset, 16) for offset in re.findall(pattern, listing, re.I | re.M)]


def linked_symbols(path, llvm):
    listing = check_output([llvm / "llvm-nm", "-an", path], text=True)
    wanted = set(SYMBOLS.values()) | {"discv5_enr_decode"}
    found = {}
    for address, name in re.findall(r"^([0-9a-f]+) [tT] _?(\w+)$", listing, re.M):
        if name in wanted:
            if name in found:
                raise ValueError(f"{path}: duplicate symbol {name}")
            found[name] = int(address, 16)
    if found.keys() != wanted:
        raise ValueError(f"{path}: missing symbols {sorted(wanted - found.keys())}")
    return found


def check(path, llvm, platform, model):
    words, keys, sites, key_offset = model
    blob = path.read_bytes()
    symbols = linked_symbols(path, llvm)
    entry = symbols["discv5_enr_decode"]
    start, text = LOADER["read_text"](llvm, path, "__text" if platform == "macos" else ".text")
    offset = entry - start
    native = text[offset:offset + key_offset + len(keys)]
    if len(native) != key_offset + len(keys) or native[key_offset:] != keys:
        raise ValueError(f"{path}: key table bytes differ")
    maps = tuple(LOADER["executable_mappings"](blob, platform, "ARM64"))
    LOADER["check_mapping"](blob, maps, entry, native)
    targets = []
    for i, expected in enumerate(words):
        pc = 4 * i
        actual = unpack_from("<I", native, pc)[0]
        if pc in sites:
            if actual >> 26 != 0b100101:
                raise ValueError(f"{path}: expected BL at {pc:#x}")
            immediate = actual & 0x3FFFFFF
            displacement = (immediate - (1 << 26) if immediate >> 25 else immediate) * 4
            target = entry + pc + displacement
            if target != symbols[sites[pc]]:
                raise ValueError(f"{path}: wrong target at {pc:#x}, expected {sites[pc]}")
            targets.append({"site": pc, "target": target, "symbol": sites[pc]})
        elif actual != expected:
            raise ValueError(f"{path}: word differs at {pc:#x}")
    for addr in relocations(path, blob, platform, llvm):
        if addr + 8 > entry and addr < entry + len(native):
            raise ValueError(f"{path}: loader fixup in the ENR image at {addr:#x}")
    return {
        "artifact": str(path),
        "sha256": sha256(blob).hexdigest(),
        "entry": entry,
        "key_table_offset": key_offset,
        "span": len(native),
        "calls": targets,
    }


MODEL = ROOT / "lean/Models/Discv5ENRDecodeARM64Image.lean"
RLP_REVISION = "9ce1f14875ff9ec3f92aac6b10294ab85a12ef33"
CRYPTO_REVISION = "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91"
EXTENT = 0x4b0
IMPORTS = [
    {"repository": "asm-rlp", "revision": RLP_REVISION, "symbol": "rlp_decode", "offset": 0x74,
     "module": "ImportedProofs.Discv5ENRDecode.ARM64RLPInput",
     "theorem": "Discv5.ENRDecode.ARM64.RLPEntry.replayDecode",
     "referenceTheorem": "Discv5.RLPDecode.Invocation.result_of_supplier",
     "textSHA256": "9167e0110935a18a5e4cfd57269a9fcef40f49264b9c466dbe370bbd9419f5a9"},
    {"repository": "asm-crypto", "revision": CRYPTO_REVISION, "symbol": "crypto_secp256k1_decompress",
     "offset": 0x3dc, "module": "ImportedProofs.Discv5ENRDecode.ARM64DecompressReplay",
     "theorem": "Discv5.ENRDecode.ARM64.replayDecompressor",
     "textSHA256": "d66d410de9da235c2ca85b71894c733dc0afe2639ea8cb84aa7534f4fc1094c9"},
    {"repository": "asm-crypto", "revision": CRYPTO_REVISION, "symbol": "crypto_secp256k1_verify",
     "offset": 0x478, "module": "ImportedProofs.Discv5ENRDecode.ARM64VerifyPublication",
     "theorem": "Discv5.ENRDecode.ARM64.replayVerifier",
     "textSHA256": "43e8b2daade65ef5081683afbbf3959f20dacc5c0307305114cc190c9b67b403"},
]
SPEC = {"abi": "aapcs64", "calls": IMPORTS}
LOCAL_CALLS = [{"function": symbol, "offset": site} for site, symbol in read_model(MODEL)[2].items()
               if symbol.startswith("discv5_")]


def archive_binding(directory, platform, expected, keys, sites, tools, arm64_calls, llvm):
    archive = directory / "libasm-discv5.a"
    obj = directory / "discv5.o"
    assert check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines().count(obj.name) == 1
    assert obj.read_bytes() == check_output([llvm / "llvm-ar", "p", archive, obj.name])
    section_name = "__text" if platform == "macos" else ".text"
    section, text = tools["text_bytes"](obj, section_name)
    symbols = check_output([llvm / "llvm-nm", "--defined-only", obj], text=True)
    def address(name):
        match, = re.findall(rf"^([0-9a-f]+) [Tt] _?{name}$", symbols, re.M)
        return int(match, 16)

    entry = address("discv5_enr_decode")
    offset = entry - section
    assert offset >= 0 and entry % 4 == 0
    body = bytes(text[offset:offset + EXTENT])
    assert len(body) == EXTENT and bytes(text[offset + EXTENT:offset + EXTENT + len(keys)]) == keys
    locations = [(a - entry, typ, sym) for a, typ, sym in tools["text_relocations"](obj, section_name)
                 if a < entry + EXTENT + len(keys) and a + tools["relocation_width"](typ, sym) > entry]
    reloc = {"macos": "ARM64_RELOC_BRANCH26", "linux": "R_AARCH64_CALL26",
             "windows": "IMAGE_REL_ARM64_BRANCH26"}[platform]
    prefix = "_" if platform == "macos" else ""
    expected_relocs = [(i, reloc, prefix + sym) for i, sym in sites.items()
                       if platform == "windows" or not sym.startswith("discv5_")]
    assert sorted(locations) == sorted(expected_relocs), (archive, locations)
    branches = arm64_calls(body, [{"offset": pos} for pos in sites])
    template = bytearray(body)
    local = {}
    for site, name in sites.items():
        if name.startswith("discv5_"):
            local[site] = {"instruction": hex(entry + site), "destination": hex(address(name))}
        if platform == "windows" or not name.startswith("discv5_"):
            assert branches[site] == site
        else:
            assert entry + branches[site] == address(name)
        template[site:site + 4] = bytes.fromhex("00000094")
    assert bytes(template) == expected
    return {"sha256": sha256(archive.read_bytes()).hexdigest(), "address": hex(entry),
            "length": EXTENT, "localBindings": local, "keys": keys.hex(),
            "localRelocations": [{"offset": i, "type": typ, "symbol": sym}
                                 for i, typ, sym in sorted(locations)]}


def provider_bindings(build, supplier, llvm):
    from contextlib import redirect_stdout
    from tempfile import TemporaryDirectory
    import sys

    verify = runpy.run_path(str(ROOT / "tests/runner/check_secp256k1_verify_native.py"))
    with TemporaryDirectory() as work:
        manifest = Path(work) / "checksums"
        rows = []
        for target in verify["decompress"].point_add.TARGETS:
            for kind in ("node", "runner"):
                name = kind + (".exe" if target.startswith("windows-") else "")
                checksum = sha256((build / target / name).read_bytes()).hexdigest()
                rows.append(f"{checksum}  {build.name}/{target}/{name}\n")
        manifest.write_text("".join(rows))
        with redirect_stdout(sys.stderr):
            proofs = verify["check"](build, manifest, supplier, llvm)
    return {(p["target"], p["artifact"]): p for p in proofs}


def check_registered(build, expected, tools, arm64_calls, llvm, supplier):
    if not __debug__:
        raise RuntimeError("ENR binding requires assertions")
    model = read_model(MODEL)
    words, keys, sites, extent = model
    assert extent == EXTENT and expected == b"".join(w.to_bytes(4, "little") for w in words)
    providers = provider_bindings(build, supplier, llvm)
    artifacts = {}
    for platform in ("linux", "macos", "windows"):
        target = platform + "-arm64"
        directory = build / target
        symbol = "discv5_enr_decode"
        record = {"profile": platform + "-aapcs64-position-independent-core-imported-call",
                  "loadMapping": "linked virtual addresses plus a single executable loader slide",
                  "symbol": symbol, "nativeSymbol": ("_" if platform == "macos" else "") + symbol,
                  "archive": archive_binding(directory, platform, expected, keys, sites, tools, arm64_calls, llvm)}
        imported = {}
        for leaf in IMPORTS:
            relocation, = [r for r in record["archive"]["localRelocations"] if r["offset"] == leaf["offset"]]
            imported[leaf["symbol"]] = {"archive": relocation, "textSHA256": leaf["textSHA256"]}
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if platform == "windows" else ""))
            row = check(path, llvm, platform, model)
            provider = providers[target, path.name]
            assert row["sha256"] == provider["sha256"]
            addresses = linked_symbols(path, llvm)
            assert addresses["crypto_secp256k1_verify"] == provider["mapped_text"][0] + provider["entry_offset"]
            assert addresses["crypto_secp256k1_decompress"] == provider["decompressAddress"]
            blob = path.read_bytes()
            start, text = LOADER["read_text"](llvm, path, "__text" if platform == "macos" else ".text")
            maps = tuple(LOADER["executable_mappings"](blob, platform, "ARM64"))
            edges = {}
            for edge in row["calls"]:
                pc = row["entry"] + edge["site"]
                edges[edge["site"]] = {"instruction": hex(pc), "destination": hex(edge["target"]),
                                       "callEncoding": text[pc - start:pc - start + 4].hex()}
            for leaf, size in zip(IMPORTS, (1320, 180, provider["size"]), strict=True):
                name = leaf["symbol"]
                base = addresses[name]
                chunk = text[base - start:base - start + size]
                assert base >= start and len(chunk) == size and sha256(chunk).hexdigest() == leaf["textSHA256"]
                LOADER["check_mapping"](blob, maps, base, chunk)
                assert not any(addr < base + size and addr + 8 > base
                               for addr in relocations(path, blob, platform, llvm))
                imported[name][kind] = {**edges[leaf["offset"]], "length": size, "sha256": row["sha256"]}
                if name == "rlp_decode":
                    row["rlpImage"] = chunk.hex()
            record[kind] = {**row, "length": EXTENT, "address": hex(row["entry"]), "keys": keys.hex(),
                            "provider": provider, "localBindings": {i: edges[i] for i, name in sites.items()
                                                                 if name.startswith("discv5_")}}
        record["importedCalls"] = imported
        check_receipt(target, record)
        artifacts[target] = record
    return artifacts


def check_receipt(target, record):
    imported = record["importedCalls"]
    _, keys, sites, _ = read_model(MODEL)
    if set(imported) != {leaf["symbol"] for leaf in IMPORTS}:
        raise ValueError(f"{target}: missing ENR imports")
    for kind in ("archive", "node", "runner"):
        row = record[kind]
        if row["length"] != EXTENT or row["keys"] != keys.hex():
            raise ValueError(f"{target}/{kind}: incomplete ENR code or key table")
    for leaf in IMPORTS:
        name, site = leaf["symbol"], leaf["offset"]
        evidence = imported[name]
        prefix = "_" if target.startswith("macos-") else ""
        reloc = evidence["archive"]
        typ = {"macos-arm64": "ARM64_RELOC_BRANCH26", "linux-arm64": "R_AARCH64_CALL26",
               "windows-arm64": "IMAGE_REL_ARM64_BRANCH26"}[target]
        if (evidence["textSHA256"] != leaf["textSHA256"]
                or reloc != {"type": typ, "symbol": prefix + name, "offset": site}
                or record["archive"]["localRelocations"].count(reloc) != 1):
            raise ValueError(f"{target}: incorrect ENR import {name}")
        for kind in ("node", "runner"):
            edge = evidence[kind]
            row = record[kind]
            provider = row["provider"]
            dst = int(edge["destination"], 16)
            pc = int(row["address"], 16) + site
            delta = dst - pc
            expected = (0x94000000 | ((delta >> 2) & 0x3ffffff)).to_bytes(4, "little")
            if (int(edge["instruction"], 16) != pc or delta % 4 or not -(1 << 27) <= delta < 1 << 27
                    or edge["callEncoding"] != expected.hex() or edge["sha256"] != row["sha256"]
                    or provider["sha256"] != row["sha256"] or provider["target"] != target
                    or provider["artifact"] != kind + (".exe" if target.startswith("windows-") else "")
                    or sites[site] != name or row["calls"].count({"site": site, "target": dst, "symbol": name}) != 1):
                raise ValueError(f"{target}/{kind}: incorrect linked ENR import {name}")
            if name == "rlp_decode":
                if edge["length"] != 1320 or sha256(bytes.fromhex(row["rlpImage"])).hexdigest() != leaf["textSHA256"]:
                    raise ValueError(f"{target}/{kind}: RLP image mismatch")
            elif name == "crypto_secp256k1_decompress":
                if edge["length"] != 180 or dst != provider["decompressAddress"]:
                    raise ValueError(f"{target}/{kind}: decompressor mismatch")
            elif edge["length"] != provider["size"] or dst != provider["mapped_text"][0] + provider["entry_offset"]:
                raise ValueError(f"{target}/{kind}: verifier mismatch")


def lean_bindings(record):
    result = []
    ns = "Discv5.ENRDecode.ARM64.Image"
    for kind in ("node", "runner"):
        row = record[kind]
        base = int(row["address"], 16)
        edges = {int(i): edge for i, edge in row["localBindings"].items()}
        edges.update({leaf["offset"]: record["importedCalls"][leaf["symbol"]][kind] for leaf in IMPORTS})
        sites = read_model(MODEL)[2]
        if set(edges) != set(sites):
            raise ValueError("incomplete ENR linked edges")
        for site, edge in sorted(edges.items()):
            word = int.from_bytes(bytes.fromhex(edge["callEncoding"]), "little")
            dst = int(edge["destination"], 16)
            callee, = [name for name, symbol in SYMBOLS.items() if symbol == sites[site]]
            result.extend((
                f"example : {ns}.callSites.lookup {site} = some .{callee} := by decide +kernel",
                f"example : {ns}.branchLinkWord ({base}#64 + {site}#64) {dst}#64 = {word}#32 := by decide +kernel",
                f"example : Arm64.decode {word}#32 = some (.bl ({dst}#64 - ({base}#64 + {site}#64))) := by decide +kernel",
            ))
        keys = ", ".join(map(str, bytes.fromhex(row["keys"])))
        result.append(f"example : {ns}.keyTable = [{keys}] := by decide +kernel")
        blob = bytes.fromhex(row["rlpImage"])
        words = ", ".join(str(unpack_from("<I", blob, i)[0]) for i in range(0, len(blob), 4))
        result.append(f"example : Rlp.ARM64.imageWords = #[{words}] := by decide +kernel")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--model", type=Path, default=ROOT / "lean/Models/Discv5ENRDecodeARM64Image.lean")
    args = parser.parse_args()
    model = read_model(args.model)
    receipts = []
    for platform in ("linux", "macos", "windows"):
        for name in ("node", "runner"):
            suffix = ".exe" if platform == "windows" else ""
            executable = args.build / f"{platform}-arm64" / (name + suffix)
            receipts.append(check(executable, args.llvm, platform, model))
    args.receipt.write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    main()
