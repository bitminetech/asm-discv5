"""Bind the Linux RV64 ENR decoder before and after linker relaxation."""

from hashlib import sha256
from pathlib import Path
import re
import runpy
from subprocess import check_output

HERE = Path(__file__).parent
SHARED = runpy.run_path(str(HERE / "check_enr_decode_arm64_image.py"))
IDENTITY = runpy.run_path(str(HERE / "check_id_verify_nonarm.py"))
SIGNING = runpy.run_path(str(HERE / "check_signing_images.py"))
LOADER = SHARED["LOADER"]
EXTENT = 1036
ARCHIVE_EXTENT = 1096
KEY_OFFSET = 1040
KEYS = bytes.fromhex("696476346970000075647000697036007564703600000000736563703235366b31")
NAME = "discv5_enr_decode"
IMPORTS = [
    {"repository": "asm-rlp", "revision": SHARED["RLP_REVISION"], "symbol": "rlp_decode",
     "offset": 98, "module": "ImportedProofs.Discv5RLPDecode.RISCV64",
     "theorem": "Discv5.RLPDecode.RISCV64User.rlp_decode_equal",
     "referenceTheorem": "Discv5.RLPDecode.Invocation.result_of_supplier",
     "textSHA256": "bcfe4a87629491b516ae5b710c10b5822bd6ff341dd7eccb41fdc3a268c066cf"},
    {"repository": "asm-crypto", "revision": SHARED["CRYPTO_REVISION"], "symbol": "crypto_secp256k1_decompress",
     "offset": 854, "module": "ImportedProofs.Discv5ENRDecode.RISCV64.ExpandSerial",
     "theorem": "Discv5.ENRDecode.RISCV64.Expand.CallableEntry.serial",
     "publicTheorem": "Discv5.ENRDecode.RISCV64.Expand.SamePublic.serial",
     "textSHA256": "276f83bf018a97a1257e13ba9502fe571d0f04f6c92f2b026df032a2d28246bd"},
    {
        "repository": "asm-crypto",
        "revision": "8d5954e13d12a42427acdfe4004679ca1c569168",
        "module": "Proofs.Discv5IDVerifyRISCV64SupplierSerial",
        "theorem": "Discv5.IDVerify.Supplier.RISCV64.CallableEntry.serial_owned",
        "requirements": "Crypto.Secp256k1.Verify.RISCV64.secp256k1_verify.requirements",
        "publicTheorem": "Discv5.IDVerify.Supplier.RISCV64.SamePublic.serial",
        "symbol": "crypto_secp256k1_verify",
        "abi": "rv64gc-lp64d",
        "offset": 986,
        "textSHA256": "ebd4c9b8d9effdfb9a28c524f2835de59b37e1df2ecb6d51555fc726f97a8def"
    },
]
SPEC = {"abi": "rv64gc-lp64d", "calls": IMPORTS}
LENGTHS = (462, 612, 1872)
LOCAL = {
    56: "discv5_zero",
    218: "discv5_load_be",
    520: "discv5_copy",
    598: "discv5_load_be",
    642: "discv5_copy",
    730: "discv5_load_be",
    806: "discv5_copy",
    872: "discv5_hash",
    894: "discv5_copy",
    934: "discv5_rlp_header",
    944: "discv5_copy",
    966: "discv5_hash",
}
LOCAL_CALLS = [{"function": name, "offset": site} for site, name in LOCAL.items()]
SITES = {**LOCAL, **{item["offset"]: item["symbol"] for item in IMPORTS}}
# Every AUIPC/JALR contracts to a single JAL. Earlier calls each remove four bytes.
UNRELAXED = {site: site + 4 * n for n, site in enumerate(sorted(SITES))}
# Object offsets, relocation types and target offsets, relative to the unrelaxed entry.
FIXUPS = [
    (44, "BRANCH", 1066),
    (68, "BRANCH", 1064),
    (76, "BRANCH", 1064),
    (110, "BRANCH", 1064),
    (136, "BRANCH", 1064),
    (142, "BRANCH", 1064),
    (156, "BRANCH", 1064),
    (168, "BRANCH", 1064),
    (176, "BRANCH", 1064),
    (190, "BRANCH", 1064),
    (206, "BRANCH", 1064),
    (210, "BRANCH", 222),
    (218, "BRANCH", 1064),
    (246, "BRANCH", 868),
    (262, "BRANCH", 1064),
    (276, "BRANCH", 326),
    (284, "BRANCH", 294),
    (288, "BRANCH", 326),
    (292, "RVC_JUMP", 1064),
    (294, "BRANCH", 1064),
    (314, "BRANCH", 326),
    (318, "BRANCH", 1064),
    (324, "RVC_JUMP", 284),
    (334, "BRANCH", 1064),
    (342, "BRANCH", 1064),
    (394, "BRANCH", 432),
    (404, "BRANCH", 416),
    (430, "RVC_JUMP", 846),
    (442, "PCREL_HI20", 1102),
    (446, "PCREL_LO12_I", 442),
    (452, "BRANCH", 554),
    (474, "BRANCH", 510),
    (480, "BRANCH", 1064),
    (500, "BRANCH", 1064),
    (508, "RVC_JUMP", 846),
    (514, "BRANCH", 846),
    (520, "BRANCH", 846),
    (552, "RVC_JUMP", 846),
    (556, "BRANCH", 684),
    (588, "BRANCH", 640),
    (594, "BRANCH", 846),
    (598, "BRANCH", 610),
    (606, "BRANCH", 846),
    (638, "RVC_JUMP", 846),
    (644, "BRANCH", 846),
    (650, "BRANCH", 846),
    (682, "RVC_JUMP", 846),
    (686, "BRANCH", 780),
    (728, "BRANCH", 846),
    (734, "BRANCH", 846),
    (738, "BRANCH", 750),
    (746, "BRANCH", 846),
    (778, "RVC_JUMP", 846),
    (782, "BRANCH", 846),
    (804, "BRANCH", 846),
    (812, "BRANCH", 788),
    (820, "BRANCH", 1064),
    (866, "RVC_JUMP", 246),
    (870, "BRANCH", 1064),
    (894, "RVC_BRANCH", 1064),
    (1050, "RVC_BRANCH", 1064),
    (1056, "BRANCH", 1064),
    (1062, "RVC_JUMP", 1066),
]


def relocation(site):
    return {"offset": UNRELAXED[site], "type": "R_RISCV_CALL_PLT", "symbol": SITES[site]}


def relocation_table():
    rows = [(offset, "R_RISCV_" + kind, dest) for offset, kind, dest in FIXUPS]
    rows.extend((pc, "R_RISCV_CALL_PLT", SITES[site]) for site, pc in UNRELAXED.items())
    rows.extend((pc, "R_RISCV_RELAX", "*ABS*") for pc in (*UNRELAXED.values(), 442, 446))
    rows.append((ARCHIVE_EXTENT, "R_RISCV_ALIGN", "*ABS*+0x6"))
    return [{"offset": pc, "type": typ, "target": target} for pc, typ, target in sorted(rows)]


def binding(pc, destination):
    delta = destination - pc
    if delta % 2 or not -(1 << 20) <= delta < (1 << 20):
        raise ValueError("invalid RISC-V JAL destination")
    word = (0xef | ((delta >> 20 & 1) << 31) | ((delta >> 1 & 1023) << 21)
            | ((delta >> 11 & 1) << 20) | (delta & 0xff000))
    return {"instruction": hex(pc), "destination": hex(destination), "callEncoding": word.to_bytes(4, "little").hex()}


def archive_binding(directory, expected, tools, llvm):
    archive, obj = directory / "libasm-discv5.a", directory / "discv5.o"
    assert check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines().count(obj.name) == 1
    assert obj.read_bytes() == check_output([llvm / "llvm-ar", "p", archive, obj.name])
    IDENTITY["RV_HASH"]["check_elf_header"](obj, 1)
    start, data = tools["text_bytes"](obj, ".text")
    listing = check_output([llvm / "llvm-nm", "-an", obj], text=True)

    def address(name):
        value, = re.findall(rf"^([0-9a-f]+) [Tt] {re.escape(name)}$", listing, re.M)
        return int(value, 16)

    entry = address(NAME)
    offset = entry - start
    assert offset >= 0 and data[offset:offset + ARCHIVE_EXTENT] == expected
    keys = offset + ARCHIVE_EXTENT + 6
    assert data[keys - 6:keys + len(KEYS)] == bytes.fromhex("010013000000") + KEYS
    actual = []
    for pc, typ, symbol in tools["text_relocations"](obj, ".text"):
        if pc >= start + keys + len(KEYS) or pc + tools["relocation_width"](typ, symbol) <= entry:
            continue
        if typ in {"R_RISCV_CALL_PLT", "R_RISCV_RELAX", "R_RISCV_ALIGN"}:
            target = symbol.rstrip()
        else:
            target = address(symbol.rstrip()) - entry
        actual.append((pc - entry, typ, target))
    rows = [{"offset": i, "type": typ, "target": dst} for i, typ, dst in sorted(actual)]
    assert rows == relocation_table(), (archive, rows)
    return {"address": hex(entry), "bytes": expected.hex(), "length": ARCHIVE_EXTENT, "keys": KEYS.hex(),
            "sha256": sha256(archive.read_bytes()).hexdigest(), "localRelocations": rows,
            "localBindings": {i: {"instruction": hex(entry + UNRELAXED[i]), "destination": hex(address(name))}
                              for i, name in LOCAL.items()}}


HELPERS = {"discv5_zero": ("Zero", 14), "discv5_copy": ("Copy", 20),
           "discv5_load_be": ("LoadBE", 24), "discv5_rlp_header": ("RLPHeader", 66)}


def linked(path, llvm, provider, source, imports, kind):
    os = "linux"
    IDENTITY["RV_HASH"]["check_elf_header"](path, 2)
    names = SHARED["linked_symbols"](path, llvm)
    listing = check_output([llvm / "llvm-nm", "-an", path], text=True)
    for symbol in ("crypto_sha256", "crypto_keccak256"):
        value, = re.findall(rf"^([0-9a-f]+) [tT] _?{symbol}$", listing, re.M)
        names[symbol] = int(value, 16)
    entry = names[NAME]
    blob = path.read_bytes()
    checksum = sha256(blob).hexdigest()
    assert provider["sha256"] == checksum
    start, text = LOADER["read_text"](llvm, path, ".text")
    maps = tuple(LOADER["executable_mappings"](blob, os, "RISCV64"))
    fixes = SHARED["relocations"](path, blob, os, llvm)

    def read(address, size):
        offset = address - start
        body = bytes(text[offset:offset + size])
        assert offset >= 0 and len(body) == size
        LOADER["check_mapping"](blob, maps, address, body)
        assert not any(pos < address + size and pos + 8 > address for pos in fixes)
        return body

    def extract(name, wanted):
        assert read(names[name], len(wanted)) == wanted, (path, name)

    IDENTITY["check_hash_rv"](extract, names, kind == "runner", source, path, llvm)
    helpers = {name: read(names[name], length).hex() for name, (_, length) in HELPERS.items()}
    for name in ("discv5_zero", "discv5_rlp_header", "rlp_decode"):
        length = LENGTHS[0] if name == "rlp_decode" else HELPERS[name][1]
        assert read(names[name] + length, 2) == bytes.fromhex("0100"), name
    code = read(entry, EXTENT)
    assert read(entry + EXTENT, 4) == bytes.fromhex("13000000")
    keys = read(entry + KEY_OFFSET, len(KEYS))
    assert keys == KEYS
    edges = {site: binding(entry + site, names[name]) for site, name in SITES.items()}
    for leaf, length in zip(IMPORTS, LENGTHS, strict=True):
        name = leaf["symbol"]
        image = read(names[name], length)
        assert sha256(image).hexdigest() == leaf["textSHA256"]
        imports[name][kind] = {**edges[leaf["offset"]], "length": length, "sha256": checksum}
    return {"address": hex(entry), "length": EXTENT, "sha256": checksum, "bytes": code.hex(),
            "keys": keys.hex(), "provider": provider, "rlpImage": read(names["rlp_decode"], LENGTHS[0]).hex(),
            "helpers": helpers, "localBindings": {site: edges[site] for site in LOCAL}}


def check_registered(build, expected, tools, llvm, source, checked):
    if not __debug__ or len(expected) != ARCHIVE_EXTENT:
        raise ValueError("RV64 ENR requires assertions and the complete ELF object body")
    providers = {(p["target"], p["artifact"]): p for p in checked}
    target = "linux-riscv64"
    directory = build / target
    archive = archive_binding(directory, expected, tools, llvm)
    imports = {leaf["symbol"]: {"archive": relocation(leaf["offset"]), "textSHA256": leaf["textSHA256"]}
               for leaf in IMPORTS}
    record = {"profile": "linux-rv64gc-lp64d-position-independent-core-imported-call",
              "loadMapping": "pc = linked ELF symbol address + byte offset",
              "symbol": NAME, "nativeSymbol": NAME, "archive": archive, "importedCalls": imports}
    for kind in ("runner", "node"):
        record[kind] = linked(directory / kind, llvm, providers[target, kind], source, imports, kind)
    check_receipt(target, record)
    return {target: record}


def check_receipt(target, record):
    imports = record["importedCalls"]
    if target != "linux-riscv64" or set(imports) != {entry["symbol"] for entry in IMPORTS}:
        raise ValueError(f"{target}: incorrect ENR architecture or imports")
    for kind in ("archive", "node", "runner"):
        row = record[kind]
        length = ARCHIVE_EXTENT if kind == "archive" else EXTENT
        if row["length"] != length or len(bytes.fromhex(row["bytes"])) != length or row["keys"] != KEYS.hex():
            raise ValueError(f"{target}/{kind}: incomplete ENR decoder or key table")
    if record["archive"]["localRelocations"] != relocation_table():
        raise ValueError(f"{target}: incorrect ENR archive relocations")
    for kind in ("node", "runner"):
        row = record[kind]
        provider = row["provider"]
        base = int(row["address"], 16)
        code = bytes.fromhex(row["bytes"])
        if (provider["target"] != target or provider["sha256"] != row["sha256"]
                or provider["artifact"] != kind):
            raise ValueError(f"{target}/{kind}: incorrect ENR supplier")
        edges = {int(site): edge for site, edge in row["localBindings"].items()}
        if set(edges) != set(LOCAL):
            raise ValueError(f"{target}/{kind}: missing ENR helper")
        for leaf, length in zip(IMPORTS, LENGTHS, strict=True):
            name, site = leaf["symbol"], leaf["offset"]
            evidence = imports[name]
            edge = evidence[kind]
            dst = int(edge["destination"], 16)
            if (evidence["archive"] != relocation(site) or evidence["textSHA256"] != leaf["textSHA256"]
                    or edge["length"] != length or edge["sha256"] != row["sha256"]):
                raise ValueError(f"{target}/{kind}: incomplete imported call {name}")
            if name == "rlp_decode":
                if sha256(bytes.fromhex(row["rlpImage"])).hexdigest() != leaf["textSHA256"]:
                    raise ValueError(f"{target}/{kind}: RLP decoder image differs")
            else:
                op = name.removeprefix("crypto_secp256k1_")
                body = provider["curve"][name]
                call = provider["calls"][op]
                if length != body["size"]:
                    raise ValueError(f"{target}/{kind}: wrong pinned ENR {op} extent")
                SIGNING["check_curve_call"](provider, edge, leaf, call)
            edges[site] = edge
        for site, edge in edges.items():
            expected = binding(base + site, int(edge["destination"], 16))
            if (any(edge[key] != value for key, value in expected.items())
                    or code[site:site + 4].hex() != expected["callEncoding"]):
                raise ValueError(f"{target}/{kind}: incorrect ENR call at {site}")


def lean_bindings(target, record):
    ns = "Discv5.ENRDecode.RISCV64"
    archive = list(bytes.fromhex(record["archive"]["bytes"]))
    yield f"example : {ns}.archiveBytes = {archive} := by rfl"
    yield f"example : {ns}.keyTable = {list(KEYS)} := by decide +kernel"
    yield f"example : {ns}.keyOffset = {KEY_OFFSET} := by decide +kernel"
    yield f"example : {ns}.externalCallSites = {sorted(SITES)} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        base = int(row["address"], 16)
        code = list(bytes.fromhex(row["bytes"]))
        yield f"example : {ns}.linkedAddress .{kind} = {base} := by decide +kernel"
        yield f"example : ({ns}.image .{kind}).map UInt8.ofBitVec = {code} := by rfl"
        edges = {int(site): edge for site, edge in row["localBindings"].items()}
        edges.update({leaf["offset"]: record["importedCalls"][leaf["symbol"]][kind] for leaf in IMPORTS})
        for site, edge in sorted(edges.items()):
            dst = int(edge["destination"], 16)
            yield f"example : {ns}.callDestination .{kind} {site} = {dst} := by decide +kernel"
        offsets = [(site, int(edges[site]["destination"], 16) - base) for site in sorted(edges)]
        yield f"example : {ns}.callOffsets .{kind} = {offsets} := by decide +kernel"
        rlp = list(bytes.fromhex(row["rlpImage"]))
        yield f"example : Rlp.RISCV64.decodeInstructions.flatMap Array.toList = {rlp} := by rfl"
        for name, (helper, _) in HELPERS.items():
            octets = list(bytes.fromhex(row["helpers"][name]))
            yield f"example : Discv5.{helper}.RISCV64.requirements.image = {octets} := by rfl"
