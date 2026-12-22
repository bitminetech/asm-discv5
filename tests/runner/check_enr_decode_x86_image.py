"""Bind the x86-64 ENR decoder, key table and thirteen direct calls to native code."""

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
EXTENT = 1178
KEY_OFFSET = 1184
KEYS = bytes.fromhex("696476346970000075647000697036007564703600000000736563703235366b31")
NAME = "discv5_enr_decode"
IMPORTS = [
    {"repository": "asm-rlp", "revision": SHARED["RLP_REVISION"], "symbol": "rlp_decode",
     "offset": 104, "module": "ImportedProofs.Discv5RLPDecode.X86ABI",
     "theorem": "Discv5.RLPDecode.X86.equal",
     "referenceTheorem": "Discv5.RLPDecode.Invocation.result_of_supplier",
     "textSHA256": "d24b516232c7dcd7de9e6a7b691cf8e4003fe340ecea10928e1a7b6da1fead54"},
    {"repository": "asm-crypto", "revision": SHARED["CRYPTO_REVISION"], "symbol": "crypto_secp256k1_decompress",
     "offset": 954, "module": "ImportedProofs.Discv5ENRDecode.X86ExpandCall",
     "theorem": "Discv5.ENRDecode.X86_64.Expand.Entry.serial",
     "publicTheorem": "Discv5.ENRDecode.X86_64.Expand.SamePublic.serial",
     "textSHA256": "7dcf91e01732fb3d4fe5b8a4b4e00852ed919e5d6c8fe1605558308c6d16631e"},
    {"repository": "asm-crypto", "revision": SHARED["CRYPTO_REVISION"], "symbol": "crypto_secp256k1_verify",
     "offset": 1134, "module": "Proofs.Discv5IDVerifyX86SupplierResult",
     "theorem": "Discv5.IDVerify.Supplier.X86_64.Entry.serial",
     "publicTheorem": "Discv5.IDVerify.Supplier.X86_64.SamePublic.serial",
     "textSHA256": "0cddd039087458e8a62bc7976a1a0468dff523265fab68b6cc53a53d591881cb"},
]
SPEC = {"abi": "sysv-amd64", "calls": IMPORTS}
LOCAL = {50: "discv5_zero", 251: "discv5_load_be", 706: "discv5_load_be", 809: "discv5_load_be",
         875: "discv5_copy", 989: "discv5_hash", 1015: "discv5_copy", 1061: "discv5_rlp_header",
         1079: "discv5_copy", 1106: "discv5_hash"}
LOCAL_CALLS = [{"function": name, "offset": site} for site, name in LOCAL.items()]
SITES = {**LOCAL, **{item["offset"]: item["symbol"] for item in IMPORTS}}
LENGTHS = (1394, 211, 1133)


def relocation(os, site):
    name = SITES[site]
    if os == "linux":
        typ, name = "R_X86_64_PLT32", name + "-0x4"
    elif os == "macos":
        typ = "X86_64_RELOC_BRANCH"
        if site not in LOCAL:
            name = "_" + name
    elif os == "windows":
        typ = "IMAGE_REL_AMD64_REL32"
    else:
        raise ValueError(os)
    return {"offset": site + 1, "type": typ, "symbol": name}


def binding(pc, destination):
    encoded = b"\xe8" + (destination - pc - 5).to_bytes(4, "little", signed=True)
    return {"instruction": hex(pc), "destination": hex(destination), "callEncoding": encoded.hex()}


def archive_binding(directory, os, expected, tools, llvm):
    archive, obj = directory / "libasm-discv5.a", directory / "discv5.o"
    assert check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines().count(obj.name) == 1
    assert obj.read_bytes() == check_output([llvm / "llvm-ar", "p", archive, obj.name])
    section = "__text" if os == "macos" else ".text"
    start, text = tools["text_bytes"](obj, section)
    listing = check_output([llvm / "llvm-nm", "--defined-only", obj], text=True)

    def address(name):
        value, = re.findall(rf"^([0-9a-f]+) [Tt] _?{name}$", listing, re.M)
        return int(value, 16)

    entry = address(NAME)
    offset = entry - start
    code = bytes(text[offset:offset + EXTENT])
    keys = bytes(text[offset + KEY_OFFSET:offset + KEY_OFFSET + len(KEYS)])
    assert offset >= 0 and keys == KEYS and len(code) == EXTENT
    relocs = sorted((a - entry, typ, symbol) for a, typ, symbol in tools["text_relocations"](obj, section)
                    if a < entry + KEY_OFFSET + len(KEYS) and a + tools["relocation_width"](typ, symbol) > entry)
    evidence = [{"offset": i, "type": typ, "symbol": name} for i, typ, name in relocs]
    assert evidence == [relocation(os, i) for i in sorted(SITES) if i not in LOCAL or os != "linux"]
    linked = bytearray(expected)
    local = {}
    for site, name in SITES.items():
        assert expected[site] == 0xe8
        if site in LOCAL:
            row = binding(entry + site, address(name))
            assert expected[site:site + 5].hex() == row["callEncoding"]
            local[site] = row
        if site not in LOCAL or os != "linux":
            linked[site + 1:site + 5] = bytes(4)
    assert code == linked
    return {"address": hex(entry), "bytes": code.hex(), "keys": keys.hex(), "length": EXTENT,
            "sha256": sha256(archive.read_bytes()).hexdigest(), "localBindings": local, "localRelocations": evidence}


def linked(path, os, expected, llvm, provider, sources, imports, kind):
    names = SHARED["linked_symbols"](path, llvm)
    listing = check_output([llvm / "llvm-nm", "-an", path], text=True)
    for symbol in ("crypto_sha256", "crypto_keccak256"):
        value, = re.findall(rf"^([0-9a-f]+) [tT] _?{symbol}$", listing, re.M)
        names[symbol] = int(value, 16)
    entry = names[NAME]
    blob = path.read_bytes()
    checksum = sha256(blob).hexdigest()
    assert provider["sha256"] == checksum
    start, text = LOADER["read_text"](llvm, path, "__text" if os == "macos" else ".text")
    maps = tuple(LOADER["executable_mappings"](blob, os, "X86_64"))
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

    IDENTITY["check_hash_x86"](extract, names, *sources)
    code = read(entry, EXTENT)
    keys = read(entry + KEY_OFFSET, len(KEYS))
    assert keys == KEYS
    edges = {site: binding(entry + site, names[name]) for site, name in SITES.items()}
    patched = bytearray(expected)
    for site, edge in edges.items():
        if site in LOCAL:
            assert patched[site:site + 5].hex() == edge["callEncoding"]
        else:
            patched[site:site + 5] = bytes.fromhex(edge["callEncoding"])
    assert code == patched
    for leaf, length in zip(IMPORTS, LENGTHS, strict=True):
        name = leaf["symbol"]
        image = read(names[name], length)
        assert sha256(image).hexdigest() == leaf["textSHA256"]
        imports[name][kind] = {**edges[leaf["offset"]], "length": length, "sha256": checksum}
    return {"address": hex(entry), "length": EXTENT, "sha256": checksum, "bytes": code.hex(),
            "keys": keys.hex(), "provider": provider, "rlpImage": read(names["rlp_decode"], LENGTHS[0]).hex(),
            "shaDistance": names["crypto_sha256"] - names["discv5_hash"],
            "keccakDistance": names["crypto_keccak256"] - names["discv5_hash"],
            "localBindings": {site: edges[site] for site in LOCAL}}


def check_registered(build, expected, tools, llvm, native, keccak, checked):
    if not __debug__ or len(expected) != EXTENT:
        raise ValueError("x86 ENR requires assertions and the complete ELF template")
    providers = {(p["target"], p["artifact"]): p for p in checked}
    artifacts = {}
    for os in ("linux", "macos", "windows"):
        target = os + "-x86_64"
        directory = build / target
        archive = archive_binding(directory, os, expected, tools, llvm)
        imports = {leaf["symbol"]: {"archive": relocation(os, leaf["offset"]), "textSHA256": leaf["textSHA256"]}
                   for leaf in IMPORTS}
        record = {"profile": os + "-sysv-amd64-position-independent-core-imported-call",
                  "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                  "symbol": NAME, "nativeSymbol": ("_" if os == "macos" else "") + NAME,
                  "archive": archive, "importedCalls": imports}
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if os == "windows" else ""))
            record[kind] = linked(path, os, expected, llvm, providers[target, path.name], (native, keccak), imports, kind)
        check_receipt(target, record)
        artifacts[target] = record
    return artifacts


def check_receipt(target, record):
    os, isa = target.split("-", 1)
    imports = record["importedCalls"]
    if isa != "x86_64" or set(imports) != {entry["symbol"] for entry in IMPORTS}:
        raise ValueError(f"{target}: incorrect ENR architecture or imports")
    for kind in ("archive", "node", "runner"):
        row = record[kind]
        if row["length"] != EXTENT or len(bytes.fromhex(row["bytes"])) != EXTENT or row["keys"] != KEYS.hex():
            raise ValueError(f"{target}/{kind}: incomplete ENR decoder or key table")
    if record["archive"]["localRelocations"] != [
            relocation(os, site) for site in sorted(SITES) if site not in LOCAL or os != "linux"]:
        raise ValueError(f"{target}: incorrect ENR archive relocations")
    for kind in ("node", "runner"):
        row = record[kind]
        provider = row["provider"]
        base = int(row["address"], 16)
        code = bytes.fromhex(row["bytes"])
        if (provider["target"] != target or provider["sha256"] != row["sha256"]
                or provider["artifact"] != kind + (".exe" if os == "windows" else "")):
            raise ValueError(f"{target}/{kind}: incorrect ENR supplier")
        edges = {int(site): edge for site, edge in row["localBindings"].items()}
        if set(edges) != set(LOCAL):
            raise ValueError(f"{target}/{kind}: missing ENR helper")
        for leaf, length in zip(IMPORTS, LENGTHS, strict=True):
            name, site = leaf["symbol"], leaf["offset"]
            evidence = imports[name]
            edge = evidence[kind]
            dst = int(edge["destination"], 16)
            if (evidence["archive"] != relocation(os, site) or evidence["textSHA256"] != leaf["textSHA256"]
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
                    or code[site:site + 5].hex() != expected["callEncoding"]):
                raise ValueError(f"{target}/{kind}: incorrect ENR call at {site}")


def lean_bindings(target, record):
    ns = "Discv5.ENRDecode.X86_64"
    archive = list(bytes.fromhex(record["archive"]["bytes"]))
    elf = "true" if target.startswith("linux-") else "false"
    yield f"example : {ns}.archiveFor {elf} .linuxNode = {archive} := by rfl"
    yield f"example : {ns}.keyTable = {list(KEYS)} := by decide +kernel"
    yield f"example : {ns}.keyTableOffset = {KEY_OFFSET} := by decide +kernel"
    for kind in ("node", "runner"):
        row = record[kind]
        layout = IDENTITY["layout_for"](target, kind == "runner")
        base = int(row["address"], 16)
        code = list(bytes.fromhex(row["bytes"]))
        yield f"example : {ns}.bytes .{layout} = {code} := by rfl"
        for field in ("shaDistance", "keccakDistance"):
            yield f"example : {ns}.{field} .{layout} = ({row[field]}) := by decide +kernel"
        edges = {int(site): edge for site, edge in row["localBindings"].items()}
        edges.update({leaf["offset"]: record["importedCalls"][leaf["symbol"]][kind] for leaf in IMPORTS})
        offsets = [(site, int(edges[site]["destination"], 16) - base) for site in sorted(edges)]
        yield f"example : {ns}.callEdges .{layout} = {offsets} := by decide +kernel"
        rlp = list(bytes.fromhex(row["rlpImage"]))
        yield f"example : Rlp.X86_64.image = #{rlp} := by rfl"
