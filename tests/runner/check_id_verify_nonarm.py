"""Check the x86-64 and RV64 identity wrappers against the staged native executables."""

import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
NATIVE = runpy.run_path(str(ROOT / "lean/ImportedProofs/Secp256k1PointDouble/check_native.py"))
X86_HASH = runpy.run_path(str(ROOT / "tests/runner/check_hash_x86_equal.py"))
RV_HASH = runpy.run_path(str(ROOT / "tests/runner/check_hash_riscv64_equal.py"))
MODEL = ROOT / "lean/Models/Discv5IDVerifyNativeImage.lean"
COPY = ROOT / "lean/Models/Discv5CopyImage.lean"
TARGETS = ("linux-x86_64", "macos-x86_64", "windows-x86_64", "linux-riscv64")
SYMBOLS = ("discv5_id_verify", "discv5_copy", "discv5_hash", "crypto_sha256",
           "crypto_keccak256", "crypto_secp256k1_verify")

CALL_SITES = {"x86_64": (0x36, 0x46, 0x56, 0x66, 0x7d, 0x94),
              "riscv64": (0x36, 0x40, 0x4a, 0x54, 0x62, 0x70)}
RV_ARCHIVE_SITES = (0x36, 0x44, 0x52, 0x60, 0x72, 0x84)
CALLEES = ("discv5_copy",) * 4 + ("discv5_hash", "crypto_secp256k1_verify")
ABI = {"x86_64": "sysv-amd64", "riscv64": "rv64gc-lp64d"}
EXTENT = {"x86_64": 181, "riscv64": 152}
ARCHIVE_EXTENT = {"x86_64": 181, "riscv64": 176}
ALIGNMENT = {"x86_64": 1, "riscv64": 4}


def verify_spec(isa, theorem, digest):
    namespace = isa.upper()
    proof = f"Discv5.Imported.Secp256k1Verify.{namespace}"
    module = "UserComplete" if isa == "riscv64" else "Serial"
    return {
        "repository": "asm-crypto",
        "revision": "8d5954e13d12a42427acdfe4004679ca1c569168",
        "module": f"ImportedProofs.Secp256k1Verify.{namespace}.{module}",
        "theorem": f"{proof}.{theorem}",
        "requirements": f"{namespace}.crypto_secp256k1_verify.requirements",
        "publicTheorem": f"{proof}.SamePublic.serial",
        "symbol": "crypto_secp256k1_verify",
        "abi": ABI[isa],
        "offset": CALL_SITES[isa][-1],
        "textSHA256": digest,
    }


VERIFY = {
    "x86_64": verify_spec("x86_64", "Entry.serial",
                          "f6fa661f31a1e431cef2ee12378bdc067fbe32db0fc728521901348bbadd66ca"),
    "riscv64": verify_spec("riscv64", "CallableEntry.serial_owned",
                           "c3e3a7d1fa2cf360fe2eeca461ef0df2a009913cbfb8b268cfd01ee880f7b85f"),
}


def local_calls(isa):
    return [{"function": callee, "offset": site}
            for site, callee in zip(CALL_SITES[isa][:-1], CALLEES[:-1], strict=True)]


def archive_sites(isa):
    return RV_ARCHIVE_SITES if isa == "riscv64" else CALL_SITES[isa]


def octets(source):
    return bytes.fromhex(" ".join(re.findall(r"0x([0-9a-f]{2})\b", source)))


def layout_for(target, runner):
    if target == "linux-riscv64":
        return "linuxRunner" if runner else "linuxNode"
    if target == "windows-x86_64":
        return "windows"
    return "unixRunner" if runner else target.split("-")[0] + "Node"


def wrapper_model(riscv, layout):
    isa = "RISCV64" if riscv else "X86_64"
    model = MODEL.read_text().split(f"namespace Discv5.IDVerify.{isa}\n", 1)[1].split("\nend ", 1)[0]
    link = re.search(rf"^  \| \.{layout} => (\[[^]]+])$", model, re.M)[1]
    prefix, suffix = model.split("def bytes", 1)[1].split("verifyLink layout")
    return octets(prefix) + octets(link) + octets(suffix)


def check_hash_x86(extract, names, sha_source, keccak_source):
    model = (ROOT / "lean/ImportedProofs/Discv5HashX86_64/Image.lean").read_text()
    template = octets(model.split("def archive ", 1)[1].split("def offsets ", 1)[0])
    assert len(template) == 99
    expected = bytearray(template)
    for off, symbol in ((69, "crypto_sha256"), (76, "crypto_keccak256")):
        expected[off + 1:off + 5] = (names[symbol] - (names["discv5_hash"] + off + 5)).to_bytes(
            4, "little", signed=True
        )
    extract("discv5_hash", expected)
    sha = octets((sha_source / "lean/Models/X86SHA256Image.lean").read_text())
    assert len(sha) == 1200 and hashlib.sha256(sha).hexdigest() == X86_HASH["SHA256_X86"]["textSHA256"]
    extract("crypto_sha256", sha)
    extract("crypto_keccak256", X86_HASH["keccak_image"](keccak_source))


def check_hash_rv(extract, names, runner, source, path, llvm):
    expected = RV_HASH["linked_caller_image"](ROOT, "runner" if runner else "node")
    extract("discv5_hash", expected + bytes.fromhex("1300"))
    entry = names["discv5_hash"]
    ops = NATIVE["disassemble"](path, entry, entry + len(expected), llvm)
    actual = {pc - entry: int(args.split()[0], 16) for pc, op, args in ops if op == "jal"}
    assert actual == {50: names["discv5_copy"], 62: names["crypto_sha256"],
                      68: names["crypto_keccak256"]}, path
    for symbol, expected in RV_HASH["native_images"](ROOT, source).items():
        extract(symbol, expected)


def check_image(path, target, checksum, verifier, llvm, sha_source, keccak_source, mapping_check=None):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == checksum == verifier["sha256"], path
    text_begin, text = NATIVE["image"](path, llvm)
    mapping = [text_begin, text_begin + len(text)]
    file_offset = raw.find(text)
    assert file_offset >= 0 and raw.find(text, file_offset + 1) == -1, path
    assert verifier["mapped_text"] == mapping and verifier["file_offset"] == file_offset, path
    symbols = "|".join(SYMBOLS)
    names = {
        name: int(address, 16) for address, name in re.findall(
            rf"^([0-9a-f]+) [tT] _?({symbols})$",
            NATIVE["run"](llvm / "llvm-nm", "-an", path), re.M,
        )
    }
    assert set(names) == set(SYMBOLS), path
    assert names["crypto_secp256k1_verify"] == text_begin + verifier["entry_offset"], path

    os_name, isa = target.split("-", 1)

    def extract(symbol, expected):
        offset = names[symbol] - text_begin
        assert offset >= 0 and text[offset:offset + len(expected)] == expected, (path, symbol)
        if mapping_check is not None:
            mapping_check(path, os_name, names[symbol], len(expected))

    entry = names["discv5_id_verify"]
    riscv = target.endswith("riscv64")
    runner = path.name.startswith("runner")
    model = wrapper_model(riscv, layout_for(target, runner))
    assert len(model) == (152 if riscv else 181)
    extract("discv5_id_verify", model)
    copy = COPY.read_text().split("def riscv64" if riscv else "def x86_64", 1)[1]
    extract("discv5_copy", octets(copy.split("def ", 1)[0]))
    if riscv:
        RV_HASH["check_elf_header"](path, 2)
        check_hash_rv(extract, names, runner, keccak_source, path, llvm)
        call, stop = "jal", 150
        hi = int.from_bytes(model[0x2c:0x30], "little", signed=True) >> 12 << 12
        lo = int.from_bytes(model[0x30:0x34], "little", signed=True) >> 20
        domain = 0x2c + hi + lo
        expected_return = "ret"
    else:
        check_hash_x86(extract, names, sha_source, keccak_source)
        call, stop = "callq", 181
        domain = 0x31 + int.from_bytes(model[0x2d:0x31], "little", signed=True)
        expected_return = "retq"
    assert domain == (-512 if riscv else -0x2a8), path
    domain_index = entry - text_begin + domain
    assert domain_index >= 0 and text[domain_index:domain_index + 27] == b"discovery v5 identity proof", path
    if mapping_check is not None:
        mapping_check(path, os_name, entry + domain, 27)
    instructions = NATIVE["disassemble"](path, entry, entry + stop, llvm)
    assert len(instructions) == (61 if riscv else 50) and instructions[-1][1] == expected_return, path
    actual = {pc - entry: int(args.split()[0], 16) for pc, op, args in instructions if op == call}
    assert actual == {site: names[name] for site, name in zip(CALL_SITES[isa], CALLEES, strict=True)}, path
    assert not any(op in {"syscall", "ecall", "jalr"} for _, op, _ in instructions), path
    return {
        "sha256": checksum,
        "mapped_text": mapping,
        "file_offset": file_offset,
        "entry_offset": entry - text_begin,
        "call_offsets": {hex(site): address - entry for site, address in actual.items()},
        "domain_offset": domain,
        "digest_offsets": {name: names[name] - entry for name in ("crypto_sha256", "crypto_keccak256")},
    }


def check(artifacts, sums, receipt, llvm, sha_source, keccak_source):
    checksums = {filename: digest for digest, filename in map(str.split, sums.read_text().splitlines())}
    providers = {(row["target"], row["artifact"]): row for row in json.loads(receipt.read_text())}
    checked = {}
    for target in TARGETS:
        for binary in ("node", "runner"):
            binary += ".exe" if target.startswith("windows-") else ""
            relative = f"{target}/{binary}"
            checked[relative] = check_image(
                artifacts / relative, target, checksums[f"{artifacts.name}/{relative}"],
                providers[target, binary], llvm, sha_source, keccak_source,
            )
    return checked


def archive_relocations(isa, os_name):
    if isa == "riscv64":
        return [
            (0x2c, "R_RISCV_PCREL_HI20", ".Ltmp72"),
            (0x2c, "R_RISCV_RELAX", "*ABS*"),
            (0x30, "R_RISCV_PCREL_LO12_I", ".Lpcrel_hi5"),
            (0x30, "R_RISCV_RELAX", "*ABS*"),
            *((site, kind, symbol) for site, callee in zip(RV_ARCHIVE_SITES, CALLEES, strict=True)
              for kind, symbol in (("R_RISCV_CALL_PLT", callee), ("R_RISCV_RELAX", "*ABS*"))),
            (0x8c, "R_RISCV_RVC_BRANCH", ".Ltmp76"),
            (0xae, "R_RISCV_ALIGN", "*ABS*+0xe"),
        ]
    if os_name == "linux":
        return [(0x95, "R_X86_64_PLT32", "crypto_secp256k1_verify-0x4")]
    if os_name == "macos":
        return [(0x2d, "X86_64_RELOC_SIGNED", "_discv5_packet_encode"),
                *((site + 1, "X86_64_RELOC_BRANCH", callee)
                  for site, callee in zip(CALL_SITES[isa][:-1], CALLEES[:-1], strict=True)),
                (0x95, "X86_64_RELOC_BRANCH", "_crypto_secp256k1_verify")]
    return [(site + 1, "IMAGE_REL_AMD64_REL32", callee)
            for site, callee in zip(CALL_SITES[isa], CALLEES, strict=True)]


def archive_body(isa, os_name, expected):
    assert len(expected) == ARCHIVE_EXTENT[isa]
    body = bytearray(expected)
    if isa == "x86_64" and os_name != "linux":
        for site in CALL_SITES[isa][:-1]:
            body[site + 1:site + 5] = bytes(4)
        if os_name == "macos":
            body[0x2d:0x31] = bytes.fromhex("18030000")
    return bytes(body)


def check_archive(directory, expected, llvm, tools):
    os_name, isa = directory.name.split("-", 1)
    archive = directory / "libasm-discv5.a"
    obj = directory / "discv5.o"
    members = subprocess.check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines()
    assert members.count(obj.name) == 1, archive
    assert obj.read_bytes() == subprocess.check_output([llvm / "llvm-ar", "p", archive, obj.name]), archive
    section = "__text" if os_name == "macos" else ".text"
    start, data = tools["text_bytes"](obj, section)
    symbols = NATIVE["run"](llvm / "llvm-nm", "-an", obj)

    def address(symbol):
        match, = re.findall(rf"^([0-9a-f]+) [tT] {re.escape(symbol)}$", symbols, re.M)
        return int(match, 16)

    prefix = "_" if os_name == "macos" else ""
    if isa == "riscv64":
        RV_HASH["check_elf_header"](obj, 1)
    entry = address(prefix + "discv5_id_verify")
    position = entry - start
    body = data[position:position + len(expected)]
    assert position >= 0 and body == archive_body(isa, os_name, expected), archive
    relocations = tools["text_relocations"](obj, section)
    actual = sorted((pc - entry, kind, symbol.rstrip()) for pc, kind, symbol in relocations
                    if entry <= pc < entry + len(body))
    assert actual == sorted(archive_relocations(isa, os_name)), (archive, actual)

    if isa == "riscv64":
        domain = address(".Ltmp72")
        assert address(".Lpcrel_hi5") == entry + 0x2c and address(".Ltmp76") == entry + 0x90
    elif os_name == "macos":
        domain = address("_discv5_packet_encode") + int.from_bytes(body[0x2d:0x31], "little", signed=True)
    else:
        domain = entry + 0x31 + int.from_bytes(body[0x2d:0x31], "little", signed=True)
    assert domain >= start and data[domain - start:domain - start + 27] == b"discovery v5 identity proof", archive
    assert not any(at < domain + 27 and domain < at + tools["relocation_width"](kind, symbol)
                   for at, kind, symbol in relocations), archive
    bindings = {}
    for linked, site, name in zip(CALL_SITES[isa][:-1], archive_sites(isa)[:-1], CALLEES[:-1], strict=True):
        destination = address(name)
        if isa == "x86_64" and os_name == "linux":
            assert body[site] == 0xe8 and entry + site + 5 + int.from_bytes(
                body[site + 1:site + 5], "little", signed=True) == destination
        bindings[linked] = {
            "instruction": hex(entry + site), "destination": hex(destination)}
    return {"sha256": hashlib.sha256(archive.read_bytes()).hexdigest(), "address": hex(entry),
            "length": len(body), "localBindings": bindings, "domain_offset": domain - entry,
            "bytes": bytes(body).hex(),
            "localRelocations": [{"offset": site, "type": kind, "symbol": symbol}
                                 for site, kind, symbol in actual]}


def check_registered(build, expected, tools, llvm, sha_source, keccak_source, supplier, isa):
    """Check all linked images, the original archives and the verifier import closure."""
    verify = runpy.run_path(str(ROOT / "tests/runner/check_secp256k1_verify_native.py"))
    spec = VERIFY[isa]
    verify_bytes, _, _ = verify["model"](isa.upper())
    assert hashlib.sha256(verify_bytes).hexdigest() == spec["textSHA256"]
    with tempfile.TemporaryDirectory(prefix="discv5-id-verify-native-") as temporary:
        manifest = Path(temporary) / "executables.sha256"
        entries = []
        for target in verify["decompress"].point_add.TARGETS:
            for kind in ("node", "runner"):
                name = kind + (".exe" if target.startswith("windows-") else "")
                digest = hashlib.sha256((build / target / name).read_bytes()).hexdigest()
                entries.append(f"{digest}  {build.name}/{target}/{name}\n")
        manifest.write_text("".join(entries))
        with redirect_stdout(sys.stderr):
            rows = verify["check"](build, manifest, supplier, llvm)
    providers = {(row["target"], row["artifact"]): row for row in rows}
    artifacts = {}
    for target in (target for target in TARGETS if target.endswith(isa)):
        os_name = target.split("-", 1)[0]
        archive = check_archive(build / target, expected, llvm, tools)
        external = next(row for row in archive["localRelocations"] if row["symbol"] in
                        (spec["symbol"], "_" + spec["symbol"], spec["symbol"] + "-0x4"))
        record = {
            "profile": f"{os_name}-{ABI[isa]}-position-independent-core-imported-call",
            "loadMapping": ("pc = linked ELF symbol address + byte offset" if isa == "riscv64" else
                            "pc = linked symbol address + executable loader slide + byte offset"),
            "symbol": "discv5_id_verify",
            "nativeSymbol": "_discv5_id_verify" if os_name == "macos" else "discv5_id_verify",
            "archive": archive,
            "importedCall": {"textSHA256": spec["textSHA256"], "archive": external},
        }
        width = 4 if isa == "riscv64" else 5
        for kind in ("node", "runner"):
            filename = kind + (".exe" if os_name == "windows" else "")
            provider = providers[target, filename]
            row = check_image(build / target / filename, target, provider["sha256"], provider, llvm,
                              sha_source, keccak_source, tools["check_linked_mapping"])
            address = row["mapped_text"][0] + row["entry_offset"]
            assert address % ALIGNMENT[isa] == 0
            body = wrapper_model(isa == "riscv64", layout_for(target, kind == "runner"))
            bindings = {site: {"instruction": hex(address + site),
                               "destination": hex(address + row["call_offsets"][hex(site)]),
                               "callEncoding": body[site:site + width].hex()} for site in CALL_SITES[isa]}
            record["importedCall"][kind] = {**bindings.pop(spec["offset"]), "provider": provider}
            record[kind] = {**row, "address": hex(address), "length": len(body), "bytes": body.hex(),
                            "localBindings": bindings}
        artifacts[target] = record
    return artifacts


def check_binding(record, kind, site, binding, isa):
    assert set(binding) == {"instruction", "destination", "callEncoding"}
    instruction = int(record[kind]["address"], 16) + site
    assert binding["instruction"] == hex(instruction)
    code = bytes.fromhex(binding["callEncoding"])
    if isa == "x86_64":
        assert len(code) == 5 and code[0] == 0xe8
        target = instruction + 5 + int.from_bytes(code[1:], "little", signed=True)
    else:
        word = int.from_bytes(code, "little")
        assert len(code) == 4 and word & 0xfff == 0xef
        delta = ((word >> 31) << 20) | (((word >> 12) & 0xff) << 12) | (
            ((word >> 20) & 1) << 11) | (((word >> 21) & 0x3ff) << 1)
        target = instruction + ((delta ^ (1 << 20)) - (1 << 20))
    assert binding["destination"] == hex(target)


def check_receipt(target, record, spec):
    os_name, isa = target.split("-", 1)
    assert spec == VERIFY[isa]
    imported = record["importedCall"]
    assert set(imported) == {"textSHA256", "archive", "node", "runner"}
    assert imported["textSHA256"] == spec["textSHA256"]
    relocation = next((at, kind, sym) for at, kind, sym in archive_relocations(isa, os_name)
                      if sym in (spec["symbol"], "_" + spec["symbol"], spec["symbol"] + "-0x4"))
    assert imported["archive"] == dict(zip(("offset", "type", "symbol"), relocation, strict=True))
    for kind in ("node", "runner"):
        row = record[kind]
        assert row["length"] == EXTENT[isa]
        assert set(map(int, row["localBindings"])) == set(CALL_SITES[isa][:-1])
        for site, binding in row["localBindings"].items():
            check_binding(record, kind, int(site), binding, isa)
        binding = imported[kind]
        check_binding(record, kind, spec["offset"], {k: v for k, v in binding.items() if k != "provider"}, isa)
        provider = binding["provider"]
        filename = kind + (".exe" if os_name == "windows" else "")
        assert (provider["target"], provider["artifact"]) == (target, filename)
        assert all(provider[key] == row[key] for key in ("sha256", "mapped_text", "file_offset"))
        assert int(binding["destination"], 16) == provider["mapped_text"][0] + provider["entry_offset"]


def lean_bindings(target, record):
    os_name, isa = target.split("-", 1)
    scope = f"Discv5.IDVerify.{isa.upper()}"
    archive = list(bytes.fromhex(record["archive"]["bytes"]))
    if isa == "x86_64":
        format_name = {"linux": "elf", "windows": "coff", "macos": "macho"}[os_name]
        yield f"example : {scope}.archiveFor .{format_name} .linuxNode = {archive} := by decide +kernel"
    else:
        yield f"example : {scope}.archiveBytes = {archive} := by decide +kernel"
    for kind in ("node", "runner"):
        layout = layout_for(target, kind == "runner")
        if isa == "riscv64":
            yield f"example : {scope}.archiveFrom .{layout} = {scope}.archiveBytes := by decide +kernel"
        else:
            yield (f"example : {scope}.archiveFor .{format_name} .{layout} = "
                   f"{scope}.archiveFor .{format_name} .linuxNode := by decide +kernel")
        row = record[kind]
        code = list(bytes.fromhex(row["bytes"]))
        yield f"example : {scope}.bytes .{layout} = {code} := by decide +kernel"
        base = int(row["address"], 16)
        calls = {**{int(site): binding for site, binding in row["localBindings"].items()},
                 CALL_SITES[isa][-1]: record["importedCall"][kind]}
        for site, edge in zip(CALL_SITES[isa], ("domain", "challenge", "ephemeral", "destination", "digest", "verify"),
                              strict=True):
            call = calls[site]
            target_pc = int(call["destination"], 16)
            data = list(bytes.fromhex(call["callEncoding"]))
            yield f"example : ((({scope}.bytes .{layout}).drop {site}).take {len(data)}) = {data} := by decide +kernel"
            if isa == "riscv64":
                yield (f"example : ({scope}.Edge.{edge}.site .{layout}).offset = {site} ∧ "
                       f"{scope}.linkedAddress .{layout} + {scope}.Edge.{edge}.targetOffset .{layout} = "
                       f"{target_pc:#x}#64 := by decide +kernel")
            else:
                yield (f"example : {scope}.Edge.{edge}.offset = {site} ∧ "
                       f"{scope}.Edge.{edge}.destinationOffset .{layout} = {target_pc - base} ∧ "
                       f"{scope}.decodeAt .{layout} {site} = some ({scope}.Edge.{edge}.branch .{layout}) "
                       ":= by decide +kernel")
        if isa == "riscv64":
            yield f"example : {scope}.linkedAddress .{layout} = {base:#x}#64 := by decide +kernel"
        for symbol, offset in row["digest_offsets"].items():
            name = "SHA" if symbol == "crypto_sha256" else "Keccak"
            if isa == "x86_64":
                pc = f"{scope}.linked{name} .{layout} {base:#x}#64"
            else:
                fn = "shaAddress" if name == "SHA" else "keccakAddress"
                pc = f"Discv5.Hash.RISCV64.{fn} ({scope}.hashImage .{layout})"
            yield f"example : {pc} = {base + offset:#x}#64 := by decide +kernel"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the native checks with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("artifacts", "sums", "receipt", "llvm", "sha_source", "keccak_source"):
        parser.add_argument(name, type=Path)
    print(json.dumps(check(**vars(parser.parse_args())), indent=2))
