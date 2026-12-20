"""Match the ARM64 ID verification wrapper to the exact staged executables."""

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
NATIVE = runpy.run_path(
    str(ROOT / "lean/ImportedProofs/Secp256k1PointDouble/check_native.py")
)
MODEL = ROOT / "lean/Models/Discv5IDVerifyARM64.lean"
COPY_MODEL = ROOT / "lean/Models/Discv5CopyImage.lean"
HASH_MODEL = ROOT / "lean/ImportedProofs/Discv5HashARM64/Model.lean"
LINK_MODEL = ROOT / "lean/Proofs/Discv5IDVerifyARM64Calls.lean"
HASH_TOOLS = runpy.run_path(str(ROOT / "tests/runner/check_hash_import.py"))
SHA256_IMAGE = "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744"
HASH_CALLS = {0x48: "discv5_copy", 0x58: "crypto_sha256", 0x60: "crypto_keccak256"}
TARGETS = ("linux-arm64", "macos-arm64", "windows-arm64")
CALLS = {
    0x44: "discv5_copy",
    0x50: "discv5_copy",
    0x5c: "discv5_copy",
    0x68: "discv5_copy",
    0x7c: "discv5_hash",
    0x90: "crypto_secp256k1_verify",
}
LOCAL_CALLS = [{"function": name, "offset": site} for site, name in CALLS.items() if name.startswith("discv5_")]
VERIFY_ARM64 = {
    "repository": "asm-crypto",
    "revision": "8d5954e13d12a42427acdfe4004679ca1c569168",
    "module": "ImportedProofs.Secp256k1Verify.ARM64.Serial",
    "theorem": "Discv5.Imported.Secp256k1Verify.ARM64.Entry.serial",
    "requirements": "ARM64.crypto_secp256k1_verify.requirements",
    "publicTheorem": "Discv5.Imported.Secp256k1Verify.ARM64.WrapperPublic.scheduled_trace",
    "symbol": "crypto_secp256k1_verify",
    "abi": "aapcs64",
    "offset": 0x90,
    "textSHA256": "43e8b2daade65ef5081683afbbf3959f20dacc5c0307305114cc190c9b67b403",
}



def target_layout(target, binary):
    if target == "windows-arm64":
        return "windows"
    if binary == "runner":
        return "unixRunner"
    return target.split("-", 1)[0] + "Node"


def model_words(layout):
    text = MODEL.read_text()
    model = text.split("def words", 1)[1].split("def program", 1)[0]
    branched_word = re.search(rf"\| \.{layout} => (0x[0-9a-f]{{8}})", text)[1]
    parts = re.findall(r"0x[0-9a-f]{8}|verifyBranch layout", model)
    words = [int(branched_word if part == "verifyBranch layout" else part, 16) for part in parts]
    assert len(words) == 47
    return b"".join(word.to_bytes(4, "little") for word in words)


def word_bytes(words):
    return b"".join(int(word, 16).to_bytes(4, "little") for word in words)


def check_hash_and_copy(path, layout, section_begin, section, names, llvm, sha, keccak):
    def check_bytes(symbol, expected):
        offset = names[symbol] - section_begin
        assert offset >= 0 and section[offset:offset + len(expected)] == expected, (path, symbol)

    copy = COPY_MODEL.read_text().split("def arm64", 1)[1].split("def x86_64", 1)[0]
    check_bytes("discv5_copy", word_bytes(re.findall(r"0x[0-9a-f]{8}", copy)))
    check_bytes("crypto_sha256", sha)
    check_bytes("crypto_keccak256", keccak)

    entry = names["discv5_hash"]
    model = HASH_MODEL.read_text().split("def words", 1)[1].split("def program", 1)[0]
    words = re.findall(r"0x[0-9a-f]{8}|calls\.(?:copy|sha|keccak)", model)
    assert len(words) == 33
    links = LINK_MODEL.read_text().split("def hashCalls", 1)[1].split("theorem hash_links", 1)[0]
    encoded = re.search(rf"\| \.{layout} => ⟨([^⟩]+)⟩", links)[1].split(", ")
    assert len(encoded) == len(HASH_CALLS)
    for (site, target), word in zip(HASH_CALLS.items(), encoded, strict=True):
        displacement = names[target] - (entry + site)
        assert displacement % 4 == 0 and -(1 << 27) <= displacement < (1 << 27), (path, target)
        assert words[site // 4].startswith("calls.")
        assert int(word, 16) == 0x94000000 | ((displacement // 4) & ((1 << 26) - 1)), (path, target)
        words[site // 4] = word
    check_bytes("discv5_hash", word_bytes(words))
    instructions = NATIVE["disassemble"](path, entry, entry + len(words) * 4, llvm)
    actual = {address - entry: int(operands.split()[0], 16)
              for address, op, operands in instructions if op == "bl"}
    assert actual == {site: names[symbol] for site, symbol in HASH_CALLS.items()}, path
    return {hex(site): target - entry for site, target in actual.items()}


def check_image(path, layout, checksum, verifier, llvm, sha, keccak):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == checksum, path
    section_begin, section = NATIVE["image"](path, llvm)
    names = {
        name: int(address, 16)
        for address, name in re.findall(
            r"^([0-9a-f]+) [tT] _?(discv5_id_verify|discv5_copy|discv5_hash|crypto_sha256|crypto_keccak256|crypto_secp256k1_verify)$",
            NATIVE["run"](llvm / "llvm-nm", "-an", path),
            re.MULTILINE,
        )
    }
    entry = names["discv5_id_verify"]
    wrapper = model_words(layout)
    position = entry - section_begin
    assert position >= 0 and section[position:position + len(wrapper)] == wrapper, path
    instructions = NATIVE["disassemble"](path, entry, entry + len(wrapper), llvm)
    assert [address for address, _, _ in instructions] == list(range(entry, entry + len(wrapper), 4))
    actual = {
        address - entry: int(operands.split()[0], 16)
        for address, op, operands in instructions if op == "bl"
    }
    assert actual == {site: names[symbol] for site, symbol in CALLS.items()}, path
    assert [op for _, op, _ in instructions if op in {"ret", "br", "blr", "svc"}] == ["ret"], path
    adr = instructions[15]
    assert adr[1] == "adr" and int(adr[2].split()[1], 16) == entry - 0x258, path
    domain = entry - section_begin - 0x258
    assert domain >= 0 and section[domain:domain + 27] == b"discovery v5 identity proof", path
    assert verifier["sha256"] == checksum, path
    assert verifier["mapped_text"] == [section_begin, section_begin + len(section)], path
    assert names["crypto_secp256k1_verify"] == section_begin + verifier["entry_offset"], path
    file_offset = raw.find(section)
    assert file_offset >= 0 and raw.find(section, file_offset + 1) == -1, path
    assert file_offset == verifier["file_offset"], path
    hash_offsets = check_hash_and_copy(path, layout, section_begin, section, names, llvm, sha, keccak)
    return {
        "sha256": checksum,
        "mapped_text": verifier["mapped_text"],
        "file_offset": file_offset,
        "entry_offset": position,
        "call_offsets": {hex(site): target - entry for site, target in actual.items()},
        "domain_offset": -0x258,
        "hash_call_offsets": hash_offsets,
    }


def check(artifacts, checksums, receipt, llvm, sha_source, keccak_source):
    sha_tools = runpy.run_path(str(sha_source / "tests/runner/check_arm64_artifacts.py"))
    sha = sha_tools["model_image"](sha_source)
    assert sha_tools["render_program"](sha) == (sha_source / "lean/Models/ARM64SHA256Image.lean").read_text()
    assert hashlib.sha256(sha).hexdigest() == SHA256_IMAGE, sha_source
    keccak = HASH_TOOLS["keccak_image"](keccak_source)
    expected = {path: checksum for checksum, path in (line.split() for line in checksums.read_text().splitlines())}
    providers = {(row["target"], row["artifact"]): row for row in json.loads(receipt.read_text())}
    result = {}
    for target in TARGETS:
        for binary in ("node", "runner"):
            filename = binary + (".exe" if target == "windows-arm64" else "")
            path = artifacts / target / filename
            relative = f"{artifacts.name}/{target}/{filename}"
            result[f"{target}/{filename}"] = check_image(
                path, target_layout(target, binary), expected[relative], providers[target, filename], llvm, sha, keccak
            )
    return result


def normalized_body(body):
    normalized = bytearray(body)
    for site in CALLS:
        normalized[site:site + 4] = b"\x00\x00\x00\x94"
    return bytes(normalized)


def check_archive(directory, os_name, expected, tools, arm64_calls, llvm):
    archive = directory / "libasm-discv5.a"
    members = subprocess.check_output([llvm / "llvm-ar", "t", archive], text=True).splitlines()
    assert members.count("discv5.o") == 1, archive
    obj = directory / "discv5.o"
    assert obj.read_bytes() == subprocess.check_output([llvm / "llvm-ar", "p", archive, obj.name]), archive
    symbols = NATIVE["run"](llvm / "llvm-nm", "--defined-only", obj)
    section_name = "__text" if os_name == "macos" else ".text"
    section, text = tools["text_bytes"](obj, section_name)
    prefix = "_" if os_name == "macos" else ""
    def address(name):
        matches = {int(raw, 16) for raw in re.findall(
            rf"^([0-9a-f]+) [Tt] {re.escape(prefix)}?{name}$" if prefix
            else rf"^([0-9a-f]+) [Tt] {name}$", symbols, re.M)}
        assert len(matches) == 1, (archive, name, matches)
        return next(iter(matches))

    entry = address("discv5_id_verify")
    position = entry - section
    body = bytes(text[position:position + len(expected)])
    assert position >= 0 and len(body) == 188 and normalized_body(body) == expected, archive
    relocs = {at - entry: (kind, symbol) for at, kind, symbol in tools["text_relocations"](obj, section_name)
              if entry <= at < entry + len(body)}
    relocation = HASH_TOOLS["RELOCATIONS"][os_name]
    expected_relocs = {0x90: (relocation, prefix + CALLS[0x90])}
    if os_name == "windows":
        expected_relocs.update({site: (relocation, name) for site, name in CALLS.items()})
    assert relocs == expected_relocs, archive
    edges = arm64_calls(body, [{"offset": site} for site in CALLS])
    local_bindings = {}
    for site, name in CALLS.items():
        if site in relocs:
            assert edges[site] == site, (archive, name)
        else:
            assert entry + edges[site] == address(name), (archive, name)
        if name.startswith("discv5_"):
            local_bindings[site] = {"instruction": hex(entry + site), "destination": hex(address(name))}
    domain = position + tools["data_offset"]("arm64", body, 0x3c)
    assert domain == position - 0x258 and bytes(text[domain:domain + 27]) == b"discovery v5 identity proof"
    assert not any(at < section + domain + 27 and section + domain < at + tools["relocation_width"](kind, name)
                   for at, kind, name in tools["text_relocations"](obj, section_name)), archive
    return {"sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
            "address": hex(entry), "length": len(body), "localBindings": local_bindings,
            "localRelocations": [{"offset": site, "type": kind, "symbol": symbol}
                                 for site, (kind, symbol) in sorted(relocs.items())]}


def check_registered(build, expected, tools, arm64_calls, llvm, sha_source, keccak_source, supplier):
    """Check the archive template and every staged linked image against pinned providers."""
    assert len(expected) == 188
    assert all(normalized_body(model_words(target_layout(target, binary))) == expected
               for target in TARGETS for binary in ("node", "runner"))
    verify = runpy.run_path(str(ROOT / "tests/runner/check_secp256k1_verify_native.py"))
    with tempfile.TemporaryDirectory(prefix="discv5-id-verify-native-") as temporary:
        manifest = Path(temporary) / "executables.sha256"
        entries = []
        for target in verify["decompress"].point_add.TARGETS:
            for binary in ("node", "runner"):
                name = binary + (".exe" if target.startswith("windows-") else "")
                digest = hashlib.sha256((build / target / name).read_bytes()).hexdigest()
                entries.append(f"{digest}  {build.name}/{target}/{name}\n")
        manifest.write_text("".join(entries))
        verified = Path(temporary) / "verified.json"
        verify_bytes, _, _ = verify["model"]("ARM64")
        assert hashlib.sha256(verify_bytes).hexdigest() == VERIFY_ARM64["textSHA256"]
        with redirect_stdout(sys.stderr):
            verified_rows = verify["check"](build, manifest, supplier, llvm)
        verified.write_text(json.dumps(verified_rows))
        provider_rows = {(row["target"], row["artifact"]): row for row in verified_rows}
        linked = check(build, manifest, verified, llvm, sha_source, keccak_source)
    artifacts = {}
    for target in TARGETS:
        os_name = target.split("-", 1)[0]
        record = {"profile": f"{os_name}-aapcs64-position-independent-core-imported-call",
                  "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                  "symbol": "discv5_id_verify", "nativeSymbol": "_discv5_id_verify" if os_name == "macos"
                  else "discv5_id_verify",
                  "archive": check_archive(build / target, os_name, expected, tools, arm64_calls, llvm)}
        record["importedCall"] = {"textSHA256": VERIFY_ARM64["textSHA256"],
                                  "archive": next(item for item in record["archive"]["localRelocations"]
                                                  if item["offset"] == VERIFY_ARM64["offset"])}
        for binary in ("node", "runner"):
            filename = binary + (".exe" if os_name == "windows" else "")
            row = linked[f"{target}/{filename}"]
            address = row["mapped_text"][0] + row["entry_offset"]
            body = model_words(target_layout(target, binary))
            bindings = {site: {"instruction": hex(address + site),
                               "destination": hex(address + row["call_offsets"][hex(site)]),
                               "callEncoding": body[site:site + 4].hex()} for site in CALLS}
            record["importedCall"][binary] = {
                **bindings[VERIFY_ARM64["offset"]],
                "provider": provider_rows[target, filename],
            }
            record[binary] = {**row, "address": hex(address), "length": len(expected),
                              "localBindings": {site: bindings[site] for site in CALLS
                                                if site != VERIFY_ARM64["offset"]}}
        artifacts[target] = record
    return artifacts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the native checks with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("checksums", type=Path)
    parser.add_argument("verify_receipt", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("sha_source", type=Path)
    parser.add_argument("keccak_source", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.artifacts, args.checksums, args.verify_receipt, args.llvm,
                           args.sha_source, args.keccak_source), indent=2))
