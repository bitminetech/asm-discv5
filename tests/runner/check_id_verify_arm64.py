"""Match the ARM64 ID verification wrapper to the exact staged executables."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy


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
    sha = bytes.fromhex((sha_source / "lean/Models/arm64-sha256.text.hex").read_text())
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
