"""Check the x86-64 and RV64 identity wrappers against the staged native executables."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
NATIVE = runpy.run_path(str(ROOT / "lean/ImportedProofs/Secp256k1PointDouble/check_native.py"))
X86_HASH = runpy.run_path(str(ROOT / "tests/runner/check_hash_x86_equal.py"))
RV_HASH = runpy.run_path(str(ROOT / "tests/runner/check_hash_riscv64_equal.py"))
MODEL = ROOT / "lean/Models/Discv5IDVerifyNativeImage.lean"
COPY = ROOT / "lean/Models/Discv5CopyImage.lean"
TARGETS = ("linux-x86_64", "macos-x86_64", "windows-x86_64", "linux-riscv64")
SYMBOLS = ("discv5_id_verify", "discv5_copy", "discv5_hash", "crypto_sha256",
           "crypto_keccak256", "crypto_secp256k1_verify")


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


def check_image(path, target, checksum, verifier, llvm, sha_source, keccak_source):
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

    def extract(symbol, expected):
        offset = names[symbol] - text_begin
        assert offset >= 0 and text[offset:offset + len(expected)] == expected, (path, symbol)

    entry = names["discv5_id_verify"]
    riscv = target.endswith("riscv64")
    runner = path.name.startswith("runner")
    model = wrapper_model(riscv, layout_for(target, runner))
    assert len(model) == (152 if riscv else 181)
    extract("discv5_id_verify", model)
    copy = COPY.read_text().split("def riscv64" if riscv else "def x86_64", 1)[1]
    extract("discv5_copy", octets(copy.split("def ", 1)[0]))
    if riscv:
        check_hash_rv(extract, names, runner, keccak_source, path, llvm)
        sites, call, stop = (0x36, 0x40, 0x4a, 0x54, 0x62, 0x70), "jal", 150
        hi = int.from_bytes(model[0x2c:0x30], "little", signed=True) >> 12 << 12
        lo = int.from_bytes(model[0x30:0x34], "little", signed=True) >> 20
        domain = 0x2c + hi + lo
        expected_return = "ret"
    else:
        check_hash_x86(extract, names, sha_source, keccak_source)
        sites, call, stop = (0x36, 0x46, 0x56, 0x66, 0x7d, 0x94), "callq", 181
        domain = 0x31 + int.from_bytes(model[0x2d:0x31], "little", signed=True)
        expected_return = "retq"
    domain_index = entry - text_begin + domain
    assert domain_index >= 0 and text[domain_index:domain_index + 27] == b"discovery v5 identity proof", path
    instructions = NATIVE["disassemble"](path, entry, entry + stop, llvm)
    assert len(instructions) == (61 if riscv else 50) and instructions[-1][1] == expected_return, path
    actual = {pc - entry: int(args.split()[0], 16) for pc, op, args in instructions if op == call}
    targets = ["discv5_copy"] * 4 + ["discv5_hash", "crypto_secp256k1_verify"]
    assert actual == {site: names[name] for site, name in zip(sites, targets, strict=True)}, path
    assert not any(op in {"syscall", "ecall", "jalr"} for _, op, _ in instructions), path
    return {
        "sha256": checksum,
        "mapped_text": mapping,
        "file_offset": file_offset,
        "entry_offset": entry - text_begin,
        "call_offsets": {hex(site): address - entry for site, address in actual.items()},
        "domain_offset": domain,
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


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the native checks with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("artifacts", "sums", "receipt", "llvm", "sha_source", "keccak_source"):
        parser.add_argument(name, type=Path)
    print(json.dumps(check(**vars(parser.parse_args())), indent=2))
