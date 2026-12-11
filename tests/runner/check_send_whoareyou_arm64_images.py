"""Verify ARM64 WHOAREYOU native call sites and loaded dependency images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess


RUNNER = Path(__file__).resolve().parent
ROOT = RUNNER.parents[1]
TOOLS = runpy.run_path(str(RUNNER / "check_byte_helper_images.py"))
CALLER = "discv5_send_whoareyou"
AES = "crypto_aes128_ctr"
CALLS = {
    104: "discv5_copy", 124: AES, 172: "discv5_copy",
    184: "discv5_copy", 196: "discv5_send_packet",
}
AES_SOURCE_SHA256 = "5232ba5293935daf6281036d5ced5fce719e810bfb38ba724152e5c1440c0572"
AES_ARM64_ASSEMBLY_BLOB = "6e83f09357b5053dd3b7edf64da7dfb490c1f13b"
AES_NATIVE_PIN = "6df4597fa0c3584d5eef4f89cbc647797316853d"
AES_PROOF_PIN = "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91"
CTR_ARM64 = {
    "repository": "asm-crypto",
    "revision": AES_PROOF_PIN,
    "module": "Proofs.AES128CTR.ARM64WrapperBaseline",
    "theorem": "Crypto.AES128CTR.ARM64.aes128_ctr.equal",
    "requirements": "Crypto.AES128CTR.ARM64.aes128_ctr.requirements",
    "symbol": AES,
    "abi": "aapcs64",
    "offset": 124,
    "referenceTheorem": "Discv5.SendWhoareyou.reference_agrees",
}
LOCAL_CALLS = [{"function": target, "offset": at} for at, target in CALLS.items() if target != AES]
ACTION_CALLS = {96: "discv5_zero"}
SEND_CALLS = {60: "discv5_action", 84: "discv5_copy", 104: "discv5_copy"}
RELOCATIONS = {
    "linux": "R_AARCH64_CALL26",
    "windows": "IMAGE_REL_ARM64_BRANCH26",
    "macos": "ARM64_RELOC_BRANCH26",
}
PLACEHOLDER = bytes.fromhex("00000094")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def words(path, name, *, replace_calls=False):
    source = path.read_text()
    body = re.search(rf"^def {name} .*?:=\s*\[([^]]*)\]", source, re.M)[1]
    if replace_calls:
        body = re.sub(r"calls\.\w+", "0x94000000", body)
    return b"".join(int(word.strip(), 16).to_bytes(4, "little") for word in body.split(","))


class Text:
    def __init__(self, path, os_name):
        self.path = path
        self.os_name = os_name
        self.section = "__text" if os_name == "macos" else ".text"
        self.symbols = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
        self.base, self.data = TOOLS["text_bytes"](path, self.section)

    def address(self, name):
        return TOOLS["symbol_address"](self.symbols, name)

    def read(self, base, count):
        offset = base - self.base
        if not 0 <= offset <= len(self.data) - count:
            raise ValueError(f"{self.path}: invalid text span at {base:#x}")
        return bytes(self.data[offset:offset + count])


def call_image(image, symbol, expected, edges, archive=False):
    pc = image.address(symbol)
    actual = image.read(pc, len(expected))
    deltas = {}
    for site in edges:
        word = int.from_bytes(actual[site:site + 4], "little")
        if word >> 26 != 0b100101:
            raise ValueError(f"{image.path}: {symbol}+{site:#x} is not BL")
        imm = word & 0x3ffffff
        deltas[site] = site + 4 * (imm - (1 << 26) if imm >= 1 << 25 else imm)
    relocated = {}
    if archive:
        relocated = {
            address - pc: (kind, to)
            for address, kind, to in TOOLS["text_relocations"](image.path, image.section)
            if pc <= address < pc + len(expected)
        }
        required = {}
        for site, to in edges.items():
            if to == AES or image.os_name == "windows":
                name = "_" + to if image.os_name == "macos" else to
                required[site] = (RELOCATIONS[image.os_name], name)
        if required != relocated:
            raise ValueError(f"{image.path}: {symbol} relocation table differs")
    normalized = bytearray(actual)
    report = {}
    for site, to in edges.items():
        if site in relocated:
            if actual[site:site + 4] != PLACEHOLDER:
                raise ValueError(f"{image.path}: {symbol} nonzero relocation addend")
            report[site] = {"address": hex(pc + site), "relocation": relocated[site]}
        else:
            name = "_" + to if image.os_name == "macos" and to == AES else to
            target = image.address(name)
            if pc + deltas[site] != target:
                raise ValueError(f"{image.path}: {symbol} branch at {site:#x} misses {to}")
            report[site] = {"address": hex(pc + site), "destination": hex(target),
                            "encoding": actual[site:site + 4].hex()}
        if expected[site:site + 4] == PLACEHOLDER:
            normalized[site:site + 4] = PLACEHOLDER
        elif site in relocated:
            delta = image.address(to) - (pc + site)
            if delta % 4 or not -(1 << 27) <= delta < (1 << 27):
                raise ValueError(f"{image.path}: {symbol} relocation is out of range")
            normalized[site:site + 4] = (0x94000000 | ((delta // 4) & 0x3ffffff)).to_bytes(4, "little")
    if normalized != expected:
        raise ValueError(f"{image.path}: {symbol} instructions differ from Lean")
    return {"address": hex(pc), "length": len(expected), "sites": report}


def aes_reference(crypto):
    aes = runpy.run_path(str(crypto / "tests/runner/check_aes128_ctr_linked_images.py"))
    source_path = crypto / aes["IMAGE"]
    if digest(source_path) != AES_SOURCE_SHA256:
        raise ValueError("AES proof image does not match the pinned assembly model")
    asm = crypto / "asm/core/arm64/aes.s"
    blob = subprocess.check_output(["git", "hash-object", asm], text=True).strip()
    if blob != AES_ARM64_ASSEMBLY_BLOB:
        raise ValueError("AES assembly differs between the native and proof pins")
    source = source_path.read_text()
    instructions = aes["recorded_instructions"](source)
    body = re.search(r"^namespace ARM64\n(.*?)^end ARM64$", source, re.M | re.S)[1]
    ranges = {
        name: (int(re.search(rf"^def {name}Offset : Nat := (0x[\da-f]+)$", body, re.M)[1], 16),
               b"".join(instructions["arm64", name]))
        for name in aes["ROUTINES"]
    }
    offset = int(re.search(r"^def literalsOffset : Nat := (0x[\da-f]+)$", body, re.M)[1], 16)
    literal_bytes = re.search(r"^def literals : Array UInt8 := #\[(.*?)\]", body, re.M | re.S)[1]
    ranges["literals"] = offset, bytes.fromhex(" ".join(re.findall(r"0x([\da-f]{2})", literal_bytes)))
    return aes, ranges


def check_crypto_source(crypto):
    def git(*args):
        return subprocess.check_output(["git", "-C", crypto, *args])

    if git("rev-parse", "HEAD").decode().strip() != AES_PROOF_PIN or git("status", "--porcelain", "--untracked-files=all"):
        raise ValueError("expected the exact clean AES CTR proof source")
    asm = "asm/core/arm64/aes.s"
    if git("show", f"{AES_NATIVE_PIN}:{asm}") != git("show", f"{AES_PROOF_PIN}:{asm}"):
        raise ValueError("native and proved AES assembly differ")


def check(build, crypto, root=ROOT, expected_body=None, expected_copy=None):
    check_crypto_source(crypto)
    if (root / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-crypto {AES_NATIVE_PIN}") != 1:
        raise ValueError("native dependency recipe differs from the AES pin")
    caller = words(root / "lean/ImportedProofs/Discv5SendWhoareyouARM64/Image.lean",
                   "words", replace_calls=True)
    send = words(root / "lean/Models/Discv5SendPacketARMImage.lean", "arm64Words")
    copy = words(root / "lean/Models/Discv5CopyImage.lean", "arm64")
    action = words(root / "lean/Models/Discv5ActionARM64.lean", "words")
    zero = words(root / "lean/Models/Discv5ZeroARM64.lean", "words")
    if expected_body is not None and caller != expected_body:
        raise ValueError("the exported WHOAREYOU requirements image differs from the caller model")
    if expected_copy is not None and copy != expected_copy:
        raise ValueError("the exported Copy requirements image differs from the linked callee model")
    aes, expected = aes_reference(crypto)
    for symbol, data, size in [(CALLER, caller, 228), ("discv5_send_packet", send, 136),
                               ("discv5_copy", copy, 48)]:
        if len(data) != size:
            raise ValueError(f"{symbol}: incorrect proof image extent")
    output = {}
    for os_name in RELOCATIONS:
        target = f"{os_name}-arm64"
        folder = build / target
        archive = folder / "libasm-discv5.a"
        if subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines().count("discv5.o") != 1:
            raise ValueError(f"{archive}: ambiguous discv5 archive member")
        obj = folder / "discv5.o"
        if subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes():
            raise ValueError(f"{archive}: archive bytes differ from {obj}")
        record = {
            "profile": f"{os_name}-aapcs64-position-independent-core-imported-call",
            "symbol": CALLER,
            "nativeSymbol": CALLER,
            "loadMapping": "pc = linked symbol address + image loader slide + instruction offset",
            "archive": {"sha256": digest(archive)},
        }
        dependency = folder / "crypto-aes.o"
        imported = "_" + AES if os_name == "macos" else AES
        undef = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True)
        if undef.splitlines().count(imported) != 1:
            raise ValueError(f"{archive}: expected one unresolved public CTR dependency")
        if subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", dependency]):
            raise ValueError(f"{dependency}: unexpected external AES dependency")
        actual = aes["native_image"](dependency, target, expected, "llvm-nm", "llvm-objdump")
        if actual != expected:
            raise ValueError(f"{dependency}: instructions, offsets, or literal table differ from Lean")
        record["dependency"] = {"sha256": digest(dependency)}
        for kind in ("archive", "runner", "node"):
            path = obj if kind == "archive" else folder / (kind + (".exe" if os_name == "windows" else ""))
            image = Text(path, os_name)
            report = record.setdefault(kind, {"sha256": digest(path)})
            binding = call_image(image, CALLER, caller, CALLS, archive=kind == "archive")
            report.update(address=binding["address"], length=binding["length"], calls=binding["sites"])
            if kind == "archive":
                report["objectSHA256"] = digest(obj)
            report["localBindings"] = {
                site: {"instruction": details["address"], "destination": hex(image.address(CALLS[site]))}
                for site, details in binding["sites"].items() if CALLS[site] != AES
            }
            report["sendCalls"] = call_image(image, "discv5_send_packet", send, SEND_CALLS, archive=kind == "archive")
            report["actionCalls"] = call_image(image, "discv5_action", action, ACTION_CALLS, archive=kind == "archive")
            for symbol, expected_leaf in (("discv5_copy", copy), ("discv5_zero", zero)):
                if image.read(image.address(symbol), len(expected_leaf)) != expected_leaf:
                    raise ValueError(f"{path}: {symbol} image differs from Lean")
            if kind != "archive":
                placed = [(image.address(name), len(data)) for name, data in (
                    (CALLER, caller), ("discv5_send_packet", send), ("discv5_copy", copy),
                    ("discv5_action", action), ("discv5_zero", zero))]
                base = image.address("_" + AES if os_name == "macos" else AES)
                report["aesAddress"] = hex(base)
                record[kind]["ctrBase"] = hex(base)
                for name, (off, data) in expected.items():
                    if name != "literals":
                        native_name = ("_" if os_name == "macos" and name == "ctr" else "") + aes["ROUTINES"][name][0]
                        if image.address(native_name) != base + off:
                            raise ValueError(f"{path}: {name} linked entry does not match the proof")
                    if image.read(base + off, len(data)) != data:
                        raise ValueError(f"{path}: linked AES {name} bytes differ")
                    placed.append((base + off, len(data)))
                placed.sort()
                if any(at + count > following for (at, count), (following, _) in zip(placed, placed[1:])):
                    raise ValueError(f"{path}: linked routine images overlap")
                for at, count in placed:
                    TOOLS["check_linked_mapping"](path, os_name, at, count)
        output[target] = record
    return output


def receipt_site(record, offset):
    return record["calls"].get(offset, record["calls"].get(str(offset)))


def check_receipt(target, record):
    os_name = target.removesuffix("-arm64")
    if target != f"{os_name}-arm64" or os_name not in RELOCATIONS:
        raise ValueError(f"{target}: unrecognized ARM64 WHOAREYOU target")
    if record["profile"] != f"{os_name}-aapcs64-position-independent-core-imported-call":
        raise ValueError(f"{target}: WHOAREYOU ABI differs")
    for kind in ("archive", "runner", "node"):
        row = record[kind]
        entry = int(row["address"], 16)
        if entry % 4 or row["length"] != 228 or set(map(int, row["calls"])) != set(CALLS):
            raise ValueError(f"{target}/{kind}: wrong caller alignment, extent, or call sites")
        for offset, symbol in CALLS.items():
            site = receipt_site(row, offset)
            pc = entry + offset
            if site["address"] != hex(pc):
                raise ValueError(f"{target}/{kind}: wrong instruction address for {symbol}")
            if kind == "archive":
                if offset == 124 or os_name == "windows":
                    name = "_" + symbol if os_name == "macos" else symbol
                    if tuple(site["relocation"]) != (RELOCATIONS[os_name], name):
                        raise ValueError(f"{target}: wrong archive branch relocation for {symbol}")
                continue
            word = int.from_bytes(bytes.fromhex(site["encoding"]), "little")
            imm = word & 0x3ffffff
            destination = pc + 4 * (imm - (1 << 26) if imm >= 1 << 25 else imm)
            if word >> 26 != 37 or site["destination"] != hex(destination):
                raise ValueError(f"{target}/{kind}: wrong destination for {symbol}")


def lean_bindings(record):
    examples = []
    for kind in ("runner", "node"):
        row = record[kind]
        args = " ".join(f"{a}#64" for a in (
            row["address"], receipt_site(row, 104)["destination"],
            receipt_site(row, 124)["destination"], receipt_site(row, 196)["destination"]))
        encodings = ", ".join(
            f'{int.from_bytes(bytes.fromhex(receipt_site(row, site)["encoding"]), "little"):#x}#32'
            for site in CALLS)
        examples.append(
            f'example : (Crypto.AES128CTR.ARM64.CtrRoutine.wrapper.address {row["ctrBase"]}#64)'
            f' = {receipt_site(row, 124)["destination"]}#64 := by decide +kernel')
        examples.append(
            f"example : Discv5.SendWhoareyou.ARM64.Relocations {args} ⟨{encodings}⟩ := by"
            " constructor <;> decide +kernel")
    return examples


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--crypto", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.crypto), indent=2))
