"""Bind the two x86-64 Hash CALL sites to their independent proof images."""
from pathlib import Path
import re
import runpy
import subprocess

helpers = runpy.run_path(str(Path(__file__).with_name("check_reseed_x86_equal.py")))
sha256 = helpers["sha256"]
file_hash = helpers["file_hash"]
native_range = helpers["native_range"]
RELOCATIONS = helpers["RELOCATIONS"]
SHA256_X86 = {**helpers["SHA256_X86"], "offset": 69}
KECCAK_X86 = {
    "repository": "asm-crypto",
    "revision": "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91",
    "module": "Proofs.Keccak256.X86Equal",
    "theorem": "Crypto.Keccak256.X86_64.keccak256.equal",
    "requirements": "Crypto.Keccak256.X86_64.keccak256.requirements",
    "symbol": "crypto_keccak256",
    "abi": "sysv-amd64",
    "offset": 76,
    "textSHA256": "b4bf0dc53d98ca1c874f564fdf72c8776a1568c469b579aa12b0dab55ac76266",
}
HASH_X86 = {"sha256": SHA256_X86, "keccak256": KECCAK_X86}
KECCAK_OBJECTS = {
    "linux": (64, "83d0f0eb996e95f6a8e1535c9bac4235edd78cf50ef7ecc4c9a6d134babcc9af"),
    "windows": (220, "41935fa5f6fdf531fea180ae20ed7c12579eef519ebe6fa3ae25a12f503453f7"),
    "macos": (472, "f5c56bb91a751125b2c4a0b5d4262b0aa087c9dc0b1a28d45b03ed066a27ac1e"),
}
FUNCTION = "discv5_hash"
PLACEHOLDER = bytes.fromhex("e800000000")


def keccak_image(source):
    model = (source / "lean/Models/Keccak256Image.lean").read_text()
    body = re.search(r"^namespace X86_64\n(.*?)^end X86_64$", model, re.M | re.S)[1]
    fields = []
    for name in ("instructions", "padding", "constants"):
        field = re.search(rf"^def {name} : .*? := (.*?)(?=^def |\Z)", body, re.M | re.S)[1]
        fields.append(bytes.fromhex(" ".join(re.findall(r"0x([\da-f]{2})\b", field))))
    image = b"".join(fields)
    if tuple(map(len, fields)) != (0x700, 0, 192) or sha256(image) != KECCAK_X86["textSHA256"]:
        raise ValueError("the pinned x86 Keccak code and constant extent differs")
    return image


def exact_artifacts(build, wrapper, tools, sha_source, keccak_source):
    sha_tools = runpy.run_path(str(sha_source / "tests/runner/check_x86_sha256_artifacts.py"))
    model = (sha_source / "lean/Models/X86SHA256Image.lean").read_text()
    sha_image = bytes.fromhex(" ".join(re.findall(r"0x([a-f0-9]{2})\b", model)))
    if (len(sha_image) != 1200 or sha256(sha_image) != SHA256_X86["textSHA256"]
        or sha_tools["image_source"](sha_image) != model):
        raise ValueError("the pinned x86 SHA-256 image differs")
    inputs = ((SHA256_X86, sha_image, "crypto-sha256.o",
               {os_name: (offset, digest) for os_name, (digest, offset) in sha_tools["OBJECTS"].items()}),
              (KECCAK_X86, keccak_image(keccak_source), "crypto-keccak.o", KECCAK_OBJECTS))
    if len(wrapper) != 99 or any(
        wrapper[spec["offset"]:spec["offset"] + 5] != PLACEHOLDER for spec, *_ in inputs):
        raise ValueError("the modeled x86 Hash extent or CALL placeholders differ")

    outputs = {}
    for os_name, (relocation, _) in RELOCATIONS.items():
        target = f"{os_name}-x86_64"
        folder = build / target
        section = "__text" if os_name == "macos" else ".text"
        archive = folder / "libasm-discv5.a"
        obj = folder / "discv5.o"
        members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
        if (members.count("discv5.o") != 1
            or subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes()):
            raise ValueError(f"{archive}: expected exactly one matching discv5.o")
        caller, body = native_range(obj, section, FUNCTION, len(wrapper), tools)
        actual = [(at - caller, kind, symbol)
                  for at, kind, symbol in tools["text_relocations"](obj, section)
                  if caller <= at < caller + len(wrapper)]
        undefined = subprocess.check_output(
            ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
        expected_relocations = []
        imports = {}
        for spec, image, object_name, object_ids in inputs:
            name = spec["symbol"]
            callee, symbol = relocation_symbols(os_name, name)
            dependency = folder / object_name
            offset, identity = object_ids[os_name]
            if (file_hash(dependency) != identity or dependency.read_bytes()[offset:offset + len(image)] != image
                or native_range(dependency, section, callee, len(image), tools)[1] != image):
                raise ValueError(f"{target}: native {name} code or constants differ")
            if undefined.count(callee) != 1:
                raise ValueError(f"{archive}: missing exact {name} import")
            site = spec["offset"]
            expected_relocations.append((site + 1, relocation, symbol))
            imports[name] = {
                "dependencyObjectSHA256": identity,
                "textSHA256": spec["textSHA256"],
                "archive": {"instruction": hex(caller + site), "type": relocation, "symbol": symbol},
            }
        if body != wrapper or sorted(actual) != sorted(expected_relocations):
            raise ValueError(f"{archive}: archived x86 Hash bytes or two direct relocations differ")

        record = {
            "profile": f"{os_name}-{SHA256_X86['abi']}-{helpers['PROFILE']}",
            "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
            "symbol": FUNCTION, "nativeSymbol": FUNCTION,
            "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": len(wrapper)},
            "importedCalls": imports,
        }
        for kind in ("runner", "node"):
            path = folder / (kind + (".exe" if os_name == "windows" else ""))
            caller, body = native_range(path, section, FUNCTION, len(wrapper), tools)
            canonical = bytearray(body)
            spans = [(caller, caller + len(wrapper))]
            for spec, image, _, _ in inputs:
                name = spec["symbol"]
                callee, _ = relocation_symbols(os_name, name)
                destination, linked = native_range(path, section, callee, len(image), tools)
                site = spec["offset"]
                encoding = body[site:site + 5]
                if (linked != image or destination % 16 or encoding[0] != 0xe8
                    or caller + site + 5 + int.from_bytes(encoding[1:], "little", signed=True) != destination):
                    raise ValueError(f"{path}: linked {name} image or CALL differs")
                end = destination + len(image)
                if any(max(lo, destination) < min(hi, end) for lo, hi in spans):
                    raise ValueError(f"{path}: linked Hash and digest images overlap")
                spans.append((destination, end))
                tools["check_linked_mapping"](path, os_name, destination, len(image))
                canonical[site:site + 5] = PLACEHOLDER
                imports[name][kind] = {"instruction": hex(caller + site), "destination": hex(destination),
                                        "callEncoding": encoding.hex()}
            if canonical != wrapper:
                raise ValueError(f"{path}: linked x86 Hash instructions differ")
            tools["check_linked_mapping"](path, os_name, caller, len(wrapper))
            record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": len(wrapper)}
        outputs[target] = record
    return outputs


def relocation_symbols(os_name, name):
    callee = "_" + name if os_name == "macos" else name
    return callee, callee + "-0x4" if os_name == "linux" else callee


def check_receipt(target, record, evidence):
    os_name = target.removesuffix("-x86_64")
    if set(evidence) != {leaf["symbol"] for leaf in HASH_X86.values()}:
        raise ValueError(f"{target}: unexpected x86 Hash import set")
    for spec in HASH_X86.values():
        name = spec["symbol"]
        row = evidence[name]
        site = spec["offset"]
        _, symbol = relocation_symbols(os_name, name)
        if (set(row) != {"archive", "runner", "node", "dependencyObjectSHA256", "textSHA256"}
            or row["textSHA256"] != spec["textSHA256"]
            or not re.fullmatch(r"[0-9a-f]{64}", row["dependencyObjectSHA256"])
            or row["archive"] != {"instruction": hex(int(record["archive"]["address"], 16) + site),
                                  "type": RELOCATIONS[os_name][0], "symbol": symbol}):
            raise ValueError(f"{target}: incomplete archived {name} binding")
        for kind in ("runner", "node"):
            linked = row[kind]
            instruction = int(record[kind]["address"], 16) + site
            if (set(linked) != {"instruction", "destination", "callEncoding"}
                or not re.fullmatch(r"e8[0-9a-f]{8}", linked["callEncoding"])
                or linked["instruction"] != hex(instruction)
                or linked["destination"] != hex(instruction + 5 + int.from_bytes(
                    bytes.fromhex(linked["callEncoding"])[1:], "little", signed=True))):
                raise ValueError(f"{target}: wrong {kind} linked {name} call")
