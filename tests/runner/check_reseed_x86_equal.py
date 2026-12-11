"""Bind the x86 Reseed direct call to the independently proved SHA-256 image."""
import hashlib
from pathlib import Path
import re
import runpy
import subprocess


SHA256_X86 = {
    "repository": "asm-crypto",
    "revision": "6df4597fa0c3584d5eef4f89cbc647797316853d",
    "module": "Proofs.X86_64.NativeEqual",
    "theorem": "Crypto.X86_64.sha256.equal",
    "requirements": "Crypto.X86_64.NativeRequirements.requirements",
    "symbol": "crypto_sha256",
    "abi": "sysv-amd64",
    "offset": 127,
    "textSHA256": "b022387787ecadcf7a4b1bdd10decabaa2cabff7ccfa158e2b24d5f1775a3a31",
}
RELOCATIONS = {
    "linux": ("R_X86_64_PLT32", "crypto_sha256-0x4"),
    "windows": ("IMAGE_REL_AMD64_REL32", "crypto_sha256"),
    "macos": ("X86_64_RELOC_BRANCH", "_crypto_sha256"),
}
PROFILE = "position-independent-core-imported-call"
FUNCTION = "discv5_reseed"
PLACEHOLDER = bytes.fromhex("e800000000")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return sha256(path.read_bytes())


def native_range(path, section, symbol, size, tools):
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
    address = tools["symbol_address"](symbols, symbol)
    base, data = tools["text_bytes"](path, section)
    offset = address - base
    if not 0 <= offset <= len(data) - size:
        raise ValueError(f"{path}: {symbol} is outside its text section")
    return address, bytes(data[offset:offset + size])


def exact_artifacts(build, wrapper, tools, source, *, spec=SHA256_X86,
                    function=FUNCTION, extent=147):
    site = spec["offset"]
    continuation = site + len(PLACEHOLDER)
    sha_tools = runpy.run_path(str(source / "tests/runner/check_x86_sha256_artifacts.py"))
    model = (source / "lean/Models/X86SHA256Image.lean").read_text()
    expected = bytes.fromhex(" ".join(re.findall(r"0x([a-f0-9]{2})\b", model)))
    if (len(expected) != 1200 or sha256(expected) != spec["textSHA256"]
        or sha_tools["image_source"](expected) != model):
        raise ValueError("the exact upstream x86 SHA-256 image differs")
    if len(wrapper) != extent or wrapper[site:continuation] != PLACEHOLDER:
        raise ValueError("the modeled x86 caller archive extent or CALL placeholder differs")

    results = {}
    for os_name, (relocation, relocation_symbol) in RELOCATIONS.items():
        target = f"{os_name}-x86_64"
        folder = build / target
        section = "__text" if os_name == "macos" else ".text"
        callee = "_crypto_sha256" if os_name == "macos" else spec["symbol"]
        dependency = folder / "crypto-sha256.o"
        identity, offset = sha_tools["OBJECTS"][os_name]
        if (file_hash(dependency) != identity
            or dependency.read_bytes()[offset:offset + len(expected)] != expected
            or native_range(dependency, section, callee, len(expected), tools)[1] != expected):
            raise ValueError(f"{target}: the native SHA-256 object differs from the exact proof object")

        archive = folder / "libasm-discv5.a"
        obj = folder / "discv5.o"
        members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
        if (members.count("discv5.o") != 1
            or subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes()):
            raise ValueError(f"{archive}: expected exactly one matching discv5.o")
        caller, body = native_range(obj, section, function, len(wrapper), tools)
        actual = [(at - caller, kind, symbol)
                  for at, kind, symbol in tools["text_relocations"](obj, section)
                  if caller <= at < caller + len(wrapper)]
        undefined = subprocess.check_output(
            ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
        if body != wrapper or actual != [(site + 1, relocation, relocation_symbol)] or undefined.count(callee) != 1:
            raise ValueError(f"{archive}: wrapper text or direct x86 SHA-256 relocation differs")

        record = {
            "profile": f"{os_name}-{spec['abi']}-{PROFILE}",
            "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
            "symbol": function,
            "nativeSymbol": function,
            "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": len(wrapper)},
            "importedCall": {
                "dependencyObjectSHA256": identity,
                "textSHA256": spec["textSHA256"],
                "archive": {"instruction": hex(caller + site), "type": relocation, "symbol": relocation_symbol},
            },
        }
        for kind in ("runner", "node"):
            path = folder / (kind + (".exe" if os_name == "windows" else ""))
            caller, body = native_range(path, section, function, len(wrapper), tools)
            destination, linked = native_range(path, section, callee, len(expected), tools)
            if (linked != expected or destination % 16
                or max(caller, destination) < min(caller + len(wrapper), destination + len(expected))):
                raise ValueError(f"{path}: linked SHA-256 extent, alignment or text differs")
            if (body[:site + 1] + bytes(4) + body[continuation:] != wrapper
                or caller + continuation + int.from_bytes(body[site + 1:continuation], "little", signed=True)
                    != destination):
                raise ValueError(f"{path}: linked caller text or direct SHA-256 call differs")
            tools["check_linked_mapping"](path, os_name, caller, len(wrapper))
            tools["check_linked_mapping"](path, os_name, destination, len(expected))
            record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": len(wrapper)}
            record["importedCall"][kind] = {
                "instruction": hex(caller + site),
                "destination": hex(destination),
                "callEncoding": body[site:continuation].hex(),
            }
        results[target] = record
    return results

def check_receipt(target, record, evidence, *, spec=SHA256_X86):
    os_name = target.removesuffix("-x86_64")
    relocation, symbol = RELOCATIONS[os_name]
    site = spec["offset"]
    if (not isinstance(evidence, dict)
        or set(evidence) != {"archive", "runner", "node", "dependencyObjectSHA256", "textSHA256"}
        or evidence["textSHA256"] != spec["textSHA256"]
        or not re.fullmatch(r"[0-9a-f]{64}", evidence["dependencyObjectSHA256"])
        or evidence["archive"] != {
            "instruction": hex(int(record["archive"]["address"], 16) + site),
            "type": relocation,
            "symbol": symbol,
        }):
        raise ValueError(f"{target}: incomplete x86 SHA-256 import evidence")
    for kind in ("runner", "node"):
        linked = evidence[kind]
        instruction = int(record[kind]["address"], 16) + site
        if (set(linked) != {"instruction", "destination", "callEncoding"}
            or not re.fullmatch(r"e8[0-9a-f]{8}", linked["callEncoding"])
            or linked["instruction"] != hex(instruction)
            or linked["destination"] != hex(instruction + 5 + int.from_bytes(
                bytes.fromhex(linked["callEncoding"])[1:], "little", signed=True))):
            raise ValueError(f"{target}: wrong {kind} linked x86 SHA-256 call")
