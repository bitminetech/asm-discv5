"""Bind the ARM64 Hash wrapper and its two imported digest images."""
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


KECCAK_ARM64 = {
    "repository": "asm-crypto",
    "revision": "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91",
    "module": "Proofs.Keccak256.ARM64Equal",
    "theorem": "Crypto.Keccak256.ARM64.keccak256.equal",
    "requirements": "Crypto.Keccak256.ARM64.keccak256.requirements",
    "symbol": "crypto_keccak256",
    "abi": "aapcs64",
    "offset": 96,
    "textSHA256": "924fd6b0e318aac7c44c316d1a88746f4ecc666ca2a0eb6a5423b4090b1013d6",
}
COPY_CALL = {"function": "discv5_copy", "offset": 72}
PLACEHOLDER = bytes.fromhex("00000094")
RELOCATIONS = {
    "linux": "R_AARCH64_CALL26",
    "windows": "IMAGE_REL_ARM64_BRANCH26",
    "macos": "ARM64_RELOC_BRANCH26",
}


def sha256(value):
    return hashlib.sha256(value).hexdigest()


def file_hash(path):
    return sha256(path.read_bytes())


def keccak_image(source):
    model = (source / "lean/Models/Keccak256Image.lean").read_text()
    body = re.search(r"^namespace ARM64\n(.*?)^end ARM64$", model, re.M | re.S)[1]
    fields = {}
    for name in ("instructions", "padding", "constants"):
        field = re.search(rf"^def {name} : .*? := (.*?)(?=^def |\Z)", body, re.M | re.S)[1]
        fields[name] = bytes.fromhex(" ".join(re.findall(r"0x([\da-f]{2})\b", field)))
    if tuple(map(len, fields.values())) != (0x5BC, 4, 192):
        raise ValueError("unexpected Keccak-256 modeled instruction, padding or constant extent")
    image = b"".join(fields.values())
    if sha256(image) != KECCAK_ARM64["textSHA256"]:
        raise ValueError("Keccak-256 proof model image identity differs")
    return image


def exact_artifacts(build, specs, wrapper, copy_image, tools, arm64_calls, sha_source, keccak_source,
                    *, function="discv5_hash", copy_call=COPY_CALL, extent=132):
    sha_spec, *keccak_specs = specs
    expected_sha = bytes.fromhex((sha_source / "lean/Models/arm64-sha256.text.hex").read_text())
    sha_tools = runpy.run_path(str(sha_source / "tests/runner/check_arm64_artifacts.py"))
    if (sha256(expected_sha) != sha_spec["textSHA256"]
        or sha_tools["render_program"](expected_sha) != (sha_source / "lean/Models/ARM64Program.lean").read_text()):
        raise ValueError("SHA-256 proof model image identity differs")
    copy_site = copy_call["offset"]
    copy_symbol = copy_call["function"]
    bindings = {copy_site: copy_symbol, **{
        spec["offset"]: spec["symbol"] for spec in specs}}
    if len(wrapper) != extent or len(copy_image) != 48 or any(
        wrapper[site:site + 4] != PLACEHOLDER for site in bindings):
        raise ValueError(f"unexpected modeled {function} or Copy image")
    arm64_calls(wrapper, [{"offset": site} for site in bindings])

    def location(path, section, symbol, length):
        symbols = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
        address = tools["symbol_address"](symbols, symbol)
        base, text = tools["text_bytes"](path, section)
        offset = address - base
        if not 0 <= offset <= len(text) - length:
            raise ValueError(f"{path}: {symbol} is outside the native text section")
        return address, bytes(text[offset:offset + length])

    results = {}
    for os_name, relocation in RELOCATIONS.items():
        target = f"{os_name}-arm64"
        directory = build / target
        section = "__text" if os_name == "macos" else ".text"
        archive = directory / "libasm-discv5.a"
        def external(name):
            return "_" + name if os_name == "macos" and name.startswith("crypto_") else name

        sha_object = directory / "crypto-sha256.o"
        imports = [(sha_spec, sha_object, expected_sha, 16)]
        if sha_tools["text_bytes"](sha_object.read_bytes()) != expected_sha:
            raise ValueError(f"{target}: SHA-256 instructions or constants differ")
        for keccak_spec in keccak_specs:
            expected_keccak = keccak_image(keccak_source)
            keccak_object = directory / "crypto-keccak.o"
            if location(keccak_object, section, external(keccak_spec["symbol"]), len(expected_keccak))[1] != expected_keccak:
                raise ValueError(f"{target}: Keccak-256 instructions or constants differ")
            imports.append((keccak_spec, keccak_object, expected_keccak, 4))
        members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
        if members.count("discv5.o") != 1:
            raise ValueError(f"{archive}: expected exactly one discv5.o member")
        with tempfile.TemporaryDirectory(prefix=f"{function}-image-") as temporary:
            obj = Path(temporary) / "discv5.o"
            obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
            if obj.read_bytes() != (directory / "discv5.o").read_bytes():
                raise ValueError(f"{archive}: archived and loose discv5.o differ")
            caller, body = location(obj, section, function, extent)
            copy, copied = location(obj, section, copy_symbol, len(copy_image))
            if copied != copy_image:
                raise ValueError(f"{archive}: archived Copy differs from its proof image")
            actual = [(at - caller, kind, name) for at, kind, name in tools["text_relocations"](obj, section)
                      if caller <= at < caller + extent]
            wanted = [(spec["offset"], relocation, external(spec["symbol"])) for spec in specs]
            normalized = bytearray(body)
            if os_name == "windows":
                wanted.append((copy_site, relocation, copy_symbol))
            else:
                edge = arm64_calls(body, [{"offset": site} for site in bindings])[copy_site]
                if caller + edge != copy:
                    raise ValueError(f"{archive}: encoded Copy branch differs")
                normalized[copy_site:copy_site + 4] = PLACEHOLDER
            unresolved = subprocess.check_output(
                ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
            if (bytes(normalized) != wrapper or sorted(actual) != sorted(wanted) or
                any(unresolved.count(external(spec["symbol"])) != 1 for spec in specs)):
                raise ValueError(f"{archive}: wrapper bytes or relocation edges differ")

        evidence = {
            spec["symbol"]: {
                "textSHA256": spec["textSHA256"],
                "dependencyObjectSHA256": file_hash(dependency),
                "archive": {"instruction": hex(caller + spec["offset"]), "type": relocation,
                            "symbol": external(spec["symbol"])},
            }
            for spec, dependency, _, _ in imports
        }
        record = {
            "profile": f"{os_name}-aapcs64-position-independent-core-imported-call",
            "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
            "symbol": function, "nativeSymbol": function,
            "archive": {"sha256": file_hash(archive), "address": hex(caller), "length": extent},
            "importedCalls": evidence,
            "copyCall": {"archive": {"instruction": hex(caller + copy_site), "destination": hex(copy)}},
        }
        for kind in ("runner", "node"):
            binary = directory / (kind + (".exe" if os_name == "windows" else ""))
            caller, body = location(binary, section, function, extent)
            call_edges = arm64_calls(body, [{"offset": site} for site in bindings])
            normalized = bytearray(body)
            placed = [(caller, caller + extent)]
            images = [(copy_site, copy_symbol, copy_image, 4)]
            images += [(spec["offset"], spec["symbol"], image, alignment)
                       for spec, _, image, alignment in imports]
            for site, symbol, image, alignment in images:
                callee, linked = location(binary, section, external(symbol), len(image))
                if caller + call_edges[site] != callee or linked != image or callee % alignment:
                    raise ValueError(f"{binary}: linked binding or image differs for {symbol}")
                row = {"instruction": hex(caller + site), "destination": hex(callee),
                       "callEncoding": body[site:site + 4].hex()}
                if symbol == copy_symbol:
                    record["copyCall"][kind] = row
                else:
                    evidence[symbol][kind] = row
                normalized[site:site + 4] = PLACEHOLDER
                placed.append((callee, callee + len(image)))
            placed.sort()
            if (bytes(normalized) != wrapper or caller % 4 or
                any(end > following for (_, end), (following, _) in zip(placed, placed[1:]))):
                raise ValueError(f"{binary}: wrapper differs or native images overlap")
            for address, end in placed:
                tools["check_linked_mapping"](binary, os_name, address, end - address)
            record[kind] = {"sha256": file_hash(binary), "address": hex(caller), "length": extent}
        results[target] = record
    return results
