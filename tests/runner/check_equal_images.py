"""Bind approved proof images to the archives and loaded binaries."""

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


def arm64_calls(body, bindings, syscall=None):
    """Recover direct BL targets and a registered SVC from the exact image."""
    if len(body) % 4:
        raise ValueError("an ARM64 call image must contain complete instruction words")
    branches = {}
    supervisor_calls = {}
    for offset in range(0, len(body), 4):
        word = int.from_bytes(body[offset:offset + 4], "little")
        if (word & 0xFFE0001F) == 0xD4000001:
            supervisor_calls[offset] = (word >> 5) & 0xFFFF
        if (word & 0xFFFFFC1F) in {0xD61F0000, 0xD63F0000}:
            raise ValueError(f"indirect branch at {offset:#x} requires a separate target proof")
        if word >> 26 == 0b100101:
            immediate = word & 0x03FFFFFF
            displacement = (immediate ^ (1 << 25)) - (1 << 25)
            branches[offset] = offset + 4 * displacement
    if set(branches) != {call["offset"] for call in bindings}:
        raise ValueError("reviewed call sites do not match the BL instructions in the image")
    if supervisor_calls != ({} if syscall is None else {syscall: 0}):
        raise ValueError("reviewed environment sites do not match ARM64 SVC #0 instructions")
    return branches


def x86_calls(body, bindings, syscall=None):
    """Read signed CALL displacements from linked, separately disassembled sites."""
    branches = {}
    for call in bindings:
        offset = call["offset"]
        encoding = body[offset:offset + 5]
        if len(encoding) != 5 or encoding[0] != 0xE8:
            raise ValueError(f"reviewed x86-64 call at {offset:#x} is not a direct CALL")
        branches[offset] = offset + 5 + int.from_bytes(encoding[1:], "little", signed=True)
    if syscall is not None and body[syscall:syscall + 2] != b"\x0f\x05":
        raise ValueError(f"reviewed x86-64 syscall at {syscall:#x} is not SYSCALL")
    return branches


def riscv_calls(body, bindings, syscall=None):
    """Decode instruction boundaries, direct JAL destinations, and a registered ECALL."""
    branches = {}
    ecalls = set()
    offset = 0
    while offset < len(body):
        half = int.from_bytes(body[offset:offset + 2], "little")
        if half & 3 != 3:
            if half & 0xF07F in {0x8002, 0x9002} and half != 0x8082:
                raise ValueError(f"unsupported RISC-V compressed indirect transfer at {offset:#x}")
            offset += 2
            continue
        if half & 0x1F == 0x1F or offset + 4 > len(body):
            raise ValueError(f"unsupported RISC-V encoding at {offset:#x}")
        word = int.from_bytes(body[offset:offset + 4], "little")
        op = word & 0x7F
        rd = (word >> 7) & 31
        if word == 0x00000073:
            ecalls.add(offset)
        if op == 0x67 and word != 0x00008067:
            raise ValueError(f"unsupported RISC-V indirect transfer at {offset:#x}")
        if op == 0x6F and rd != 0:
            if rd != 1:
                raise ValueError(f"unsupported RISC-V link register at {offset:#x}")
            encoded = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
            encoded |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
            branches[offset] = offset + (encoded ^ (1 << 20)) - (1 << 20)
        offset += 4
    if offset != len(body) or set(branches) != {call["offset"] for call in bindings}:
        raise ValueError("reviewed call sites do not match the RISC-V JAL instructions")
    if ecalls != (set() if syscall is None else {syscall}):
        raise ValueError("reviewed environment sites do not match the RISC-V ECALL instructions")
    return branches


def bind_local_calls(checked, expected, registry):
    by_key = {registry["claim_key"](claim): claim for claim in checked}
    for claim in checked:
        fn, isa = claim["function"], claim["isa"]
        bindings = claim.get("localCalls", [])
        if not bindings:
            continue
        decode = {"arm64": arm64_calls, "x86_64": x86_calls, "riscv64": riscv_calls}.get(isa)
        if decode is None:
            raise ValueError(f"{fn}: unsupported direct-call binding on {isa}")
        body = expected[registry["image_isa"](claim), fn]
        environment = registry["environment_boundary"](claim)
        rng_import = registry["system_rng_import"](claim)
        if rng_import is not None:
            body = body[:claim["executableExtent"]]
            branches = decode(body, [*bindings, rng_import])
        else:
            branches = decode(body, bindings) if environment is None else decode(body, bindings, environment["offset"])
        for target, records in claim["artifacts"].items():
            bound = []
            for binding in bindings:
                offset = binding["offset"]
                name = binding["function"]
                callee = by_key[registry["callee_key"](claim, name)]
                other = callee["artifacts"][target]
                locations = {}
                for kind in ("archive", "runner", "node"):
                    if kind == "runner" and "runnerAbsent" in records:
                        if records["runnerAbsent"] != other.get("runnerAbsent"):
                            raise ValueError(f"{target}: {fn} and {name} use different runner evidence")
                        continue
                    source, destination = records[kind], other[kind]
                    caller_pc, callee_pc = int(source["address"], 16), int(destination["address"], 16)
                    if source["sha256"] != destination["sha256"]:
                        raise ValueError(f"{target}/{kind}: {fn} and {name} use different artifacts")
                    if isa == "riscv64" and kind == "archive":
                        matching = [reloc for reloc in source["localRelocations"]
                                    if reloc["offset"] == offset and reloc.get("targetSymbol") == name
                                    and reloc.get("targetAddress") == hex(callee_pc)]
                        if len(matching) != 1:
                            raise ValueError(f"{target}/{kind}: {fn}+{offset:#x} lacks a call relocation to {name}")
                        instruction_pc = caller_pc + matching[0]["archiveOffset"]
                    else:
                        if caller_pc + branches[offset] != callee_pc:
                            raise ValueError(f"{target}/{kind}: {fn}+{offset:#x} does not bind to {name}")
                        instruction_pc = caller_pc + offset
                    locations[kind] = {"instruction": hex(instruction_pc), "destination": hex(callee_pc)}
                bound.append({"symbol": name, "theorem": callee["theorem"], "offset": offset,
                              "locations": locations})
            records["linkedCalls"] = bound


def read_local_data(path, claims):
    registered = {(claim["isa"], claim["function"], binding["name"]): binding["site"]
                  for claim in claims for binding in claim.get("localData", [])}
    exported = {}
    if path is not None:
        for line in path.read_text().splitlines():
            isa, symbol, name, delta, encoded = line.split(maxsplit=4)
            key = (isa, symbol, name)
            offset = int(delta)
            data = bytes(int(octet) for octet in encoded.split())
            if key not in registered or key in exported or not data or not -(1 << 63) <= offset < 1 << 63:
                raise ValueError(f"{path}: invalid or duplicate data slice {key}")
            exported[key] = {"name": name, "site": registered[key], "offset": offset, "bytes": data}
    if exported.keys() != registered.keys():
        raise ValueError("the exported data slices do not match the approved claim set")
    return exported


def windows_clock_slot(binary, library, symbol, slot):
    headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
    preferred, = re.findall(r"^ImageBase\s+([0-9a-f]+)$", headers, re.M)
    imports = subprocess.check_output(["llvm-readobj", "--coff-imports", binary], text=True)
    block, = (section for section in re.findall(r"^Import \{\n(.*?)^\}", imports, re.M | re.S)
              if f"  Name: {library}" in section.splitlines())
    rva, = re.findall(r"^  ImportAddressTableRVA: (0x[0-9a-fA-F]+)$", block, re.M)
    symbols = re.findall(r"^  Symbol: (\S+) \(\d+\)$", block, re.M)
    if symbols.count(symbol) != 1 or int(preferred, 16) + int(rva, 16) + 8 * symbols.index(symbol) != slot:
        raise ValueError(f"{binary}: clock stub points outside the named IAT entry")


def macos_archive_clock(archive, tools, evidence, body, stub_image, expected, local_calls=(), rng=False):
    with tempfile.TemporaryDirectory(prefix="discv5-clock-") as directory:
        obj = Path(directory) / "shell.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "shell.o"]))
        base, data = tools["text_bytes"](obj, "__text")
        symbols = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        start = int(evidence["address"], 16)
        stub = start + arm64_calls(body, [*local_calls, expected])[expected["offset"]]
        symbol = ".Lshell_clock_entropy" if rng else ".Lshell_now_clock"
        if tools["symbol_address"](symbols, symbol) != stub or (not rng and stub != start + len(body)):
            raise ValueError(f"{archive}: clock call does not reach its local thunk")
        actual = data[stub-base:stub-base+12]
        if actual != bytes.fromhex("10000090100240f900021fd6"):
            raise ValueError(f"{archive}: unexpected unrelocated GOT thunk")
        relocated = tools["text_relocations"](obj, "__text")
        pair = [(stub, "ARM64_RELOC_GOT_LOAD_PAGE21", expected["symbol"]),
                (stub+4, "ARM64_RELOC_GOT_LOAD_PAGEOFF12", expected["symbol"])]
        touches = [r for r in relocated if stub <= r[0] < stub + 12]
        if sorted(touches) != sorted(pair):
            raise ValueError(f"{archive}: GOT thunk relocations differ from the named pair")
        undefined = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
        if undefined.count(expected["symbol"]) != 1:
            raise ValueError(f"{archive}: missing named clock import")
        return {"stub": hex(stub), "symbol": expected["symbol"],
                "relocations": [{"address": hex(a), "type": k, "symbol": n} for a, k, n in pair]}


def macos_archive_x86_rng(archive, tools, evidence, body, expected, local_calls):
    with tempfile.TemporaryDirectory(prefix="discv5-rng-") as directory:
        obj = Path(directory) / "shell.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "shell.o"]))
        base, data = tools["text_bytes"](obj, "__text")
        start = int(evidence["address"], 16)
        stub = start + x86_calls(body, [*local_calls, expected])[expected["offset"]]
        symbols = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        if tools["symbol_address"](symbols, ".Lshell_clock_entropy") != stub:
            raise ValueError(f"{archive}: RNG call does not reach its local thunk")
        if data[stub-base:stub-base+6] != bytes.fromhex("ff2500000000"):
            raise ValueError(f"{archive}: unexpected unrelocated RNG thunk")
        call_site = start + expected["offset"] + 1
        relocations = tools["text_relocations"](obj, "__text")
        call_relocations = [r for r in relocations if r[0] == call_site]
        if call_relocations != [(call_site, "X86_64_RELOC_BRANCH", ".Lshell_clock_entropy")]:
            raise ValueError(f"{archive}: RNG call relocation differs from the named thunk")
        expected_reloc = (stub + 2, "X86_64_RELOC_GOT", expected["symbol"] + "@GOTPCREL")
        touches = [r for r in relocations if stub <= r[0] < stub + 6]
        if touches != [expected_reloc]:
            raise ValueError(f"{archive}: RNG thunk relocation differs from the named GOT entry")
        undefined = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
        if undefined.count(expected["symbol"]) != 1:
            raise ValueError(f"{archive}: missing named RNG import")
        return {"stub": hex(stub), "symbol": expected["symbol"],
                "relocations": [{"address": hex(stub + 2), "type": "X86_64_RELOC_GOT", "symbol": expected["symbol"]}]}


def macos_clock_slot(binary, library, symbol, slot):
    indirect = subprocess.check_output(["llvm-objdump", "--macho", "--indirect-symbols", binary], text=True)
    blocks = re.findall(r"^Indirect symbols for \(__DATA_CONST,__got\)[^\n]*\n(.*?)(?=^Indirect symbols|\Z)", indirect, re.M | re.S)
    if len(blocks) != 1:
        raise ValueError(f"{binary}: no unique non-lazy GOT")
    entries = [(int(a, 16), n) for a, n in re.findall(r"^\s*(0x[0-9a-f]+)\s+\d+\s+(\S+)$", blocks[0], re.M)]
    if [(a, n) for a, n in entries if a == slot] != [(slot, symbol)]:
        raise ValueError(f"{binary}: GOT does not name the clock symbol")
    binding = subprocess.check_output(["llvm-objdump", "--macho", "--bind", binary], text=True)
    rows = [r.split() for r in binding.splitlines() if r.startswith("__DATA_CONST ")]
    matches = [r for r in rows if len(r) == 7 and int(r[2], 16) == slot]
    if (len(matches) != 1 or matches[0][:2] != ["__DATA_CONST", "__got"] or
        matches[0][3:] != ["pointer", "0", library, symbol]):
        raise ValueError(f"{binary}: GOT is not bound to the named library at load time")
    for mode in ("--lazy-bind", "--weak-bind"):
        other = subprocess.check_output(["llvm-objdump", "--macho", mode, binary], text=True)
        if any(any(token.lower() == hex(slot) for token in line.split()) for line in other.splitlines()):
            raise ValueError(f"{binary}: GOT slot also has a lazy or weak binding")


def linked_macos_x86_clock(binary, evidence, body, expected, environment):
    offset = expected["offset"]
    encoded = body[offset:offset + 6]
    if len(encoded) != 6 or encoded[:2] != b"\xff\x15":
        raise ValueError(f"{binary}: unsupported macOS clock GOT call")
    instruction = int(evidence["address"], 16) + offset
    slot = instruction + 6 + int.from_bytes(encoded[2:], "little", signed=True)
    macos_clock_slot(binary, environment["library"], expected["symbol"], slot)
    return {"instruction": hex(instruction), "slot": hex(slot),
            "library": environment["library"], "symbol": expected["symbol"]}


def linked_x86_import(binary, tools, evidence, body, stub_image, expected, environment, os_name="windows"):
    start_pc = int(evidence["address"], 16)
    offset = expected["offset"]
    stub = start_pc + x86_calls(body, [expected])[offset]
    base, data = tools["text_bytes"](binary, "__text" if os_name == "macos" else ".text")
    pos = stub - base
    if not 0 <= pos <= len(data) - 6 or data[pos:pos+6] != stub_image or stub_image[:2] != b"\xff\x25":
        raise ValueError(f"{binary}: x86 clock import thunk differs from modeled image")
    tools["check_linked_mapping"](binary, os_name, stub, 6)
    slot = stub + 6 + int.from_bytes(stub_image[2:], "little", signed=True)
    (macos_clock_slot if os_name == "macos" else windows_clock_slot)(binary, environment["library"], expected["symbol"], slot)
    return {"instruction": hex(start_pc + offset), "stub": hex(stub), "slot": hex(slot),
            "library": environment["library"], "symbol": expected["symbol"],
            "apiAbi": environment["apiAbi"], "stubSha256": hashlib.sha256(stub_image).hexdigest()}


def linked_clock_import(binary, os_name, tools, evidence, body, stub_image, expected, environment, local_calls=()):
    call_pc = int(evidence["address"], 16) + expected["offset"]
    destination = arm64_calls(body, [*local_calls, expected])[expected["offset"]]
    stub = int(evidence["address"], 16) + destination
    start, data = tools["text_bytes"](binary, "__text" if os_name == "macos" else ".text")
    position = stub - start
    if not 0 <= position <= len(data) - 12 or data[position:position + 12] != stub_image:
        raise ValueError(f"{binary}: clock stub differs from the modeled image")
    tools["check_linked_mapping"](binary, os_name, stub, 12)
    page, load, branch = (int.from_bytes(stub_image[i:i + 4], "little") for i in (0, 4, 8))
    if (page & 0x9F00001F != 0x90000010 or load & 0xFFC003FF != 0xF9400210 or branch != 0xD61F0200):
        raise ValueError(f"{binary}: unsupported ARM64 clock thunk instruction")
    pages = tools["signed"]((((page >> 5) & 0x7FFFF) << 2) | ((page >> 29) & 3), 21)
    slot = (stub & ~0xFFF) + 0x1000 * pages + 8 * ((load >> 10) & 0xFFF)
    symbol, library = expected["symbol"], environment["library"]
    record = {"instruction": hex(call_pc), "stub": hex(stub), "slot": hex(slot),
              "library": library, "symbol": symbol, "stubSha256": hashlib.sha256(stub_image).hexdigest()}
    if os_name == "windows":
        windows_clock_slot(binary, library, symbol, slot)
    elif os_name == "macos":
        macos_clock_slot(binary, library, symbol, slot)
    else:
        raise ValueError(f"{binary}: unsupported clock import platform")
    return record


def verify(build, claims, modeled, modeled_data=None):
    here = Path(__file__).parent
    tools = runpy.run_path(str(here / "check_byte_helper_images.py"))
    registry = runpy.run_path(str(here / "check_equal.py"))
    targets = registry["TARGETS"]
    expected = tools["read_images"](modeled, require_all_isas=False, allow_platform_variants=True)
    if set(expected) != {(registry["image_isa"](claim), claim["function"]) for claim in claims}:
        raise ValueError("the exported images do not match the approved claim set")
    registered = {(claim["isa"], claim["function"]): claim for claim in claims if "os" not in claim}
    expected_data = read_local_data(modeled_data, claims)

    checked = []
    for claim in claims:
        fn, isa = claim["function"], claim["isa"]
        _, abi, _ = targets[isa]
        shell = "os" in claim
        systems = registry["claim_systems"](claim)
        body = expected[registry["image_isa"](claim), fn]
        environment = registry["environment_boundary"](claim)
        rng_import = registry["system_rng_import"](claim)
        clock_import = registry["system_clock_import"](claim) or rng_import
        direct_got = claim["profile"] == registry["SHELL_MACOS_X86_CLOCK"]
        stub_image = None
        calls_at = {site["offset"]: site["function"] for site in claim.get("localCalls", [])}
        if shell:
            shell_calls = registry["shell_calls"](claim)
            syscall = None if environment is None or clock_import is not None else environment["offset"]
            if clock_import is not None and not direct_got:
                extent = claim["executableExtent"]
                stub_length = 6 if isa == "x86_64" else 12
                if len(body) != extent + stub_length:
                    raise ValueError(f"{fn}: expected the exact caller and import thunk images")
                body, stub_image = body[:extent], body[extent:]
                (x86_calls if isa == "x86_64" else arm64_calls)(
                    body, [*shell_calls, clock_import] if rng_import is not None else [clock_import])
            elif isa == "arm64":
                arm64_calls(body, shell_calls, syscall)
            elif isa == "riscv64":
                riscv_calls(body, shell_calls, syscall)
            elif claim["profile"] == registry["SHELL_X86_CLOCK_ENTROPY"]:
                x86_calls(body, shell_calls, syscall)
        else:
            calls = build / f"linux-{isa}" / "calls.txt"
            actual_calls = {callee for caller, callee in (row.split() for row in calls.read_text().splitlines())
                            if caller == fn}
            if actual_calls != set(calls_at.values()):
                raise ValueError(f"{isa}.{fn}: built calls differ from the registered callee contracts")
        artifacts = {}
        for os_name in systems:
            target = f"{os_name}-{isa}"
            directory = build / target
            symbol = claim.get("macosSymbol", fn) if os_name == "macos" else fn
            native_calls = calls_at
            if os_name == "macos" and (not shell or rng_import is None):
                native_calls = {offset: registered[isa, callee].get("macosSymbol", callee)
                                for offset, callee in calls_at.items()}
            if os_name == "macos" and isa == "x86_64" and rng_import is not None:
                native_calls = {**native_calls, rng_import["offset"]: ".Lshell_clock_entropy"}
            image = {symbol: body}
            local_data = [expected_data[isa, fn, binding["name"]] for binding in claim.get("localData", [])]
            archive = tools["check_archive"](directory / "libasm-discv5.a", os_name, isa, image,
                                             verify_loader=True, call_bindings={symbol: native_calls},
                                             data_bindings={symbol: local_data},
                                             member="shell.o" if shell else "discv5.o",
                                             system_clock_import=clock_import if os_name == "windows" or direct_got else None)
            if rng_import is not None and os_name == "windows":
                archive[symbol]["rngImportRelocation"] = archive[symbol].pop("clockImportRelocation")
            if os_name == "macos" and clock_import is not None and not direct_got:
                if isa == "x86_64" and rng_import is not None:
                    imported = macos_archive_x86_rng(
                        directory / "libasm-discv5.a", tools, archive[symbol], body, clock_import, shell_calls)
                else:
                    imported = macos_archive_clock(
                        directory / "libasm-discv5.a", tools, archive[symbol], body, stub_image, clock_import,
                        shell_calls if rng_import is not None else (), rng_import is not None)
                if rng_import is None:
                    archive[symbol]["clockImportRelocations"] = imported
                else:
                    site = rng_import["offset"]
                    imported.update({"instruction": hex(int(archive[symbol]["address"], 16) + site),
                                     "callEncoding": body[site:site+(5 if isa == "x86_64" else 4)].hex(),
                                     "artifactSha256": archive[symbol]["sha256"]})
                    archive[symbol]["rngImportRelocations"] = imported
            suffix = ".exe" if os_name == "windows" else ""
            record = {
                "profile": f"{os_name}-{abi}-{claim['profile']}",
                "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
                "symbol": fn,
                "nativeSymbol": symbol,
                "archive": archive[symbol],
            }
            for name in ("runner", "node"):
                binary = directory / (name + suffix)
                if shell and name == "runner":
                    symbols = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
                    if not any(line.split()[-1:] == [symbol] for line in symbols.splitlines()):
                        record["runnerAbsent"] = hashlib.sha256(binary.read_bytes()).hexdigest()
                        continue
                record[name] = tools["check_image"](
                    binary, os_name, isa, image, verify_loader=True, call_bindings={symbol: native_calls},
                    data_bindings={symbol: local_data}, executable_extent=claim.get("executableExtent"),
                    entry_alignment=claim.get("entryAlignment", 1), verify_leaf=shell,
                    x86_syscall=environment["offset"] if isa == "x86_64" and environment is not None and clock_import is None else None,
                    x86_import_call=clock_import["offset"] if isa == "x86_64" and clock_import is not None else None,
                    x86_import_got=direct_got)[symbol]
                if clock_import is not None:
                    if direct_got:
                        record[name]["clockImport"] = linked_macos_x86_clock(
                            binary, record[name], body, clock_import, environment)
                    elif isa == "x86_64":
                        record[name]["clockImport"] = linked_x86_import(
                            binary, tools, record[name], body, stub_image, clock_import, environment, os_name)
                    else:
                        record[name]["clockImport"] = linked_clock_import(
                            binary, os_name, tools, record[name], body, stub_image, clock_import, environment,
                            shell_calls if rng_import is not None else ())
                    if rng_import is not None:
                        imported = record[name].pop("clockImport")
                        site = rng_import["offset"]
                        imported.update({"apiAbi": environment["apiAbi"],
                                         "artifactSha256": record[name]["sha256"], "stubEncoding": stub_image.hex(),
                                         "callEncoding": body[site:site + (5 if isa == "x86_64" else 4)].hex()})
                        record[name]["rngImport"] = imported
            if environment is not None:
                locations = registry["environment_locations"](record, environment)
                record["environment"] = {**environment, "locations": locations}
            artifacts[target] = record
        checked.append({**claim, "proof": "equal", "theorem": registry["theorem_name"](claim), "artifacts": artifacts})
    bind_local_calls(checked, expected, registry)
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("registry", "modeled", "build"):
        parser.add_argument(field, type=Path)
    parser.add_argument("--modeled-data", type=Path)
    args = parser.parse_args()
    claims = json.loads(args.registry.read_text())["claims"]
    with redirect_stdout(sys.stderr):
        records = verify(args.build, claims, args.modeled, args.modeled_data)
    print(json.dumps(records))
