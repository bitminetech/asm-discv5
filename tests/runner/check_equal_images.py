"""Bind approved proof images to the archives and loaded binaries."""

import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import re
import struct
import runpy
import shutil
import subprocess
import sys
import tempfile


def arm64_calls(body, bindings, syscall=None, *, additional_syscalls=()):
    """Recover direct BL targets and registered SVC sites from the exact image."""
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
    sites = additional_syscalls if syscall is None else (syscall, *additional_syscalls)
    if supervisor_calls != dict.fromkeys(sites, 0):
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


def linux_arm64_send_boundary(body, bindings, environment):
    """Bind sendto to the reviewed Linux ARM64 argument setup and SVC."""
    site = environment["offset"]
    flags, address, number = struct.unpack("<III", body[site - 12:site])
    if flags != 0xD2800003 or environment["flags"] != 0:
        raise ValueError("ARM64 sendto must clear the flags argument in x3")
    if address != 0x910103E4:
        raise ValueError("ARM64 sendto must place the stack sockaddr pointer in x4")
    if number != (0xD2800008 | (environment["number"] << 5)):
        raise ValueError("ARM64 sendto syscall number does not match the x8 load")
    return arm64_calls(body, bindings, site)


def linux_arm64_receive_boundary(body, bindings, environment):
    """Bind the two raw kernel calls and the nonblocking receive flag."""
    sites = []
    for operation in environment["operations"]:
        site = operation["offset"]
        sites.append(site)
        number = (0xD2800008 | (operation["number"] << 5)).to_bytes(4, "little")
        if body[site - 4:site] != number:
            raise ValueError(f"ARM64 {operation['operation']} has a different syscall number load")
        if operation["operation"] == "recvfrom":
            flags = (0xD2800003 | (operation["flags"] << 5)).to_bytes(4, "little")
            if body[site - 16:site - 12] != flags:
                raise ValueError("ARM64 recvfrom must load MSG_DONTWAIT in x3")
    return arm64_calls(body, bindings, additional_syscalls=sites)


def linux_x86_send_boundary(body, bindings, environment):
    """Bind sendto to the reviewed Linux x86-64 argument setup and SYSCALL."""
    site = environment["offset"]
    if body[site - 11:site - 8] != bytes.fromhex("45 31 d2") or environment["flags"] != 0:
        raise ValueError("x86-64 sendto must clear the flags argument in r10d")
    if body[site - 8:site - 5] != bytes.fromhex("49 89 e0"):
        raise ValueError("x86-64 sendto must place the stack sockaddr pointer in r8")
    number = b"\xb8" + environment["number"].to_bytes(4, "little")
    if body[site - 5:site] != number:
        raise ValueError("x86-64 sendto syscall number does not match the EAX load")
    return x86_calls(body, bindings, site)


def linux_x86_receive_boundary(body, bindings, environment):
    """Bind the two raw kernel calls and the nonblocking receive flag."""
    for operation in environment["operations"]:
        site = operation["offset"]
        number = b"\xb8" + operation["number"].to_bytes(4, "little")
        if body[site - 5:site] != number or body[site:site + 2] != b"\x0f\x05":
            raise ValueError(f"x86-64 {operation['operation']} has a different syscall encoding")
        if operation["operation"] == "recvfrom":
            flags = b"\x41\xba" + operation["flags"].to_bytes(4, "little")
            if body[site - 22:site - 16] != flags:
                raise ValueError("x86-64 recvfrom must load MSG_DONTWAIT in r10d")
    return x86_calls(body, bindings)


def riscv_calls(body, bindings, syscall=None, additional_syscalls=()):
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
    expected_ecalls = set(additional_syscalls)
    if syscall is not None:
        expected_ecalls.add(syscall)
    if ecalls != expected_ecalls:
        raise ValueError("reviewed environment sites do not match the RISC-V ECALL instructions")
    return branches


def linux_riscv64_send_boundary(body, bindings, environment, executable_extent):
    """Bind the relaxed sendto wrapper and its final four-byte Sail fetch."""
    if len(body) != 130 or executable_extent != 132:
        raise ValueError("RISC-V sendto requires the exact 130-byte symbol and 132-byte fetch extent")
    site = environment["offset"]
    if body[site - 8:site - 6] != b"\x81\x46" or environment["flags"] != 0:
        raise ValueError("RISC-V sendto must clear the flags argument in a3")
    if body[site - 6:site - 4] != b"\x98\x00":
        raise ValueError("RISC-V sendto must place sp + 64 in a4")
    number = (0x893 | (environment["number"] << 20)).to_bytes(4, "little")
    if body[site - 4:site] != number:
        raise ValueError("RISC-V sendto syscall number does not match the a7 load")
    return riscv_calls(body, bindings, site)


def linux_riscv64_receive_boundary(body, bindings, environment, executable_extent):
    """Bind the receive syscalls, nonblocking flag, and final four-byte Sail fetch."""
    if len(body) != 274 or executable_extent != 276:
        raise ValueError("RISC-V receive requires the exact 274-byte symbol and 276-byte fetch extent")
    sites = []
    for operation in environment["operations"]:
        site = operation["offset"]
        sites.append(site)
        number = (0x893 | (operation["number"] << 20)).to_bytes(4, "little")
        if body[site - 4:site] != number:
            raise ValueError(f"RISC-V {operation['operation']} has a different syscall number load")
        if operation["operation"] == "recvfrom":
            flags = (0x693 | (operation["flags"] << 20)).to_bytes(4, "little")
            if body[site - 12:site - 8] != flags:
                raise ValueError("RISC-V recvfrom must load MSG_DONTWAIT in a3")
    return riscv_calls(body, bindings, additional_syscalls=sites)


def linux_open_boundary(isa, body, bindings, environment, extent):
    """Bind the five native requests and the two local address conversions."""
    if len(body) != (274 if isa == "riscv64" else extent):
        raise ValueError(f"{isa}: unexpected open symbol size")
    sites = []
    for operation in environment["operations"]:
        site, number = operation["offset"], operation["number"]
        if isa == "x86_64":
            load = b"\xb8" + number.to_bytes(4, "little")
            if body[site:site + 2] != b"\x0f\x05":
                raise ValueError("expected SYSCALL at the registered open site")
        elif isa == "arm64":
            load = (0xd2800008 | (number << 5)).to_bytes(4, "little")
        else:
            load = (0x893 | (number << 20)).to_bytes(4, "little")
        if body[site - len(load):site] != load:
            raise ValueError(f"{isa}: wrong syscall number at open {operation['operation']}")
        sites.append(site)
    if isa == "x86_64":
        return x86_calls(body, bindings)
    decode = arm64_calls if isa == "arm64" else riscv_calls
    return decode(body, bindings, additional_syscalls=sites)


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
        send_imports = registry["system_windows_send_imports"](claim)
        socket_imports = registry["system_windows_socket_imports"](claim)
        macos_send_imports = registry["system_macos_send_imports"](claim)
        imports = registry["IMPORTED"]
        node_direct = fn in (imports["SIGN_CHECK"]["CHANGE"], imports["SIGN_CHECK"]["DATAGRAM"])
        imported_copy = registry["imported_call"](claim) in (
            imports["HASH_ARM64"], imports["RANDOM_ARM64"], imports["GCM_ARM64"], imports["GCM_X86"],
            imports["GCM_RISCV64"], *imports["RV_CTR"], imports["CTR_ARM64"], imports["CTR_PACKET_ARM64"], imports["CTR_X86"],
            imports["CTR_PACKET_X86"], *imports["ENCODE"].values(), *imports["HANDLE"].values(),
            imports["SHA256_RISCV64"], imports["HASH_RISCV64"], imports["RANDOM_RISCV64"],
        ) or imports["identity_import"](registry["imported_call"](claim))
        if claim["profile"] in (registry["SHELL_MACOS_ARM64_RECEIVE"], registry["SHELL_MACOS_X86_RECEIVE"],
                                registry["SHELL_MACOS_ARM64_OPEN"], registry["SHELL_MACOS_X86_OPEN"]):
            branches = macos_loader_calls(isa, body[:claim["executableExtent"]], bindings, environment)
        elif fn == "discv5_shell_open" and claim["os"] == "linux":
            branches = linux_open_boundary(isa, body, bindings, environment, claim["executableExtent"])
        elif imported_copy or node_direct:
            branches = None
        elif send_imports or macos_send_imports:
            extra = send_imports or (macos_send_imports if isa == "arm64" else ())
            branches = decode(body[:claim["executableExtent"]], [*bindings, *extra])
        elif socket_imports:
            branches = decode(body[:claim["executableExtent"]], [*bindings, *socket_imports])
        elif rng_import is not None:
            body = body[:claim["executableExtent"]]
            branches = decode(body, [*bindings, rng_import])
        else:
            if claim["profile"] == registry["SHELL_LINUX_RV64_RECEIVE"]:
                branches = linux_riscv64_receive_boundary(body, bindings, environment, claim.get("executableExtent"))
            elif claim["profile"] == registry["SHELL_LINUX_ARM64_RECEIVE"]:
                branches = linux_arm64_receive_boundary(body, bindings, environment)
            elif claim["profile"] == registry["SHELL_LINUX_X86_RECEIVE"]:
                branches = linux_x86_receive_boundary(body, bindings, environment)
            else:
                branches = decode(body, bindings, environment["offset"] if environment is not None else None)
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
                    if node_direct:
                        raw = imports["SIGN_CHECK"]["archive_site"](isa, fn, offset) if kind == "archive" else offset
                        instruction_pc = caller_pc + raw
                        calls = source["localBindings"]
                        linked = calls.get(offset, calls.get(str(offset)))
                        if (not linked or linked["instruction"] != hex(instruction_pc)
                                or linked["destination"] != hex(callee_pc)):
                            raise ValueError(f"{target}/{kind}: {fn}+{raw:#x} does not bind to {name}")
                    elif imported_copy:
                        if (registry["imported_call"](claim) in (*imports["ENCODE"].values(), *imports["HANDLE"].values()) or
                            registry["imported_call"](claim) in imports["RV_CTR"] or
                            imports["ctr_import"](registry["imported_call"](claim)) or
                            imports["identity_import"](registry["imported_call"](claim))):
                            calls = records[kind]["localBindings"]
                            linked = calls.get(offset, calls.get(str(offset)))
                        else:
                            linked = records["copyCall"][kind]
                        call_offset = offset
                        if kind == "archive" and registry["imported_call"](claim) in imports["ENCODE"].values():
                            call_offset = imports["PACKET_ENCODE"]["archive_site"](isa, offset)
                        if kind == "archive" and registry["imported_call"](claim) in imports["HANDLE"].values():
                            call_offset = imports["DISPATCH"]["archive_site"](isa, offset)
                        if kind == "archive" and registry["imported_call"](claim) in imports["RV_CTR"]:
                            sites = imports["rv_ctr_helper"](registry["imported_call"](claim))["CALLS"]
                            call_offset, = (at for at, site, child in sites if (site, child) == (offset, name))
                        if kind == "archive" and registry["imported_call"](claim) == imports["RANDOM_RISCV64"]:
                            call_offset = imports["RANDOM_RV_HELPERS"]["ARCHIVE_COPY_OFFSET"]
                        if kind == "archive" and isa == "riscv64" and imports["identity_import"](registry["imported_call"](claim)):
                            if registry["imported_call"](claim) == imports["DERIVE"]["riscv64"]:
                                call_offset = imports["DERIVE_CHECK"]["archive_site"](isa, offset)
                            elif registry["imported_call"](claim) in imports["SIGNING"]:
                                call_offset = imports["SIGN_CHECK"]["archive_site"](isa, fn, offset)
                            elif registry["imported_call"](claim) == imports["ENR_RV"]:
                                call_offset = imports["ENR_RV_CHECK"]["UNRELAXED"][offset]
                            else:
                                helper = imports["ID_VERIFY_NONARM"]
                                call_offset = helper["archive_sites"](isa)[helper["CALL_SITES"][isa].index(offset)]
                        instruction_pc = caller_pc + call_offset
                        if (linked["instruction"], linked["destination"]) != (hex(instruction_pc), hex(callee_pc)):
                            raise ValueError(f"{target}/{kind}: imported caller's {name} edge differs")
                    elif isa == "riscv64" and kind == "archive":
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
    library_line = f"  name: {library.casefold()}"
    block, = (section for section in re.findall(r"^Import \{\n(.*?)^\}", imports, re.M | re.S)
              if library_line in (line.casefold() for line in section.splitlines()))
    rva, = re.findall(r"^  ImportAddressTableRVA: (0x[0-9a-fA-F]+)$", block, re.M)
    symbols = re.findall(r"^  Symbol: (\S+) \(\d+\)$", block, re.M)
    if symbols.count(symbol) != 1 or int(preferred, 16) + int(rva, 16) + 8 * symbols.index(symbol) != slot:
        raise ValueError(f"{binary}: clock stub points outside the named IAT entry")


def macos_archive_clock(archive, tools, evidence, body, stub_image, expected, local_calls=(), rng=False, thunk=None):
    with tempfile.TemporaryDirectory(prefix="discv5-clock-") as directory:
        obj = Path(directory) / "shell.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "shell.o"]))
        base, data = tools["text_bytes"](obj, "__text")
        symbols = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        start = int(evidence["address"], 16)
        stub = start + arm64_calls(body, [*local_calls, expected])[expected["offset"]]
        symbol = thunk or (".Lshell_clock_entropy" if rng else ".Lshell_now_clock")
        if tools["symbol_address"](symbols, symbol) != stub or (not rng and thunk is None and stub != start + len(body)):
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


def clock_arguments(body, isa, os_name, environment):
    """Check the platform clock identifier or synchronous output pointer."""
    site = environment["offset"]
    if os_name == "macos":
        clock_id = environment["clock"]
        setup = (b"\xbf" + clock_id.to_bytes(4, "little") if isa == "x86_64"
                 else (0xD2800000 | (clock_id << 5)).to_bytes(4, "little"))
    else:
        # Win64's output is above its home area. ARM64 places it at SP.
        setup = (bytes.fromhex("48 83 ec 28 48 8d 4c 24 20") if isa == "x86_64"
                 else bytes.fromhex("ff 43 00 d1 e0 03 00 91"))
    if body[site - len(setup):site] != setup:
        raise ValueError("clock call does not set up its registered native arguments")


def windows_arm64_send_boundary(body, bindings, imports, environment):
    """Check the native Winsock argument and immediate failure-query instructions."""
    site = environment["offset"]
    setup = struct.unpack("<6I", body[site - 24:site])
    if setup != (0x2A0003E5, 0xF9400260, 0x9100E281, 0xF9401A82, 0x52800003, 0x910003E4):
        raise ValueError("Windows ARM64 sendto has incorrect descriptor, payload, flags or sockaddr arguments")
    error = environment["error"]["offset"]
    if error != site + 12 or struct.unpack("<2I", body[site + 4:error]) != (0x3100041F, 0x54000081):
        raise ValueError("Windows ARM64 WSAGetLastError must immediately follow only SOCKET_ERROR")
    if struct.unpack("<2I", body[error + 4:error + 12]) != (0x2A0003F7, 0xF9000AB7):
        raise ValueError("Windows ARM64 WSAGetLastError must zero-extend the thread error into the event")
    branches = arm64_calls(body, [*bindings, *imports])
    for call in (environment, environment["error"]):
        if branches[call["offset"]] != call["stubDelta"]:
            raise ValueError(f"Windows ARM64 {call['operation']} BL does not target the reviewed thunk")


def windows_send_slot_permissions(binary, addresses):
    headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
    preferred, = re.findall(r"^ImageBase\s+([0-9a-f]+)$", headers, re.M)
    sections = subprocess.check_output(["llvm-readobj", "--sections", binary], text=True)
    ranges = []
    for section in re.findall(r"  Section \{(.*?)\n  \}", sections, re.S):
        if ("IMAGE_SCN_MEM_READ" not in section or "IMAGE_SCN_MEM_EXECUTE" in section
            or "IMAGE_SCN_MEM_WRITE" in section):
            continue
        start, = re.findall(r"^    VirtualAddress: (0x[0-9a-fA-F]+)$", section, re.M)
        size, = re.findall(r"^    VirtualSize: (0x[0-9a-fA-F]+)$", section, re.M)
        base = int(preferred, 16) + int(start, 16)
        ranges.append((base, base + int(size, 16)))
    for slot in addresses:
        if slot % 8 or sum(first <= slot and slot + 8 <= end for first, end in ranges) != 1:
            raise ValueError(f"{binary}: Winsock IAT entry is outside a read-only nonexecutable mapping")


def linked_windows_arm64_send(binary, tools, evidence, body, stubs, environment, local_calls, imports):
    """Check both exact thunk images, their PE IAT bindings, and their decoded addresses."""
    imports_by_site = {call["offset"]: call for call in imports}
    records = []
    for stub_image, call in zip(stubs, (environment, environment["error"]), strict=True):
        expected = imports_by_site[call["offset"]]
        other = [site for site in imports if site != expected]
        checked = linked_clock_import(binary, "windows", tools, evidence, body, stub_image, expected,
                                      environment, [*local_calls, *other])
        base = int(evidence["address"], 16)
        stub = base + call["stubDelta"]
        slot = (stub & ~0xFFF) + call["iatPageDelta"] + call["iatOffset"]
        if checked["stub"] != hex(stub) or checked["slot"] != hex(slot):
            raise ValueError(f"{binary}: {call['operation']} uses a different reviewed thunk or slot")
        offset = expected["offset"]
        checked.update({"apiAbi": environment["apiAbi"], "stubEncoding": stub_image.hex(),
                        "callEncoding": body[offset:offset + 4].hex(), "artifactSha256": evidence["sha256"]})
        records.append(checked)
    windows_send_slot_permissions(binary, (int(record["slot"], 16) for record in records))
    return records


def linked_windows_winsock(binary, tools, evidence, body, stubs, environment, imports, isa, local=()):
    """Bind both executable thunks to their named read-only Winsock IAT entries."""
    start = int(evidence["address"], 16)
    records = []
    for stub_image, operation, binding in zip(stubs, environment["operations"], imports, strict=True):
        site = binding["offset"]
        expected_stub = start + site + operation["stubDelta"]
        if isa == "x86_64":
            record = linked_x86_import(binary, tools, evidence, body, stub_image, binding, environment)
            expected_slot = expected_stub + operation["iatDelta"]
            width = 5
        else:
            record = linked_clock_import(binary, "windows", tools, evidence, body, stub_image, binding,
                                         environment, [*local, *[other for other in imports if other != binding]])
            expected_slot = (expected_stub & ~0xFFF) + operation["iatPageDelta"] + operation["iatOffset"]
            width = 4
        if record["stub"] != hex(expected_stub) or record["slot"] != hex(expected_slot):
            raise ValueError(f"{binary}: {operation['operation']} uses a different reviewed thunk or IAT slot")
        record.update({"apiAbi": environment["apiAbi"], "artifactSha256": evidence["sha256"],
                       "stubEncoding": stub_image.hex(), "callEncoding": body[site:site + width].hex()})
        records.append(record)
    windows_send_slot_permissions(binary, (int(record["slot"], 16) for record in records))
    return records


def _slice(path, tools, section, address, length):
    base, data = tools["text_bytes"](path, section)
    start = address - base
    if not 0 <= start <= len(data) - length:
        raise ValueError(f"{path}: close binding range outside {section}")
    return bytes(data[start:start + length])


def _macho_lazy_record(path, index, slot, symbol, segment_offset):
    data = path.read_bytes()
    magic, _, _, file_type, count, size, flags, _ = struct.unpack_from("<8I", data)
    if magic != 0xfeedfacf or file_type != 2 or (flags & 0x80) == 0:
        raise ValueError(f"{path}: import binding requires a two-level Mach-O executable")
    if 32 + size > len(data):
        raise ValueError(f"{path}: invalid Mach-O load command extent")
    at = 32
    segments, libraries, bind_info = [], [], []
    for _ in range(count):
        cmd, extent = struct.unpack_from("<II", data, at)
        if extent < 8 or at + extent > 32 + size:
            raise ValueError(f"{path}: invalid import binding load command")
        if cmd == 0x19:
            name, addr = struct.unpack_from("<16sQ", data, at + 8)
            segments.append((name.rstrip(b"\x00"), addr))
        elif cmd in {0xc, 0x80000018, 0x8000001f, 0x80000020, 0x80000023}:
            offset, = struct.unpack_from("<I", data, at + 8)
            libraries.append((cmd, data[at + offset:at + extent].split(b"\0", 1)[0]))
        elif cmd == 0x80000022:
            bind_info.append(struct.unpack_from("<II", data, at + 32))
        at += extent
    if len(bind_info) != 1 or libraries != [(0xc, b"/usr/lib/libSystem.B.dylib")]:
        raise ValueError(f"{path}: unexpected libSystem ordinal or lazy-bind table")
    if len(segments) <= 3 or segments[3] != (b"__DATA", slot - segment_offset):
        raise ValueError(f"{path}: reviewed lazy bind record does not address the slot")
    base, length = bind_info[0]
    # SET_SEGMENT_AND_OFFSET_ULEB, SET_DYLIB_ORDINAL_IMM(1),
    # SET_SYMBOL_TRAILING_FLAGS_IMM(0), DO_BIND, DONE.
    if not 0 <= segment_offset < 0x4000:
        raise ValueError(f"{path}: invalid two-byte lazy slot offset")
    offset_bytes = bytes([segment_offset] if segment_offset < 128 else
                         [0x80 | (segment_offset & 127), segment_offset >> 7])
    opcodes = b"\x73" + offset_bytes + b"\x11\x40" + symbol.encode("ascii") + b"\x00\x90\x00"
    if base + length > len(data) or not 0 <= index <= length - len(opcodes):
        raise ValueError(f"{path}: out of bounds lazy bind record")
    if data[base + index:base + index + len(opcodes)] != opcodes:
        raise ValueError(f"{path}: lazy bind program does not bind this slot to {symbol}")
    return opcodes


def _checked_code(path, tools, section, address, expected):
    tools["check_linked_mapping"](path, "macos", address, len(expected))
    actual = _slice(path, tools, section, address, len(expected))
    if actual != expected:
        raise ValueError(f"{path}: bytes of {section} at {address:#x} differ from the import image")


def _signed(word, width):
    return (word ^ (1 << (width - 1))) - (1 << (width - 1))


def _a64_adrp(pc, word):
    return (pc & ~0xfff) + 4096 * _signed(((word >> 29) & 3) | (((word >> 5) & 0x7ffff) << 2), 21)


def bind_macos_lazy_import(path, tools, environment, address, body, stub_image, helper_image, common_image,
                           *, symbol, segment_offset, tail=False):
    """Bind the archive-resolved call, helper path, and named dyld services."""
    site = environment["offset"]
    instruction = address + site
    if environment["apiAbi"] == "aapcs64":
        word = int.from_bytes(body[site:site + 4], "little")
        if word >> 26 != (0x05 if tail else 0x25):
            raise ValueError(f"{path}: import does not use the expected branch")
        stub = instruction + 4 * _signed(word & 0x3ffffff, 26)
        adrp, load, jump = struct.unpack("<III", stub_image)
        if adrp & 0x9f00001f != 0x90000010 or load & 0xffc003ff != 0xf9400210 or jump != 0xd61f0200:
            raise ValueError(f"{path}: unexpected A64 import stub")
        slot = _a64_adrp(stub, adrp) + 8 * ((load >> 10) & 0xfff)
        lit, branch, index = struct.unpack("<III", helper_image)
        if lit != 0x18000050 or branch >> 26 != 5:
            raise ValueError(f"{path}: unexpected A64 lazy helper")
        helper = int.from_bytes(_slice(path, tools, "__la_symbol_ptr", slot, 8), "little")
        common = helper + 4 + 4 * _signed(branch & 0x3ffffff, 26)
        ca, add, push, ba, bl, br = struct.unpack("<6I", common_image)
        if (ca & 0x9f00001f != 0x90000011 or add & 0xffc003ff != 0x91000231 or
            push != 0xa9bf47f0 or ba & 0x9f00001f != 0x90000010 or
            bl & 0xffc003ff != 0xf9400210 or br != 0xd61f0200):
            raise ValueError(f"{path}: unexpected A64 binder tail")
        cookie = _a64_adrp(common, ca) + ((add >> 10) & 0xfff)
        binder = _a64_adrp(common + 12, ba) + 8 * ((bl >> 10) & 0xfff)
    else:
        if body[site] != (0xe9 if tail else 0xe8) or stub_image[:2] != b"\xff\x25" or helper_image[:1] != b"\x68" or helper_image[5:6] != b"\xe9":
            raise ValueError(f"{path}: unexpected x86-64 import call, stub, or helper")
        if common_image[:3] != b"\x4c\x8d\x1d" or common_image[7:11] != b"\x41\x53\xff\x25":
            raise ValueError(f"{path}: unexpected x86-64 binder tail")
        stub = instruction + 5 + int.from_bytes(body[site + 1:site + 5], "little", signed=True)
        slot = stub + 6 + int.from_bytes(stub_image[2:], "little", signed=True)
        helper = int.from_bytes(_slice(path, tools, "__la_symbol_ptr", slot, 8), "little")
        index = int.from_bytes(helper_image[1:5], "little", signed=True)
        common = helper + 10 + int.from_bytes(helper_image[6:], "little", signed=True)
        cookie = common + 7 + int.from_bytes(common_image[3:7], "little", signed=True)
        binder = common + 15 + int.from_bytes(common_image[11:], "little", signed=True)

    # These model constants describe the three link-time code/data transfers.
    for name, actual in (("stubDelta", stub-address), ("helperDelta", helper-stub),
                         ("commonDelta", common-helper), ("lazyBindIndex", index),
                         ("slotDelta", slot-address), ("cookieDelta", cookie-address),
                         ("binderSlotDelta", binder-address)):
        if environment[name] != actual:
            raise ValueError(f"{path}: import {name} differs from modeled address")
    _checked_code(path, tools, "__stubs", stub, stub_image)
    _checked_code(path, tools, "__stub_helper", helper, helper_image)
    _checked_code(path, tools, "__stub_helper", common, common_image)
    symbol_table = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
    if re.findall(r"^([0-9a-f]+) [dDbB] __dyld_private$", symbol_table, re.M) != [f"{cookie:016x}"]:
        raise ValueError(f"{path}: incorrect dyld binder loader cookie")
    rebases = subprocess.check_output(["llvm-objdump", "--macho", "--rebase", path], text=True)
    if len(re.findall(rf"^__DATA\s+__la_symbol_ptr\s+(?i:{slot:#x})\s+pointer\s*$", rebases, re.M)) != 1:
        raise ValueError(f"{path}: unresolved import pointer does not rebase to helper")
    lazy = subprocess.check_output(["llvm-objdump", "--macho", "--lazy-bind", path], text=True)
    if len(re.findall(rf"^__DATA\s+__la_symbol_ptr\s+(?i:{slot:#x})\s+libSystem\s+{re.escape(symbol)}\s*$", lazy, re.M)) != 1:
        raise ValueError(f"{path}: import slot does not use the expected lazy libSystem bind")
    indirect = subprocess.check_output(["llvm-objdump", "--macho", "--indirect-symbols", path], text=True)
    for section, target in (("__TEXT,__stubs", stub), ("__DATA,__la_symbol_ptr", slot)):
        blocks = re.findall(rf"^Indirect symbols for \({section}\)[^\n]*\n(.*?)(?=^Indirect symbols|\Z)",
                            indirect, re.M | re.S)
        if len(blocks) != 1 or re.findall(rf"^\s*(?i:{target:#018x})\s+\d+\s+(\S+)$",
                                          blocks[0], re.M) != [symbol]:
            raise ValueError(f"{path}: missing named import entry in {section}")
    macos_clock_slot(path, environment["library"], "dyld_stub_binder", binder)
    opcodes = _macho_lazy_record(path, index, slot, symbol, segment_offset)
    return {"instruction": hex(instruction), "stub": hex(stub), "slot": hex(slot),
            "helper": hex(helper), "common": hex(common), "loaderCookie": hex(cookie),
            "binderSlot": hex(binder), "index": index, "symbol": symbol,
            "bindEncoding": opcodes.hex(),
            "stubEncoding": stub_image.hex(), "helperEncoding": helper_image.hex(),
            "commonEncoding": common_image.hex(), "artifactSha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def macos_loader_calls(isa, body, bindings, environment):
    if "cleanup" not in environment:
        return (arm64_calls if isa == "arm64" else x86_calls)(body, [*bindings, *environment["operations"]])
    cleanup = environment["cleanup"]
    sites = [*bindings, {"offset": cleanup["call"]}, *environment["operations"][:-1]]
    calls = (arm64_calls if isa == "arm64" else x86_calls)(body, sites)
    if calls[cleanup["call"]] != cleanup["entry"]:
        raise ValueError("Receive does not enter the checked cleanup handler")
    return calls


def macos_loader_model(claim, image):
    """Decode the appended Lean import images, with lengths checked independently."""
    arm = claim["isa"] == "arm64"
    extent = claim["executableExtent"]
    base, common, cookie, binder = struct.unpack_from("<4Q", image, extent)
    cursor = extent + 32
    common_code = image[cursor:cursor + (24 if arm else 15)]
    cursor += len(common_code)
    ops = []
    for op in claim["environment"]["operations"]:
        site, stub, slot, helper, index, length = struct.unpack_from("<6Q", image, cursor)
        cursor += 48
        eager = op["binding"] == "eager"
        stub_len = 12 if arm else 6
        helper_len = 0 if eager else (12 if arm else 10)
        if site != op["offset"] or (eager and (helper or index or length)) or (not eager and not length):
            raise ValueError("unexpected Mach-O import geometry")
        thunk = image[cursor:cursor + stub_len]
        cursor += stub_len
        resolution = image[cursor:cursor + helper_len]
        cursor += helper_len
        program = image[cursor:cursor + length]
        cursor += length
        ops.append(({**op, "stubDelta": stub - base, "slotDelta": slot - base,
                     "helperDelta": helper - stub, "lazyBindIndex": index,
                     "commonDelta": common - helper, "cookieDelta": cookie - base,
                     "binderSlotDelta": binder - base}, thunk, resolution, program))
    if cursor != len(image):
        raise ValueError("incomplete or trailing Mach-O import data")
    return base, common_code, ops


def macos_loader_archive(archive, tools, claim, body, model, native_calls):
    """Reconstruct shell.o's unrelocated bytes and check every relocation in the verified ranges."""
    isa = claim["isa"]
    arm = isa == "arm64"
    symbol = claim["macosSymbol"]
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if members.count("shell.o") != 1:
        raise ValueError(f"{archive}: expected exactly one shell.o")
    with tempfile.TemporaryDirectory(prefix="discv5-loader-") as directory:
        obj = Path(directory) / "shell.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "shell.o"]))
        symbols = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        undefined = subprocess.check_output(
            ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
        start = tools["symbol_address"](symbols, symbol)
        thunk_name = ".Lshell_send_error" if arm else ".Lshell_receive_error"
        eager = any(op["binding"] == "eager" for op, *_ in model[2])
        thunk = tools["symbol_address"](symbols, thunk_name) if eager else None
        calls = macos_loader_calls(isa, body, claim["localCalls"], claim["environment"])
        raw = bytearray(body)
        relocs = []
        for offset, name in native_calls.items():
            if start + calls[offset] != tools["symbol_address"](symbols, name):
                raise ValueError(f"{archive}: incorrect child address for {name}")
            if not arm:
                relocs.append((start + offset + 1, "X86_64_RELOC_BRANCH", name))
                raw[offset + 1:offset + 5] = bytes(4)
        for op, _, _, _ in model[2]:
            site, name = op["offset"], op["symbol"]
            tail = site == len(body) - (4 if arm else 5)
            if undefined.count(name) != 1:
                raise ValueError(f"{archive}: missing libSystem import {name}")
            if op["binding"] == "eager":
                if start + calls[site] != thunk:
                    raise ValueError(f"{archive}: wrong errno thunk")
                if arm:
                    continue
                name = thunk_name
            if arm:
                raw[site:site + 4] = struct.pack("<I", 0x14000000 if tail else 0x94000000)
                relocs.append((start + site, "ARM64_RELOC_BRANCH26", name))
            else:
                raw[site + 1:site + 5] = bytes(4)
                relocs.append((start + site + 1, "X86_64_RELOC_BRANCH", name))
        images = {symbol: raw}
        if eager and arm:
            thunk_code = bytes.fromhex("10000090100240f900021fd6")
            relocs.extend([(thunk, "ARM64_RELOC_GOT_LOAD_PAGE21", "___error"),
                           (thunk + 4, "ARM64_RELOC_GOT_LOAD_PAGEOFF12", "___error")])
        elif eager:
            thunk_code = bytes.fromhex("ff2500000000")
            relocs.append((thunk + 2, "X86_64_RELOC_GOT", "___error@GOTPCREL"))
        if eager:
            images[thunk_name] = thunk_code
        result = tools["check_image"](obj, "macos", isa, images,
                                      archive=archive, verify_loader=True, raw_macho_relocations=relocs)
        evidence = result[symbol]
        evidence["member"] = "shell.o"
        evidence["machoImportRelocations"] = [
            {"relocation": hex(at), "type": kind, "symbol": name} for at, kind, name in sorted(relocs)]
        if eager:
            evidence["errnoThunk"] = result[thunk_name]
        return {symbol: evidence}


def linked_macos_loader(binary, tools, claim, body, model, address):
    base, common_code, ops = model
    if address != base:
        raise ValueError(f"{binary}: unexpected Mach-O link base")
    arm = claim["isa"] == "arm64"
    calls = macos_loader_calls(claim["isa"], body, claim["localCalls"], claim["environment"])
    if not arm:
        tail = (ops[-1][0]["offset"], base + ops[-1][0]["stubDelta"]) if "cleanup" in claim["environment"] else None
        tools["check_x86_calls"](binary, base, body, calls, tail_jump=tail)
    imports = []
    for op, thunk, helper, program in ops:
        site = op["offset"]
        tail = site == len(body) - (4 if arm else 5)
        if op["binding"] == "lazy":
            slot = base + op["slotDelta"]
            record = bind_macos_lazy_import(
                binary, tools, op, address, body, thunk, helper, common_code, symbol=op["symbol"],
                segment_offset=slot - (0x100014000 if arm else 0x100010000), tail=tail)
            if record["bindEncoding"] != program.hex():
                raise ValueError(f"{binary}: lazy bind bytecode differs from the modeled program")
        else:
            stub = address + calls[site]
            if arm:
                adrp, load, jump = struct.unpack("<III", thunk)
                if adrp & 0x9f00001f != 0x90000010 or load & 0xffc003ff != 0xf9400210 or jump != 0xd61f0200:
                    raise ValueError(f"{binary}: invalid A64 errno thunk")
                slot = _a64_adrp(stub, adrp) + 8 * ((load >> 10) & 0xfff)
            else:
                if thunk[:2] != b"\xff\x25":
                    raise ValueError(f"{binary}: invalid Intel errno thunk")
                slot = stub + 6 + int.from_bytes(thunk[2:], "little", signed=True)
            if (stub, slot) != (base + op["stubDelta"], base + op["slotDelta"]):
                raise ValueError(f"{binary}: wrong Receive errno binding")
            _checked_code(binary, tools, "__text", stub, thunk)
            macos_clock_slot(binary, op["library"], op["symbol"], slot)
            record = {"instruction": hex(address + site), "stub": hex(stub), "slot": hex(slot),
                      "symbol": op["symbol"], "stubEncoding": thunk.hex()}
        imports.append(record)
    return imports


def macos_send_unwind(binary, address, extent, isa, *, receive=False):
    headers = subprocess.check_output(["llvm-objdump", "--macho", "--private-headers", binary], text=True)
    text = re.findall(r"^ *segname __TEXT\s*\n +vmaddr (0x[0-9a-f]+)$", headers, re.M | re.I)
    if len(text) != 1:
        raise ValueError(f"{binary}: expected a unique Mach-O __TEXT base")
    if re.findall(r"^ +minos ([0-9.]+)$", headers, re.M) != ["11.0"]:
        raise ValueError(f"{binary}: expected the validated macOS 11.0 deployment target")
    mach_header = subprocess.check_output(["llvm-objdump", "--macho", "--private-header", binary], text=True)
    if " TWOLEVEL " not in mach_header or "name /usr/lib/libSystem.B.dylib " not in headers:
        raise ValueError(f"{binary}: expected two-level binding to the system libSystem dylib")
    offset = address - int(text[0], 16)
    unwind = subprocess.check_output(["llvm-objdump", "--macho", "--unwind-info", binary], text=True)
    encoding = re.findall(rf"function offset={offset:#010x}, encoding\[\d+\]=(0x[0-9a-f]+)", unwind, re.I)
    reviewed = 0x030014F8 if isa == "arm64" else 0x04001980
    if receive:
        reviewed = 0x03001538 if isa == "arm64" else 0x040019D8
    if [int(value, 16) for value in encoding] != [reviewed]:
        raise ValueError(f"{binary}: expected the reviewed shell DWARF unwind entry")
    fde_offset = reviewed & 0xFFFFFF
    frames = subprocess.check_output(["llvm-objdump", "--macho", "--dwarf=frames", binary], text=True)
    records = re.findall(rf"^{fde_offset:08x} [^\n]+ FDE [^\n]+ pc=0*{address:x}\.\.\.0*{address + extent:x}\n"
                         r"((?: +[^\n]*\n)+)", frames, re.M | re.I)
    spills = ([(29, 192), (30, 184), (19, 176), (20, 168), (21, 160), (22, 152), (23, 144), (24, 136)]
              if isa == "arm64" else [(3, 16), (6, 24), (12, 32), (13, 40), (14, 48), (15, 56)])
    frame = 272 if receive else 192
    if receive and isa == "arm64":
        spills = [(r, n + 80) for r, n in spills]
    if len(records) != 1 or f"DW_CFA_def_cfa_offset: +{frame}" not in records[0] or any(
        not re.search(rf"DW_CFA_offset: reg{reg} -{off}$", records[0], re.M) for reg, off in spills
    ):
        raise ValueError(f"{binary}: Shell call frame does not match the reviewed CFA and spill slots")
    return {"functionOffset": hex(offset), "encoding": encoding[0], "fdeOffset": hex(fde_offset),
            "frameCFA": frame, "minimumMacOS": "11.0"}


def verify(build, claims, modeled, modeled_data=None, imported_source=None, keccak_source=None,
           riscv_source=None, gcm_source=None, ctr_sources=None, identity_supplier=None, encoder_sources=None, signing_exports=None):
    here = Path(__file__).parent
    tools = runpy.run_path(str(here / "check_byte_helper_images.py"))
    registry = runpy.run_path(str(here / "check_equal.py"))
    targets = registry["TARGETS"]
    expected = tools["read_images"](modeled, require_all_isas=False, allow_platform_variants=True)
    if set(expected) != {(registry["image_isa"](claim), claim["function"]) for claim in claims}:
        raise ValueError("the exported images do not match the approved claim set")
    registered = {registry["claim_key"](claim): claim for claim in claims}
    expected_data = read_local_data(modeled_data, claims)
    curves = {}

    def checked_curve(isa):
        if identity_supplier is None or isa not in (signing_exports or {}):
            raise ValueError("missing pinned curve image export or supplier")
        if isa not in curves:
            checker = registry["IMPORTED"]["SIGN_CHECK"]
            models = checker["read_models"](signing_exports[isa])
            curves[isa] = models, checker["check"](build, identity_supplier, models, isa)
        return curves[isa]

    checked = []
    for claim in claims:
        fn, isa = claim["function"], claim["isa"]
        _, abi, _ = targets[isa]
        shell = "os" in claim
        systems = registry["claim_systems"](claim)
        body = expected[registry["image_isa"](claim), fn]
        if fn == registry["IMPORTED"]["SIGN_CHECK"]["DATAGRAM"]:
            checker = registry["IMPORTED"]["SIGN_CHECK"]
            if claim != checker["datagram_registration"](isa):
                raise ValueError(f"{isa}: unreviewed OnDatagram binding")
            calls = (build / f"linux-{isa}" / "calls.txt").read_text().splitlines()
            actual = {child for owner, child in map(str.split, calls) if owner == fn}
            if actual != set(checker["NODE_WRAPPERS"][fn]["callees"]):
                raise ValueError(f"{isa}: unexpected OnDatagram callees")
            images, verified = checked_curve(isa)
            artifacts = checker["datagram_receipts"](build, body, images, isa, verified)
            checked.append({**claim, "proof": "equal", "theorem": registry["theorem_name"](claim),
                            "artifacts": artifacts})
            continue
        if fn == registry["IMPORTED"]["SIGN_CHECK"]["CHANGE"]:
            checker = registry["IMPORTED"]["SIGN_CHECK"]
            if claim != checker["change_registration"](isa):
                raise ValueError(f"{isa}: unreviewed RecordChange binding")
            calls = (build / f"linux-{isa}" / "calls.txt").read_text().splitlines()
            if {child for owner, child in map(str.split, calls) if owner == fn} != set(checker["CHANGE_CALLEES"]):
                raise ValueError(f"{isa}: unexpected RecordChange callees")
            images, verified = checked_curve(isa)
            artifacts = checker["change_receipts"](build, body, images, isa, verified)
            checked.append({**claim, "proof": "equal", "theorem": registry["theorem_name"](claim),
                            "artifacts": artifacts})
            continue
        if spec := registry["imported_call"](claim):
            support = registry["IMPORTED"]
            provider = ((ctr_sources or {}).get(isa) if support["ctr_import"](spec) else
                        gcm_source if support["gcm_import"](spec) else
                        riscv_source if support["riscv_import"](spec) or
                        (support["identity_import"](spec) and isa == "riscv64") else imported_source)
            if spec in support["ENCODE"].values():
                provider, exports = (encoder_sources or {}).get(isa, (None, None))
            if spec in support["HANDLE"].values():
                decoder_claim = registered.get(("discv5_enr_decode", isa, None))
                if not decoder_claim or registry["imported_call"](decoder_claim) != support["ENR"][isa]:
                    raise ValueError("dispatcher requires the pinned ENR decoder provider")
                provider = decoder_claim["importedCall"]
            if provider is None:
                raise ValueError("missing exact imported source for linked image verification")
            native_calls = build / f"linux-{isa}" / "calls.txt"
            actual = {callee for caller, callee in (row.split() for row in native_calls.read_text().splitlines())
                      if caller == fn}
            leaves = support["import_leaves"](spec)
            local = {call["function"] for call in claim.get("localCalls", ())}
            if actual != {leaf["symbol"] for leaf in leaves} | local:
                raise ValueError(f"{fn}: built calls differ from the registered imports")
            if spec in support["SIGNING"]:
                images, verified = checked_curve(isa)
                artifacts = support["SIGN_CHECK"]["signing_receipts"](build, body, images, isa, verified, fn)
            elif spec in support["DERIVE"].values():
                if identity_supplier is None:
                    raise ValueError("missing pinned DeriveKeys proof provider")
                verified = checked_curve(isa)[1]
                artifacts = support["DERIVE_CHECK"]["check_registered"](
                    build, body, tools, Path(shutil.which("llvm-objdump")).parent, identity_supplier, isa, verified)
            elif spec in support["ENCODE"].values():
                decoder = {"arm64": arm64_calls, "x86_64": x86_calls, "riscv64": riscv_calls}[isa]
                artifacts = support["PACKET_ENCODE"]["check"](
                    build, provider, isa, systems, body, expected[isa, "discv5_copy"],
                    expected[isa, "discv5_store_be"], expected_data[isa, fn, "protocol"], exports, decoder)
            elif spec in support["HANDLE"].values():
                decoder = {"arm64": arm64_calls, "x86_64": x86_calls, "riscv64": riscv_calls}[isa]
                artifacts = support["DISPATCH"]["check"](build, isa, systems, body, decoder, spec)
            elif spec in support["ENR"].values():
                llvm = Path(shutil.which("llvm-objdump")).parent
                helper = support["ID_VERIFY_ARM64_CHECK" if isa == "arm64" else "ID_VERIFY_NONARM"]
                providers = support["SIGN_CHECK"]["verifier_providers"](
                    build, isa, spec["calls"][-1], checked_curve(isa)[1],
                    helper["NATIVE"]["image"], llvm, caller=fn)
                if isa == "riscv64":
                    if riscv_source is None:
                        raise ValueError("missing the pinned RISC-V ENR providers")
                    artifacts = support["ENR_RV_CHECK"]["check_registered"](
                        build, body, tools, llvm, riscv_source, providers)
                elif isa == "arm64":
                    artifacts = support["ENR_CHECK"]["check_registered"](
                        build, body, tools, arm64_calls, llvm, providers)
                else:
                    if imported_source is None or keccak_source is None:
                        raise ValueError("missing the pinned x86 ENR providers")
                    artifacts = support["ENR_X86_CHECK"]["check_registered"](
                        build, body, tools, llvm, imported_source, keccak_source, providers)
            elif spec in support["VERIFY"].values():
                _, graph = checked_curve(isa)
                llvm = Path(shutil.which("llvm-objdump")).parent
                helper = support["ID_VERIFY_ARM64_CHECK" if isa == "arm64" else "ID_VERIFY_NONARM"]
                providers = support["SIGN_CHECK"]["verifier_providers"](
                    build, isa, spec, graph, helper["NATIVE"]["image"], llvm)
                digest_source = riscv_source if isa == "riscv64" else keccak_source
                if digest_source is None:
                    raise ValueError("missing the pinned Verify and Keccak provider")
                if isa == "arm64":
                    artifacts = helper["check_registered"](
                        build, body, tools, arm64_calls, llvm, provider, digest_source, providers)
                else:
                    artifacts = helper["check_registered"](
                        build, body, tools, llvm, provider, digest_source, isa, providers)
            elif spec in (support["CTR_PACKET_ARM64"], support["CTR_PACKET_X86"]):
                artifacts = support["ctr_helper"](spec)["check"](
                    build, provider, root=here.resolve().parents[1], expected_body=body,
                    expected_copy=expected[isa, "discv5_copy"], expected_load_be=expected[isa, "discv5_load_be"],
                    expected_protocol=expected_data[isa, fn, "protocol"])
            elif support["ctr_import"](spec):
                helper = support["SEND_WHOAREYOU"] if isa == "arm64" else support["SEND_WHOAREYOU_X86"]
                artifacts = helper["check"](
                    build, provider, expected_body=body, expected_copy=expected[isa, "discv5_copy"])
            elif spec == support["GCM_ARM64"]:
                artifacts = support["MESSAGE_DECRYPT"]["verify"](
                    build, body, expected[isa, "discv5_copy"], tools, gcm_source)
            elif spec == support["GCM_X86"]:
                artifacts = support["MESSAGE_DECRYPT_X86"]["verify"](
                    build, body, expected[isa, "discv5_copy"], tools, gcm_source)
            elif spec == support["CTR_PACKET_RISCV64"]:
                artifacts = support["PACKET_DECODE_RISCV64"]["verify"](
                    build, body, tools, riscv_source, riscv_calls, expected[isa, "discv5_copy"],
                    expected[isa, "discv5_load_be"], expected_data[isa, fn, "protocol"])
            elif spec == support["CTR_RISCV64"]:
                artifacts = support["SEND_WHOAREYOU_RISCV64"]["verify"](
                    build, here.resolve().parents[1], body, tools, riscv_source, riscv_calls)
            elif spec == support["GCM_RISCV64"]:
                artifacts = support["MESSAGE_DECRYPT_RISCV64"]["verify"](
                    build, here.resolve().parents[1], body, tools, riscv_source, riscv_calls)
            elif spec == support["HASH_ARM64"]:
                if keccak_source is None:
                    raise ValueError("missing exact Keccak-256 proof source")
                artifacts = support["HASH"]["exact_artifacts"](
                    build, leaves, body, expected[isa, "discv5_copy"], tools, arm64_calls,
                    imported_source, keccak_source)
            elif spec == support["RANDOM_ARM64"]:
                artifacts = support["HASH"]["exact_artifacts"](
                    build, leaves, body, expected[isa, "discv5_copy"], tools, arm64_calls,
                    imported_source, None, function=fn, copy_call=support["RANDOM_ARM64_COPY"],
                    extent=support["RANDOM_ARM64_EXTENT"])
            elif spec == support["HASH_X86"]:
                if keccak_source is None:
                    raise ValueError("missing exact Keccak-256 proof source")
                artifacts = support["HASH_X86_HELPERS"]["exact_artifacts"](
                    build, body, tools, imported_source, keccak_source)
            elif spec == support["HASH_RISCV64"]:
                artifacts = support["HASH_RV_HELPERS"]["exact_artifacts"](
                    build, here.resolve().parents[1], body, tools, riscv_source, riscv_calls)
            elif spec == support["RANDOM_RISCV64"]:
                artifacts = support["RANDOM_RV_HELPERS"]["exact_artifacts"](
                    build, here.resolve().parents[1], body, tools, riscv_source, riscv_calls)
            elif spec == support["SHA256_RISCV64"]:
                artifacts = support["RESEED_RISCV64"]["exact_artifacts"](
                    build, here.resolve().parents[1], body, tools, riscv_source, riscv_calls)
            elif spec in (support["SHA256_X86"], support["RANDOM_X86"]):
                artifacts = support["RESEED_X86"]["exact_artifacts"](
                    build, body, tools, imported_source, spec=spec, function=fn, extent=claim["executableExtent"])
            else:
                artifacts = support["exact_artifacts"](build, spec, body, tools, arm64_calls, imported_source)
            checked.append({**claim, "proof": "equal", "theorem": registry["theorem_name"](claim),
                            "artifacts": artifacts})
            continue
        environment = registry["environment_boundary"](claim)
        rng_import = registry["system_rng_import"](claim)
        clock_import = registry["system_clock_import"](claim) or rng_import
        direct_got = claim["profile"] == registry["SHELL_MACOS_X86_CLOCK"]
        close_import = registry["system_macos_close_import"](claim)
        send_imports = registry["system_windows_send_imports"](claim)
        windows_close = registry["system_windows_close_imports"](claim)
        socket_imports = registry["system_windows_socket_imports"](claim)
        winsock_imports = windows_close or socket_imports or (send_imports if isa == "x86_64" else ())
        winsock_stubs = ()
        macos_send_imports = registry["system_macos_send_imports"](claim)
        macos_send_thunks = ()
        loader_model = None
        send_stubs = ()
        close_linked = None
        stub_image = None
        calls_at = {site["offset"]: site["function"] for site in claim.get("localCalls", [])}
        syscall = None
        additional_syscalls = ()
        if shell:
            if clock_import is not None and rng_import is None:
                clock_arguments(body, isa, claim["os"], environment)
            shell_calls = registry["shell_calls"](claim)
            if environment is not None and clock_import is None and close_import is None and not (send_imports or macos_send_imports or winsock_imports):
                syscall = environment.get("offset")
            if claim["profile"] in (registry["SHELL_MACOS_ARM64_RECEIVE"], registry["SHELL_MACOS_X86_RECEIVE"],
                                registry["SHELL_MACOS_ARM64_OPEN"], registry["SHELL_MACOS_X86_OPEN"]):
                loader_model = macos_loader_model(claim, body)
                body = body[:claim["executableExtent"]]
                macos_loader_calls(isa, body, shell_calls, environment)
            elif winsock_imports:
                extent = claim["executableExtent"]
                stub_len = 6 if isa == "x86_64" else 12
                if len(body) != extent + len(winsock_imports) * stub_len:
                    raise ValueError(f"{fn}: expected the exact caller and PE import thunk images")
                winsock_stubs = tuple(body[i:i + stub_len] for i in range(extent, len(body), stub_len))
                body = body[:extent]
                (x86_calls if isa == "x86_64" else arm64_calls)(body, [*shell_calls, *winsock_imports])
                if send_imports and (extent != 166 or body[120:123] != bytes.fromhex("4531c9")):
                    raise ValueError(f"{fn}: expected the Win64 send wrapper with zero flags in R9D")
            elif send_imports:
                extent = claim["executableExtent"]
                if len(body) != extent + 24:
                    raise ValueError(f"{fn}: expected the exact caller and two PE import thunk images")
                send_stubs = (body[extent:extent + 12], body[extent + 12:])
                body = body[:extent]
                windows_arm64_send_boundary(body, shell_calls, send_imports, environment)
            elif macos_send_imports:
                extent = claim["executableExtent"]
                site = macos_send_imports[0]["offset"]
                if isa == "arm64":
                    if len(body) != extent + 24:
                        raise ValueError(f"{fn}: expected two exact 12-byte import thunks")
                    macos_send_thunks = (body[extent:extent + 12], body[extent + 12:])
                    body = body[:extent]
                    arm64_calls(body, [*shell_calls, *macos_send_imports])
                    if struct.unpack_from("<II", body, site - 8) != (0x52800003, 0x910103e4):
                        raise ValueError(f"{fn}: expected Darwin sendto flags zero and the stack sockaddr")
                elif len(body) != extent or body[site - 5:site] != bytes.fromhex("31c94989e0"):
                    raise ValueError(f"{fn}: expected Darwin sendto flags zero and the stack sockaddr")
            elif close_import is not None:
                extent = claim["executableExtent"]
                stub_len, helper_len, common_len = (6, 10, 15) if isa == "x86_64" else (12, 12, 24)
                stub_end = extent + stub_len
                helper_end = stub_end + helper_len
                if shell_calls or len(body) != helper_end + common_len:
                    raise ValueError(f"{fn}: expected the exact caller, lazy stub and two helper images")
                close_linked = (body[extent:stub_end], body[stub_end:helper_end], body[helper_end:])
                body = body[:extent]
                (x86_calls if isa == "x86_64" else arm64_calls)(body, [close_import])
            elif clock_import is not None and not direct_got:
                extent = claim["executableExtent"]
                stub_length = 6 if isa == "x86_64" else 12
                if len(body) != extent + stub_length:
                    raise ValueError(f"{fn}: expected the exact caller and import thunk images")
                body, stub_image = body[:extent], body[extent:]
                (x86_calls if isa == "x86_64" else arm64_calls)(
                    body, [*shell_calls, clock_import] if rng_import is not None else [clock_import])
            elif fn == "discv5_shell_open" and claim["os"] == "linux":
                linux_open_boundary(isa, body, shell_calls, environment, claim["executableExtent"])
                if isa == "x86_64":
                    additional_syscalls = tuple(call["offset"] for call in environment["operations"])
            elif claim["profile"] == registry["SHELL_LINUX_ARM64_SEND"]:
                linux_arm64_send_boundary(body, shell_calls, environment)
            elif claim["profile"] == registry["SHELL_LINUX_ARM64_RECEIVE"]:
                linux_arm64_receive_boundary(body, shell_calls, environment)
            elif isa == "arm64":
                arm64_calls(body, shell_calls, syscall)
            elif claim["profile"] == registry["SHELL_LINUX_RV64_SEND"]:
                linux_riscv64_send_boundary(body, shell_calls, environment, claim.get("executableExtent"))
            elif claim["profile"] == registry["SHELL_LINUX_RV64_RECEIVE"]:
                linux_riscv64_receive_boundary(body, shell_calls, environment, claim.get("executableExtent"))
            elif isa == "riscv64":
                riscv_calls(body, shell_calls, syscall)
            elif claim["profile"] == registry["SHELL_X86_CLOCK_ENTROPY"]:
                x86_calls(body, shell_calls, syscall)
            elif claim["profile"] == registry["SHELL_LINUX_X86_SEND"]:
                linux_x86_send_boundary(body, shell_calls, environment)
            elif claim["profile"] == registry["SHELL_LINUX_X86_RECEIVE"]:
                linux_x86_receive_boundary(body, shell_calls, environment)
                additional_syscalls = tuple(call["offset"] for call in environment["operations"])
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
                native_calls = {offset: registered[registry["callee_key"](claim, callee)].get("macosSymbol", callee)
                                for offset, callee in calls_at.items()}
            if os_name == "macos" and isa == "x86_64" and rng_import is not None:
                native_calls = {**native_calls, rng_import["offset"]: ".Lshell_clock_entropy"}
            image = {symbol: body}
            local_data = [expected_data[isa, fn, binding["name"]] for binding in claim.get("localData", [])]
            if loader_model:
                archive = macos_loader_archive(directory / "libasm-discv5.a", tools, claim, body,
                                                loader_model, native_calls)
            else:
                archive = tools["check_archive"](directory / "libasm-discv5.a", os_name, isa, image,
                                                 verify_loader=True, call_bindings={symbol: native_calls},
                                                 data_bindings={symbol: local_data},
                                                 member="shell.o" if shell else "discv5.o",
                                                 system_clock_import=close_import or (clock_import if os_name == "windows" or direct_got else None),
                                                 arm64_pe_imports=(send_imports or winsock_imports) if isa == "arm64" else (),
                                                 x86_pe_imports=winsock_imports if isa == "x86_64" else (),
                                                 x86_macho_imports=macos_send_imports if isa == "x86_64" else ())
            if macos_send_thunks:
                archive[symbol]["machoImportRelocations"] = [
                    macos_archive_clock(directory / "libasm-discv5.a", tools, archive[symbol], body, image,
                                        op, [*shell_calls, *[other for other in macos_send_imports if other != op]],
                                        thunk=thunk)
                    for op, image, thunk in zip(macos_send_imports, macos_send_thunks,
                                                (".Lshell_sendto", ".Lshell_send_error"), strict=True)
                ]
            if close_import is not None:
                archive[symbol]["closeImportRelocation"] = archive[symbol].pop("clockImportRelocation")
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
                    binary, os_name, isa, image, verify_loader=True,
                    call_bindings={} if loader_model else {symbol: native_calls},
                    data_bindings={symbol: local_data}, executable_extent=claim.get("executableExtent"),
                    entry_alignment=claim.get("entryAlignment", 1), verify_leaf=shell and not loader_model,
                    x86_syscall=syscall if shell and isa == "x86_64" else None,
                    x86_import_call=(clock_import or close_import)["offset"]
                    if isa == "x86_64" and (clock_import or close_import) is not None else None,
                    x86_import_got=direct_got, x86_additional_syscalls=additional_syscalls,
                    x86_macho_imports=macos_send_imports if isa == "x86_64" else (),
                    x86_additional_imports=tuple(call["offset"] for call in winsock_imports) if isa == "x86_64" else ())[symbol]
                if isa == "riscv64" and (registry["challenge_new"](claim) or fn in (
                        "discv5_on_message_packet", "discv5_on_handshake")):
                    addresses = {"discv5_challenge_new": {"runner": 0x47510, "node": 0x432D0},
                                 "discv5_on_message_packet": {"runner": 0x48970, "node": 0x44730},
                                 "discv5_on_handshake": {"runner": 0x48D10, "node": 0x44AD0}}
                    if int(record[name]["address"], 16) != addresses[fn][name]:
                        raise ValueError(f"{target}/{name}: unexpected linked {fn} address")
                    record["loadMapping"] = "pc = fixed linked executable symbol address + byte offset"
                if winsock_imports:
                    key = ("winsockCloseImports" if windows_close else
                           "winsockOpenImports" if fn == "discv5_shell_open" else
                           "winsockReceiveImports" if socket_imports else "winsockSendImports")
                    record[name][key] = linked_windows_winsock(
                        binary, tools, record[name], body, winsock_stubs, environment, winsock_imports,
                        isa, shell_calls)
                elif send_imports:
                    record[name]["winsockImports"] = linked_windows_arm64_send(
                        binary, tools, record[name], body, send_stubs, environment, shell_calls, send_imports)
                if loader_model:
                    address = int(record[name]["address"], 16)
                    opening = fn == "discv5_shell_open"
                    key = "macosOpenImports" if opening else "macosReceiveImports"
                    record[name][key] = linked_macos_loader(binary, tools, claim, body, loader_model, address)
                    if not opening:
                        record[name]["receiveUnwind"] = macos_send_unwind(
                            binary, address, len(body), isa, receive=True)
                if close_import is not None:
                    record[name]["closeImport"] = bind_macos_lazy_import(
                        binary, tools, environment, int(record[name]["address"], 16), body, *close_linked,
                        symbol=close_import["symbol"], segment_offset=0x30)
                if macos_send_imports:
                    record[name]["sendUnwind"] = macos_send_unwind(binary, int(record[name]["address"], 16), len(body), isa)
                    if isa == "arm64":
                        record[name]["macosSendImports"] = [
                            linked_clock_import(binary, "macos", tools, record[name], body, image, op, op,
                                                [*shell_calls, *[other for other in macos_send_imports if other != op]])
                            for op, image in zip(macos_send_imports, macos_send_thunks, strict=True)
                        ]
                    else:
                        record[name]["macosSendImports"] = [
                            linked_macos_x86_clock(binary, record[name], body, op, op) for op in macos_send_imports
                        ]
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
                record["environment"] = registry["environment_evidence"](record, environment)
            artifacts[target] = record
        checked.append({**claim, "proof": "equal", "theorem": registry["theorem_name"](claim), "artifacts": artifacts})
    bind_local_calls(checked, expected, registry)
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("registry", "modeled", "build"):
        parser.add_argument(field, type=Path)
    parser.add_argument("--modeled-data", type=Path)
    parser.add_argument("--imported-source", type=Path)
    parser.add_argument("--keccak-source", type=Path)
    parser.add_argument("--riscv-source", type=Path)
    parser.add_argument("--gcm-source", type=Path)
    parser.add_argument("--identity-supplier", type=Path)
    parser.add_argument("--signing-images", nargs=2, action="append", default=[])
    parser.add_argument("--encoder-source", nargs=3, action="append", metavar=("ISA", "SOURCE", "EXPORTS"),
                        default=[])
    parser.add_argument("--ctr-source", nargs=2, action="append", metavar=("ISA", "PATH"), default=[])
    registry = runpy.run_path(str(Path(__file__).with_name("check_equal.py")))
    parser.add_argument("--scope", choices=("all", *registry["EQUAL_SCOPES"]), default="all")
    args = parser.parse_args()
    claims = registry["scoped_claims"](json.loads(args.registry.read_text())["claims"], args.scope)
    with redirect_stdout(sys.stderr):
        records = verify(args.build, claims, args.modeled, args.modeled_data,
                         args.imported_source, args.keccak_source, args.riscv_source, args.gcm_source,
                         {isa: Path(path) for isa, path in args.ctr_source}, args.identity_supplier,
                         {isa: (Path(src), Path(exports)) for isa, src, exports in args.encoder_source},
                         {isa: Path(path) for isa, path in args.signing_images})
    print(json.dumps(records))
