"""Compare modeled leaf images with the library archive and linked test binaries."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile


X86_REL32 = {"IMAGE_REL_AMD64_REL32", "X86_64_RELOC_BRANCH"}

TARGETS = {
    "arm64": ("linux", "windows", "macos"),
    "x86_64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
}
FORMATS = {
    "linux": {"arm64": "elf64-littleaarch64", "x86_64": "elf64-x86-64", "riscv64": "elf64-littleriscv"},
    "windows": {"arm64": "coff-arm64", "x86_64": "coff-x86-64"},
    "macos": {"arm64": "mach-o arm64", "x86_64": "mach-o 64-bit x86-64"},
}

# RISC-V branch immediates omit bit zero. Each pair maps one displacement bit
# to its position in the little-endian instruction encoding.
RISCV_BRANCHES = {
    "R_RISCV_BRANCH": (4, 13, [(12, 31), (11, 7)] +
                       [(bit, bit + 20) for bit in range(5, 11)] +
                       [(bit, bit + 7) for bit in range(1, 5)]),
    "R_RISCV_RVC_BRANCH": (2, 9, [(8, 12), (7, 6), (6, 5), (5, 2), (4, 11),
                                (3, 10), (2, 4), (1, 3)]),
    "R_RISCV_RVC_JUMP": (2, 12, [(11, 12), (10, 8), (9, 10), (8, 9), (7, 6),
                               (6, 7), (5, 2), (4, 11), (3, 5), (2, 4), (1, 3)]),
}


def read_images(path, require_all_isas=True, allow_platform_variants=False):
    images = {}
    for line in path.read_text().splitlines():
        isa, symbol, encoded = line.split(maxsplit=2)
        key = (isa, symbol)
        arch, separator, os_name = isa.partition(":")
        valid_target = arch in TARGETS and (not separator or (allow_platform_variants and os_name in TARGETS[arch]))
        if not valid_target or not re.fullmatch(r"discv5_[a-z0-9_]+", symbol) or key in images:
            raise ValueError(f"{path}: invalid image key {key}")
        images[key] = bytes(int(octet) for octet in encoded.split())
    if not images:
        raise ValueError(f"{path}: no modeled images")
    symbols = {symbol for _, symbol in images}
    if require_all_isas and images.keys() != {(isa, symbol) for isa in TARGETS for symbol in symbols}:
        raise ValueError(f"{path}: every leaf needs one image for each ISA")
    return images


def text_bytes(binary, section):
    output = subprocess.check_output(["llvm-objdump", "-s", f"--section={section}", binary], text=True)
    rows = re.findall(r"^\s*([0-9a-f]+) ([0-9a-f ]{35})(?:  |$)", output, re.M)
    if not rows:
        raise ValueError(f"{binary}: no {section} bytes")
    base = int(rows[0][0], 16)
    data = bytearray()
    for address, chunk in rows:
        if int(address, 16) != base + len(data):
            raise ValueError(f"{binary}: noncontiguous {section} bytes")
        data.extend(bytes.fromhex(chunk))
    return base, data


def symbol_address(symbols, symbol):
    matches = re.findall(rf"^([0-9a-f]+) [Tt] {re.escape(symbol)}$", symbols, re.M)
    if len(matches) != 1:
        raise ValueError(f"expected one text symbol named {symbol}")
    return int(matches[0], 16)


def text_relocations(obj, section):
    output = subprocess.check_output(["llvm-objdump", "-r", obj], text=True)
    tables = output.split(f"RELOCATION RECORDS FOR [{section}]:")
    if len(tables) == 1:
        return []
    if len(tables) != 2:
        raise ValueError(f"{obj}: repeated relocation table for {section}")
    table = tables[1].split("RELOCATION RECORDS FOR [")[0]
    relocations = []
    for row in table.splitlines():
        columns = row.split(maxsplit=2)
        if columns and columns[0] != "OFFSET":
            offset, kind, target = columns
            relocations.append((int(offset, 16), kind, target))
    return relocations


def signed(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def data_offset(isa, body, site):
    if isa == "arm64":
        encoding = body[site:site + 4]
        word = int.from_bytes(encoding, "little")
        if len(encoding) != 4 or word & 0x9F000000 != 0x10000000:
            raise ValueError(f"local data site {site:#x} is not an ARM64 ADR")
        immediate = (((word >> 5) & 0x7FFFF) << 2) | ((word >> 29) & 3)
        return site + signed(immediate, 21)
    if isa == "x86_64":
        encoding = body[site:site + 7]
        if (len(encoding) != 7 or encoding[0] & 0xF8 != 0x48 or encoding[1] != 0x8D or
            encoding[2] & 0xC7 != 5):
            raise ValueError(f"local data site {site:#x} is not an x86-64 RIP-relative LEA")
        return site + 7 + int.from_bytes(encoding[3:], "little", signed=True)
    if isa != "riscv64":
        raise ValueError(f"unsupported local data ISA {isa}")
    encoding = body[site:site + 8]
    high = int.from_bytes(encoding[:4], "little")
    low = int.from_bytes(encoding[4:], "little")
    reg = (high >> 7) & 31
    if (len(encoding) != 8 or high & 0x7F != 0x17 or low & 0x707F != 0x13 or
        reg == 0 or ((low >> 7) & 31) != reg or ((low >> 15) & 31) != reg):
        raise ValueError(f"local data site {site:#x} is not a RISC-V AUIPC/ADDI pair")
    return site + signed(high >> 12, 20) * 4096 + signed(low >> 20, 12)


def relocation_width(kind, target):
    if kind == "R_RISCV_ALIGN":
        return int(target.removeprefix("*ABS*+"), 16)
    if kind in {"ARM64_RELOC_BRANCH26", "IMAGE_REL_ARM64_BRANCH26",
                "ARM64_RELOC_GOT_LOAD_PAGE21", "ARM64_RELOC_GOT_LOAD_PAGEOFF12",
                "X86_64_RELOC_GOT", "R_AARCH64_CALL26", "R_X86_64_PLT32"} or kind in X86_REL32:
        return 4
    return RISCV_BRANCHES.get(kind, (16,))[0]


def bind_data_bytes(binary, os_name, base, text, caller, body, isa, bindings, archive_targets, relocations, archive):
    records = []
    for binding in bindings:
        name, site, expected = binding["name"], binding["site"], binding["bytes"]
        offset = data_offset(isa, body, site)
        if offset != binding["offset"] or (offset < len(body) and offset + len(expected) > 0):
            raise ValueError(f"{binary}: local data {name} has an unexpected or overlapping linked address")
        address = archive_targets.get(name, caller + offset)
        start = address - base
        if not 0 <= start <= len(text) - len(expected) or text[start:start + len(expected)] != expected:
            raise ValueError(f"{binary}: exact bytes for local data {name} differ at {address:#x}")
        if archive:
            if any(reloc_site < address + len(expected) and address < reloc_site + relocation_width(kind, target)
                   for reloc_site, kind, target in relocations):
                raise ValueError(f"{binary}: relocation may overwrite local data {name}")
        else:
            check_linked_mapping(binary, os_name, address, len(expected))
        records.append({"name": name, "site": site, "address": hex(address), "linkedOffset": offset,
                        "length": len(expected), "sha256": hashlib.sha256(expected).hexdigest()})
    return records


def relocate_x86_data(body, address, symbols, relocations, bindings, os_name):
    applied = []
    consumed = set()
    for binding in bindings:
        site = binding["site"]
        operand = site + 3
        records = [record for record in relocations if record[0] == address + operand]
        if not records:
            continue
        if len(records) != 1 or records[0][1] != "X86_64_RELOC_SIGNED" or os_name != "macos":
            raise ValueError(f"unsupported x86-64 local data relocation at {address + operand:#x}")
        _, kind, symbol = records[0]
        addend = data_offset("x86_64", body, site) - site - 7
        destination = symbol_address(symbols, symbol) + addend
        displacement = destination - address - site - 7
        if destination != address + binding["offset"] or not -(1 << 31) <= displacement < 1 << 31:
            raise ValueError(f"x86-64 local data relocation does not agree with the reviewed address at {site:#x}")
        body[operand:operand + 4] = displacement.to_bytes(4, "little", signed=True)
        applied.append({"offset": operand, "type": kind, "targetSymbol": symbol,
                        "targetAddress": hex(destination)})
        consumed.add(records[0])
    return applied, [record for record in relocations if record not in consumed]


def relocate_riscv_data(source, normalized, address, symbols, relocations, calls, bindings):
    applied = []
    consumed = set()
    targets = {}
    for binding in bindings:
        name, offset = binding["name"], binding["site"]
        raw_offset = offset + 4 * sum(call < offset for call in calls)
        site = address + raw_offset
        high = [record for record in relocations if record[:2] == (site, "R_RISCV_PCREL_HI20")]
        low = [record for record in relocations if record[:2] == (site + 4, "R_RISCV_PCREL_LO12_I")]
        relax = [(location, "R_RISCV_RELAX", "*ABS*") for location in (site, site + 4)]
        if (len(high) != 1 or len(low) != 1 or symbol_address(symbols, low[0][2]) != site or
            any(relocations.count(record) != 1 for record in relax)):
            raise ValueError(f"RISC-V local data {name} lacks an unambiguous PC-relative relocation pair")
        if data_offset("riscv64", source, raw_offset) != raw_offset:
            raise ValueError(f"RISC-V local data {name} has nonzero archive relocation operands")
        first = int.from_bytes(source[raw_offset:raw_offset + 4], "little")
        second = int.from_bytes(source[raw_offset + 4:raw_offset + 8], "little")
        displacement = binding["offset"] - offset
        upper = (displacement + 2048) >> 12
        lower = displacement - (upper << 12)
        if not -(1 << 19) <= upper < 1 << 19:
            raise ValueError(f"RISC-V local data {name} displacement exceeds AUIPC/ADDI reach")
        first = (first & 0xFFF) | ((upper & 0xFFFFF) << 12)
        second = (second & 0xFFFFF) | ((lower & 0xFFF) << 20)
        normalized[offset:offset + 8] = first.to_bytes(4, "little") + second.to_bytes(4, "little")
        target = high[0][2]
        expression = re.fullmatch(r"([^+\s-]+)([+-]0x[0-9a-f]+)?", target)
        if expression is None:
            raise ValueError(f"RISC-V local data {name} has an invalid relocation target {target!r}")
        symbol, addend = expression.groups()
        destination = symbol_address(symbols, symbol) + (int(addend, 16) if addend else 0)
        targets[name] = destination
        applied.append({"offset": offset, "archiveOffset": raw_offset, "type": "R_RISCV_PCREL_HI20+LO12_I",
                        "targetSymbol": target, "targetAddress": hex(destination)})
        consumed.update((*high, *low, *relax))
    return applied, consumed, targets


def relocate_text(body, address, isa, symbols, relocations, calls, translate=None, *, elf=False):
    applied = []
    for site, kind, target in relocations:
        width = relocation_width(kind, target)
        if site >= address + len(body) or site + width <= address:
            continue
        # Global core entries must resolve to the registered symbol in
        # this member. Intel RELA counts from the operand following E8.
        if kind in {"R_AARCH64_CALL26", "R_X86_64_PLT32"}:
            intel = kind == "R_X86_64_PLT32"
            callee = calls.get(site - address - int(intel))
            if (not elf or isa != ("x86_64" if intel else "arm64")
                or callee not in {"discv5_enr_decode", "discv5_packet_encode", "discv5_message_decrypt",
                                  "discv5_id_verify", "discv5_derive_keys"}
                or target != callee + ("-0x4" if intel else "")
                or relocations.count((site, kind, target)) != 1):
                raise ValueError(f"unexpected ELF direct call at {site:#x} to {target}")
            target = callee
        if isa == "arm64" and kind in {"IMAGE_REL_ARM64_BRANCH26", "R_AARCH64_CALL26"}:
            index = site - address
            if (calls.get(index) != target or index < 0 or index + 4 > len(body)
                or int.from_bytes(body[index:index + 4], "little") != 0x94000000):
                raise ValueError(f"unexpected ARM64 BL relocation at {site:#x} to {target}")
            destination = symbol_address(symbols, target)
            displacement = destination - site
            if displacement % 4 or not -(1 << 27) <= displacement < 1 << 27:
                raise ValueError(f"invalid ARM64 BL displacement at {site:#x} to {target}")
            word = 0x94000000 | ((displacement // 4) & 0x03FFFFFF)
            body[index:index + 4] = word.to_bytes(4, "little")
            applied.append({"offset": index, "type": kind, "targetSymbol": target})
            continue
        if isa == "x86_64" and (kind in X86_REL32 or kind == "R_X86_64_PLT32"):
            # These PC-relative relocations start at the operand after E8.
            index = site - address
            if (index < 1 or index + 4 > len(body) or calls.get(index - 1) != target
                or body[index - 1:index + 4] != bytes.fromhex("e8 00 00 00 00")):
                raise ValueError(f"unexpected x86-64 CALL relocation at {site:#x} to {target}")
            destination = symbol_address(symbols, target)
            displacement = destination - (site + 4)
            if not -(1 << 31) <= displacement < 1 << 31:
                raise ValueError(f"invalid x86-64 CALL displacement at {site:#x} to {target}")
            body[index:index + 4] = displacement.to_bytes(4, "little", signed=True)
            applied.append({"offset": index, "type": kind, "targetSymbol": target})
            continue
        if isa != "riscv64" or kind not in RISCV_BRANCHES:
            raise ValueError(f"unexpected {kind} relocation touching the verified code at {site:#x}")
        width, bits, positions = RISCV_BRANCHES[kind]
        index = site - address
        destination = symbol_address(symbols, target)
        if translate is not None:
            destination = translate(destination)
        displacement = destination - site
        if (index < 0 or index + width > len(body) or
            not address <= destination < address + len(body) or displacement % 2 or
            not -(1 << (bits - 1)) <= displacement < 1 << (bits - 1)):
            raise ValueError(f"invalid local branch relocation at {site:#x} to {target}")
        word = int.from_bytes(body[index:index + width], "little")
        for source, dest in positions:
            word = (word & ~(1 << dest)) | (((displacement >> source) & 1) << dest)
        body[index:index + width] = word.to_bytes(width, "little")
        applied.append({"offset": index, "type": kind, "targetOffset": destination - address})
    return applied


def normalize_riscv_calls(binary, text, base, address, expected, symbols, relocations, calls, bindings,
                          *, external=()):
    """Validate supported AUIPC/JALR link relaxations before comparing archive bytes."""
    source_size = len(expected) + 4 * len(calls)
    offset = address - base
    source = text[offset:offset + source_size]
    if len(source) != source_size:
        raise ValueError(f"{binary}: relaxed caller exceeds the archive text section")
    unwind = subprocess.check_output(["llvm-objdump", "--dwarf=frames", binary], text=True)
    extent = (address, address + source_size)
    ranges = [(int(start, 16), int(end, 16))
              for start, end in re.findall(r"FDE cie=\S+ pc=([0-9a-f]+)\.\.\.([0-9a-f]+)", unwind)]
    if ranges.count(extent) != 1:
        raise ValueError(f"{binary}: archive extent does not match the modeled direct-call relaxations")

    locations = []
    retained = []
    consumed = set()
    normalized = bytearray()
    copied = 0
    for index, (linked_offset, target) in enumerate(sorted(calls.items())):
        raw_offset = linked_offset + 4 * index
        site = address + raw_offset
        pair = source[raw_offset:raw_offset + 8]
        jal = expected[linked_offset:linked_offset + 4]
        if (raw_offset < copied or pair != bytes.fromhex("97 00 00 00 e7 80 00 00") or
            len(jal) != 4 or int.from_bytes(jal, "little") & 0xFFF != 0x0EF):
            raise ValueError(f"{binary}: unsupported RISC-V direct-call relaxation at {site:#x}")
        link = (site, "R_RISCV_CALL_PLT", target)
        relax = (site, "R_RISCV_RELAX", "*ABS*")
        if relocations.count(link) != 1 or relocations.count(relax) != 1:
            raise ValueError(f"{binary}: missing or ambiguous RISC-V relocation pair at {site:#x}")
        consumed.update((link, relax))
        locations.append(site)
        normalized.extend(source[copied:raw_offset])
        normalized.extend(jal)
        copied = raw_offset + 8
        retained.append({"offset": linked_offset, "archiveOffset": raw_offset,
                         "type": "R_RISCV_CALL_PLT+R_RISCV_RELAX", "targetSymbol": target,
                         "targetAddress": None if target in external else hex(symbol_address(symbols, target))})
    normalized.extend(source[copied:])
    data_relocs, data_consumed, data_targets = relocate_riscv_data(
        source, normalized, address, symbols, relocations, calls, bindings)
    retained.extend(data_relocs)
    consumed.update(data_consumed)

    def translate(pc):
        if any(site + 4 <= pc < site + 8 for site in locations):
            raise ValueError(f"{binary}: relocation addresses bytes removed by relaxation")
        return pc - 4 * sum(site + 8 <= pc for site in locations)

    remaining = [(translate(site), kind, target) for site, kind, target in relocations
                 if address - 15 <= site < address + source_size and (site, kind, target) not in consumed]
    retained.extend(relocate_text(normalized, address, "riscv64", symbols, remaining, calls, translate))
    return normalized, retained, data_targets


def check_x86_calls(binary, start, body, bindings, syscall=None, import_call=None, import_got=False,
                    additional_syscalls=(), extra_got_calls=(), additional_imports=(), tail_jump=None):
    """Confirm instruction boundaries, direct calls and the approved Linux syscall."""
    end = start + len(body)
    disassembly = subprocess.check_output(
        ["llvm-objdump", "-d", f"--start-address={start:#x}", f"--stop-address={end:#x}", binary],
        text=True)
    next_ip = start
    calls = set()
    got_calls = set(extra_got_calls)
    if import_got and import_call is not None:
        got_calls.add(import_call)
    syscalls = set()
    for address, encoding, mnemonic, operands in re.findall(
        r"^\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)[ \t]+(\S+)[ \t]*([^\n]*)$", disassembly, re.M
    ):
        ip = int(address, 16)
        encoded = bytes.fromhex(encoding)
        offset = ip - start
        if ip != next_ip or not encoded or body[offset:offset + len(encoded)] != encoded:
            raise ValueError(f"{binary}: incomplete x86-64 instruction coverage at {ip:#x}")
        next_ip += len(encoded)
        if mnemonic.startswith("call"):
            if not (len(encoded) == 5 and encoded[0] == 0xE8) and not (offset in got_calls and len(encoded) == 6 and encoded[:2] == b"\xff\x15"):
                raise ValueError(f"{binary}: indirect or unsupported x86-64 CALL at {ip:#x}")
            calls.add(offset)
        elif mnemonic.startswith("j") or mnemonic.startswith("loop"):
            match = re.match(r"0x([0-9a-f]+)\b", operands)
            if tail_jump is not None and offset == tail_jump[0]:
                if not (match and mnemonic in ("jmp", "jmpq") and encoded[:1] == b"\xe9"
                        and len(encoded) == 5 and int(match[1], 16) == tail_jump[1] and next_ip == end):
                    raise ValueError(f"{binary}: wrong cleanup tail jump")
                tail_jump = None
            elif not match or not start <= int(match[1], 16) < end:
                raise ValueError(f"{binary}: unsupported x86-64 branch at {ip:#x}")
        elif mnemonic in {"syscall", "sysenter", "int", "int3", "into"}:
            if mnemonic != "syscall" or encoded != b"\x0f\x05":
                raise ValueError(f"{binary}: unsupported x86-64 system transfer at {ip:#x}")
            syscalls.add(offset)
    expected_calls = set(bindings) | got_calls | set(additional_imports)
    if import_call is not None:
        expected_calls.add(import_call)
    if next_ip != end or calls != expected_calls or tail_jump is not None:
        raise ValueError(f"{binary}: x86-64 decode or call offsets differ from the reviewed range")
    expected_syscalls = set(additional_syscalls)
    if syscall is not None:
        expected_syscalls.add(syscall)
    if syscalls != expected_syscalls:
        raise ValueError(f"{binary}: x86-64 syscall sites differ from the reviewed range")


def check_linked_mapping(binary, os_name, address, size):
    """Require a read/execute mapping and exclude loader fixups in the body."""
    if os_name == "linux":
        headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
        segments = re.findall(r"^\s*LOAD off\s+0x[0-9a-f]+ vaddr 0x([0-9a-f]+).*\n"
                              r"\s*filesz 0x([0-9a-f]+) memsz 0x[0-9a-f]+ flags r-x$", headers, re.M)
        if sum(int(base, 16) <= address and address + size <= int(base, 16) + int(length, 16)
               for base, length in segments) != 1:
            raise ValueError(f"{binary}: code is outside a file-backed executable LOAD segment")
        if re.search(r"^\s*TEXTREL\b", headers, re.M):
            raise ValueError(f"{binary}: ELF text relocations require separate validation")
        fixups = subprocess.check_output(
            ["llvm-readobj", "--relocations", "--dyn-relocations", "--expand-relocs", binary], text=True)
        locations = re.findall(r"Offset: 0x([0-9a-fA-F]+)", fixups)
        locations += re.findall(r"^\s*0x([0-9a-fA-F]+)\s+R_", fixups, re.M)
        bases = [int(location, 16) for location in locations]
    elif os_name == "windows":
        headers = subprocess.check_output(["llvm-objdump", "-p", binary], text=True)
        preferred, = re.findall(r"^ImageBase\s+([0-9a-f]+)$", headers, re.M)
        image_base = int(preferred, 16)
        info = subprocess.check_output(["llvm-readobj", "--sections", "--coff-basereloc", binary], text=True)
        section, = (record for record in re.findall(r"  Section \{(.*?)\n  \}", info, re.S)
                    if re.search(r"^\s*Name: \.text ", record, re.M))
        if ("IMAGE_SCN_MEM_EXECUTE" not in section or "IMAGE_SCN_MEM_READ" not in section
            or "IMAGE_SCN_MEM_WRITE" in section):
            raise ValueError(f"{binary}: .text requires read and execute permissions")
        locations = re.findall(r"^\s*Address: 0x([0-9a-fA-F]+)", info, re.M)
        bases = [image_base + int(value, 16) for value in locations]
    else:
        headers = subprocess.check_output(["llvm-objdump", "--macho", "--private-headers", binary], text=True)
        (start, length), = re.findall(r"segname __TEXT\s+vmaddr (0x[0-9a-f]+).*?filesize (\d+)"
                                      r"\s+maxprot r-x\s+initprot r-x", headers, re.S)
        if not int(start, 16) <= address < address + size <= int(start, 16) + int(length):
            raise ValueError(f"{binary}: code is outside the file-backed executable __TEXT segment")
        if "LC_DYLD_CHAINED_FIXUPS" in headers:
            raise ValueError(f"{binary}: chained fixups require separate validation")
        fixups = subprocess.check_output(
            ["llvm-objdump", "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind", binary], text=True)
        bases = [int(value, 16) for value in re.findall(r"^__\S+\s+__\S+\s+(0x[0-9a-fA-F]+)", fixups, re.M)]
    # Reject fixups starting close enough to overwrite any byte of the range.
    if any(address - 15 <= base < address + size for base in bases):
        raise ValueError(f"{binary}: load fixup can modify the verified code")


def check_image(binary, os_name, isa, images, archive=None, verify_loader=False,
                executable_extent=None, entry_alignment=1, call_bindings=None, data_bindings=None, verify_leaf=False,
                system_clock_import=None, x86_syscall=None, x86_import_call=None, x86_import_got=False,
                arm64_pe_imports=(), x86_additional_syscalls=(), arm64_macho_imports=(),
                x86_macho_imports=(), x86_pe_imports=(), x86_additional_imports=(),
                raw_macho_relocations=()):
    section = "__text" if os_name == "macos" else ".text"
    if verify_loader:
        sections = subprocess.check_output(["llvm-objdump", "-h", binary], text=True)
        if sections.count(f"file format {FORMATS[os_name][isa]}\n") != 1:
            raise ValueError(f"{binary}: unexpected executable format")
        (size, vma), = re.findall(rf"^\s*\d+ {re.escape(section)}\s+([0-9a-f]+) ([0-9a-f]+) TEXT$",
                                 sections, re.M)
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    base, data = text_bytes(binary, section)
    relocations = text_relocations(binary, section) if archive else []
    artifact = archive or binary
    digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
    checked = {}
    for symbol, expected in images.items():
        address = symbol_address(symbols, symbol)
        offset = address - base
        if not expected or not 0 <= offset <= len(data) - len(expected):
            raise ValueError(f"{artifact}: modeled range at {symbol} falls outside {section}")
        actual = data[offset:offset + len(expected)]
        calls = (call_bindings or {}).get(symbol, {})
        bindings = (data_bindings or {}).get(symbol, [])
        clock_relocation = None
        import_relocations = []
        archive_targets = {}
        if archive and isa == "riscv64" and (calls or bindings):
            actual, applied, archive_targets = normalize_riscv_calls(
                binary, data, base, address, expected, symbols, relocations, calls, bindings)
        else:
            remaining = relocations
            applied = []
            if raw_macho_relocations:
                if not archive or os_name != "macos" or calls or bindings:
                    raise ValueError(f"{binary}: raw Mach-O records require an unrelocated archive image")
                expected_relocs = sorted(r for r in raw_macho_relocations if address <= r[0] < address + len(expected))
                observed = sorted(r for r in remaining if address <= r[0] < address + len(expected))
                if not expected_relocs or observed != expected_relocs:
                    raise ValueError(f"{binary}: unexpected relocations for {symbol}")
                remaining = [r for r in remaining if r not in observed]
            if system_clock_import is not None:
                if not archive or isa not in {"arm64", "x86_64"}:
                    raise ValueError(f"{artifact}: unsupported archived clock import")
                site = system_clock_import["offset"]
                got = system_clock_import["type"] == "X86_64_RELOC_GOT"
                relocation_site = site if isa == "arm64" else site + (2 if got else 1)
                binding = (address + relocation_site, system_clock_import["type"], system_clock_import["symbol"] + ("@GOTPCREL" if got else ""))
                undefined = subprocess.check_output(
                    ["llvm-nm", "--undefined-only", "--format=just-symbols", binary], text=True).splitlines()
                unlinked = b"\x00\x00\x00\x94" if isa == "arm64" else (b"\xff\x15\x00\x00\x00\x00" if got else b"\xe8\x00\x00\x00\x00")
                if (relocations.count(binding) != 1 or actual[site:site + len(unlinked)] != unlinked or
                    undefined.count(system_clock_import["symbol"]) != 1):
                    raise ValueError(f"{artifact}: missing the reviewed clock import relocation")
                remaining = [reloc for reloc in relocations if reloc != binding]
                actual[relocation_site:relocation_site + 4] = expected[relocation_site:relocation_site + 4]
                clock_relocation = {"instruction": hex(address + site), "relocation": hex(binding[0]),
                                    "type": binding[1], "symbol": binding[2]}
            if x86_macho_imports and archive:
                if os_name != "macos" or isa != "x86_64":
                    raise ValueError(f"{artifact}: unexpected Mach-O GOT call")
                undefined = subprocess.check_output(
                    ["llvm-nm", "--undefined-only", "--format=just-symbols", binary], text=True).splitlines()
                for spec in x86_macho_imports:
                    site = spec["offset"]
                    import_symbol = spec["symbol"]
                    binding = (address + site + 2, "X86_64_RELOC_GOT", import_symbol + "@GOTPCREL")
                    if (remaining.count(binding) != 1 or actual[site:site + 6] != bytes.fromhex("ff1500000000")
                            or undefined.count(import_symbol) != 1):
                        raise ValueError(f"{artifact}: missing the reviewed GOT call at {site:#x} to {import_symbol}")
                    remaining = [reloc for reloc in remaining if reloc != binding]
                    actual[site + 2:site + 6] = expected[site + 2:site + 6]
                    import_relocations.append({"instruction": hex(address + site), "type": binding[1], "symbol": import_symbol})
            if arm64_pe_imports or arm64_macho_imports or x86_pe_imports:
                import_os = "windows" if arm64_pe_imports or x86_pe_imports else "macos"
                import_isa = "x86_64" if x86_pe_imports else "arm64"
                if not archive or os_name != import_os or isa != import_isa or sum(
                    bool(group) for group in (arm64_pe_imports, arm64_macho_imports, x86_pe_imports)
                ) != 1:
                    raise ValueError(f"{artifact}: import relocations require the reviewed archive format")
                undefined = subprocess.check_output(
                    ["llvm-nm", "--undefined-only", "--format=just-symbols", binary], text=True).splitlines()
                for spec in arm64_pe_imports or arm64_macho_imports or x86_pe_imports:
                    site = spec["offset"]
                    reloc_site = site + (1 if x86_pe_imports else 0)
                    binding = (address + reloc_site, spec["type"], spec["symbol"])
                    encoding = b"\xe8\x00\x00\x00\x00" if x86_pe_imports else b"\x00\x00\x00\x94"
                    if (remaining.count(binding) != 1 or actual[site:site + len(encoding)] != encoding
                        or undefined.count(spec["symbol"]) != 1):
                        raise ValueError(f"{artifact}: missing the reviewed import relocation at {site:#x} to {spec['symbol']}")
                    remaining = [reloc for reloc in remaining if reloc != binding]
                    actual[reloc_site:reloc_site + 4] = expected[reloc_site:reloc_site + 4]
                    entry = {"instruction": hex(address + site), "type": binding[1], "symbol": binding[2]}
                    if x86_pe_imports:
                        entry["relocation"] = hex(binding[0])
                    import_relocations.append(entry)
            if archive and isa == "x86_64" and bindings:
                applied, remaining = relocate_x86_data(actual, address, symbols, relocations, bindings, os_name)
            applied.extend(relocate_text(actual, address, isa, symbols, remaining, calls,
                                         elf=bool(archive) and os_name == "linux"))
        if actual != expected:
            raise ValueError(f"{artifact}: bytes at {symbol} differ from the modeled image")
        if isa == "x86_64" and (calls or verify_leaf) and not archive:
            check_x86_calls(binary, address, actual, calls, x86_syscall, x86_import_call, x86_import_got,
                            x86_additional_syscalls, [spec["offset"] for spec in x86_macho_imports], x86_additional_imports)
        record = {"sha256": digest, "address": hex(address), "offset": offset,
                  "length": len(expected), "localRelocations": applied}
        if clock_relocation is not None:
            record["clockImportRelocation"] = clock_relocation
        if import_relocations:
            record["peImportRelocations" if arm64_pe_imports or x86_pe_imports else "machoImportRelocations"] = import_relocations
        if bindings:
            record["localData"] = bind_data_bytes(binary, os_name, base, data, address, actual, isa, bindings,
                                                  archive_targets, relocations, archive)
        if verify_loader:
            extent = len(expected) if executable_extent is None else executable_extent
            if (extent < len(expected) or base != int(vma, 16) or
                offset + extent > min(int(size, 16), len(data))):
                raise ValueError(f"{artifact}: verified image is outside its text section")
            if not archive:
                if address % entry_alignment:
                    raise ValueError(f"{artifact}: {symbol} does not meet the required entry alignment")
                check_linked_mapping(binary, os_name, address, extent)
                record["entryAlignment"] = entry_alignment
                record["executableExtent"] = extent
        checked[symbol] = record
        print(f"IMAGE PASS {os_name}/{isa}/{artifact.name} {symbol} {address:#x} sha256={digest}")
    return checked


def check_archive(archive, os_name, isa, images, verify_loader=False, call_bindings=None, data_bindings=None,
                  member="discv5.o", system_clock_import=None, arm64_pe_imports=(), arm64_macho_imports=(),
                  x86_macho_imports=(), x86_pe_imports=()):
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    if members.count(member) != 1:
        raise ValueError(f"{archive}: expected one {member} member")
    with tempfile.TemporaryDirectory(prefix="discv5-image-") as directory:
        obj = Path(directory) / member
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, member]))
        return check_image(obj, os_name, isa, images, archive=archive, verify_loader=verify_loader,
                           call_bindings=call_bindings, data_bindings=data_bindings,
                           system_clock_import=system_clock_import, arm64_pe_imports=arm64_pe_imports,
                           arm64_macho_imports=arm64_macho_imports, x86_macho_imports=x86_macho_imports,
                           x86_pe_imports=x86_pe_imports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    all_images = read_images(args.images)
    for isa, os_names in TARGETS.items():
        images = {symbol: data for (target_isa, symbol), data in all_images.items() if target_isa == isa}
        for os_name in os_names:
            target = args.build / f"{os_name}-{isa}"
            check_archive(target / "libasm-discv5.a", os_name, isa, images)
            for name in ("runner", "node"):
                binary = name + ".exe" if os_name == "windows" else name
                check_image(target / binary, os_name, isa, images)


if __name__ == "__main__":
    main()
