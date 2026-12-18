"""Compare the pinned HKDF, HMAC and SHA-256 images to linked executables."""
from argparse import ArgumentParser
from hashlib import file_digest, sha256
from pathlib import Path
import re
from struct import unpack_from
from subprocess import check_output


def array(source):
    return re.search(r"#\[(.*?)\]", source, re.S)[1]


def decode(source, width):
    return b"".join(int(value, 16).to_bytes(width, "little")
                    for value in re.findall(r"0x([0-9a-f]+)", array(source)))


def namespace(source, name):
    return re.search(rf"namespace {name}\n(.*?)\nend {name}", source, re.S)[1]


def routine(source, name):
    match = re.search(rf"def {name} : Routine := ⟨(\d+),", source)
    if match is None:
        match = re.search(rf"def {name} : Crypto.HMACSHA256.Routine := ⟨(\d+),", source)
    return int(match[1]), decode(source[match.end():], 1)


def read_text(llvm, executable, section_name):
    listing = check_output([llvm / "llvm-objdump", "-s", "-j", section_name, executable],
                           text=True)
    rows = {}
    for line in listing.splitlines():
        row = re.match(r"^\s+([0-9a-f]+) ((?:[0-9a-f]{8} ){0,3}[0-9a-f]{2,8})(?:\s{2,}|\s$)", line)
        if row is not None:
            rows[int(row[1], 16)] = bytes.fromhex(row[2])
    first, last = min(rows), max(rows)
    return first, b"".join(rows[address] for address in range(first, last + 1, 16))


def linked_symbols(llvm, executable):
    listing = check_output([llvm / "llvm-nm", "-an", executable], text=True)
    return {symbol.lstrip("_"): int(address, 16) for address, symbol in re.findall(
        r"^([0-9a-f]+) [tT] (_?(?:crypto_[a-z0-9_]+|discv5_(?:derive_keys|copy)))$", listing, re.M)}



def executable_mappings(blob, os, isa):
    """Find the file-backed, readable executable mappings selected by the loader."""
    if os == "linux":
        if blob[:6] != b"\x7fELF\x02\x01":
            raise ValueError("expected a little-endian ELF64 image")
        machine = unpack_from("<H", blob, 18)[0]
        if machine != {"ARM64": 183, "RISCV64": 243, "X86_64": 62}[isa]:
            raise ValueError("ELF machine differs from the checked profile")
        table = unpack_from("<Q", blob, 32)[0]
        stride, count = unpack_from("<HH", blob, 54)
        for entry in range(table, table + stride * count, stride):
            kind, flags, offset, address, _, size = unpack_from("<II4Q", blob, entry)
            if kind == 1 and flags & 7 == 5:
                yield address, offset, size
    elif os == "windows":
        pe = unpack_from("<I", blob, 60)[0]
        if blob[:2] != b"MZ" or blob[pe:pe + 4] != b"PE\0\0":
            raise ValueError("expected a PE image")
        machine, count = unpack_from("<HH", blob, pe + 4)
        if machine != {"ARM64": 0xaa64, "X86_64": 0x8664}[isa]:
            raise ValueError("PE machine differs from the checked profile")
        optional = pe + 24
        if unpack_from("<H", blob, optional)[0] != 0x20b:
            raise ValueError("expected a PE32+ image")
        base = unpack_from("<Q", blob, optional + 24)[0]
        table = optional + unpack_from("<H", blob, pe + 20)[0]
        for entry in range(table, table + 40 * count, 40):
            virtual_size, address, raw_size, offset = unpack_from("<4I", blob, entry + 8)
            flags = unpack_from("<I", blob, entry + 36)[0]
            if flags & 0xe0000000 == 0x60000000:
                yield base + address, offset, min(virtual_size, raw_size)
    else:
        magic, cpu, _, _, count = unpack_from("<5I", blob)
        if magic != 0xfeedfacf or cpu != {"ARM64": 0x100000c, "X86_64": 0x1000007}[isa]:
            raise ValueError("Mach-O architecture differs from the checked profile")
        command = 32
        for _ in range(count):
            kind, length = unpack_from("<II", blob, command)
            if kind == 0x19:
                address, _, offset, size, _, protection = unpack_from("<4Q2I", blob, command + 24)
                if protection & 7 == 5:
                    yield address, offset, size
            command += length


def check_mapping(blob, mappings, address, expected):
    matches = [(offset + address - mapped) for mapped, offset, size in mappings
               if mapped <= address and address + len(expected) <= mapped + size]
    if len(matches) != 1:
        raise ValueError(f"no unique file-backed RX span at {address:#x}")
    if blob[matches[0]:matches[0] + len(expected)] != expected:
        raise ValueError(f"loader bytes differ at {address:#x}")


def a64_register_check(llvm, executable, modeled, symbols):
    """Verify the actual scalar A64 bodies do not refer to x18."""
    objdump = llvm / "llvm-objdump"
    for symbol, (_, image) in modeled.items():
        address = symbols[symbol]
        size = 151 * 4 if symbol == "crypto_sha256" else len(image)
        listing = check_output([objdump, "-d", f"--start-address={address}",
                                f"--stop-address={address + size}", executable], text=True)
        decoded = [line for line in listing.splitlines() if re.match(r"^\s*[0-9a-f]+:", line)]
        if len(decoded) != size // 4 or any(re.search(r"\b[wx]18\b|<unknown>", line) for line in decoded):
            raise ValueError(f"could not confirm platform-register preservation in {symbol}")


def check_caller_prefix(text_start, text, base, call, isa, listing):
    """Match the caller frame, all descriptor stores, and both setup calls."""
    prefixes = {
        "ARM64": (0xc0, (0x58, 0x8c), 4,
                  "72bc6827bda84886f907cf728f8ed0c8d50b30e4d8f8a05161ea680385e12887"),
        "RISCV64": (0x9c, (0x48, 0x70), 4,
                    "9ef07b5d10bd9f69895618d8487df6b8228b60270f61a638177d2eefa567f21a"),
        "X86_64": (0xc9, (0x45, 0x7b), 5,
                    "8b82473ada346f7b2b02384c0f4af02118a5b621261c44bc1fe1d8a0ea3d75f9"),
    }
    length, branches, width, expected = prefixes[isa]
    if call - base != length:
        raise ValueError("Extract call does not follow the checked descriptor setup")
    offset = base - text_start
    prefix = bytearray(text[offset:offset + length])
    for branch, symbol in zip(branches, ("crypto_secp256k1_ecdh", "discv5_copy")):
        address = base + branch
        if not re.search(rf"^\s*0*{address:x}:[^\n]+ <_?{symbol}>$", listing, re.M):
            raise ValueError(f"setup branch at {address:#x} does not resolve to {symbol}")
        prefix[branch:branch + width] = bytes(width)
    if sha256(prefix).hexdigest() != expected:
        raise ValueError("derive_keys frame or descriptor setup differs from the checked image")


def direct_extract_call(llvm, executable, text_start, text, symbols, isa, os):
    """Confirm the argument-address instructions and the linked branch target."""
    derive = "discv5_derive_keys"
    native_name = "_" + derive if os == "macos" else derive
    listing = check_output(
        [llvm / "llvm-objdump", "-d", f"--disassemble-symbols={native_name}", executable],
        text=True,
    )
    sites = re.findall(r"^\s*([0-9a-f]+):[^\n]+ <_?crypto_hkdf_extract>$", listing, re.M)
    if len(sites) != 1:
        raise ValueError(f"expected a unique direct Extract call in {derive}, found {len(sites)}")
    pc = int(sites[0], 16)
    offset = pc - text_start
    arguments = {
        "ARM64": bytes.fromhex("e0030191 e1030091 e2630291 e3e30491"),
        "RISCV64": bytes.fromhex("0819 8c18 3002 3413"),
        "X86_64": bytes.fromhex("488d7c2440 488d3424 488d942498000000 488d8c2438010000"),
    }[isa]
    if text[offset - len(arguments):offset] != arguments:
        raise ValueError(f"Extract argument preparation differs at {pc:#x}")
    word = int.from_bytes(text[offset:offset + 4], "little")
    if isa == "ARM64":
        if word >> 26 != 0b100101:
            raise ValueError(f"expected AArch64 BL at {pc:#x}")
        immediate, width, advance = (word & 0x3ffffff) << 2, 28, 0
    elif isa == "RISCV64":
        if word & 0xfff != 0x0ef:
            raise ValueError(f"expected RV64 JAL ra at {pc:#x}")
        immediate = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
        immediate |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
        width, advance = 21, 0
    else:
        if text[offset] != 0xe8:
            raise ValueError(f"expected x86-64 CALL rel32 at {pc:#x}")
        immediate, width, advance = int.from_bytes(text[offset + 1:offset + 5], "little"), 32, 5
    delta = immediate if immediate < 1 << (width - 1) else immediate - (1 << width)
    target = pc + advance + delta
    if target != symbols["crypto_hkdf_extract"]:
        raise ValueError(f"Extract branch at {pc:#x} binds {target:#x}")
    check_caller_prefix(text_start, text, symbols[derive], pc, isa, listing)
    return pc - symbols[derive]


def signed(value, bits):
    return value if value < 1 << (bits - 1) else value - (1 << bits)


def protocol_literal(text, before_call, isa):
    """Resolve the caller's link-time context-string address."""
    if isa == "ARM64":
        pc = before_call - 84
        word = int.from_bytes(text[pc:pc + 4], "little")
        if word & 0x9f00001f != 0x10000001:
            raise ValueError("expected ADR into x1 for the protocol label")
        return pc + signed(((word >> 5) & 0x7ffff) << 2 | (word >> 29) & 3, 21)
    if isa == "RISCV64":
        pc = before_call - 72
        hi = int.from_bytes(text[pc:pc + 4], "little")
        lo = int.from_bytes(text[pc + 4:pc + 8], "little")
        if hi & 0xfff != 0x597 or lo & 0xfffff != 0x58593:
            raise ValueError("expected AUIPC/ADDI into a1 for the protocol label")
        return pc + signed(hi & 0xfffff000, 32) + signed(lo >> 20, 12)
    pc = before_call - 128
    if text[pc:pc + 3] != bytes.fromhex("488d35"):
        raise ValueError("expected RIP-relative LEA into rsi for the protocol label")
    return pc + 7 + signed(int.from_bytes(text[pc + 3:pc + 7], "little"), 32)


def branch_target(text_start, text, pc, isa):
    offset = pc - text_start
    word = int.from_bytes(text[offset:offset + 4], "little")
    if isa == "ARM64":
        if word >> 26 != 0b100101:
            raise ValueError(f"expected AArch64 BL at {pc:#x}")
        return pc + signed((word & 0x3ffffff) << 2, 28)
    if isa == "RISCV64":
        if word & 0xfff != 0x0ef:
            raise ValueError(f"expected RV64 JAL ra at {pc:#x}")
        immediate = ((word >> 31) << 20) | (((word >> 12) & 255) << 12)
        immediate |= (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1)
        return pc + signed(immediate, 21)
    if text[offset] != 0xe8:
        raise ValueError(f"expected x86-64 CALL rel32 at {pc:#x}")
    return pc + 5 + signed(int.from_bytes(text[offset + 1:offset + 5], "little"), 32)


def check_info(text_start, text, symbols, pc, isa):
    offset = pc - text_start
    begin, header, first, second, after_label, between = {
        "ARM64": (112, "490b80d2 e9b700f9 110f80d2 f1af00f9 110380d2 f1b300f9 e0c30591",
                  76, 64, "420380d2", "e10316aa 020880d2"),
        "RISCV64": (100, "1303811c 9302a005 23385300 93088007 23301301 e148 23341301 8813",
                    62, 52, "6946", "d285 13060004"),
        "X86_64": (172, "48c78424680100005a000000 48c784245801000078000000 "
                        "48c784246001000018000000 488dbc2470010000",
                   116, 100, "ba1a000000", "4889c7 4c89ee ba40000000"),
    }[isa]
    checks = ((offset - begin, header), (offset - first - len(bytes.fromhex(after_label)), after_label),
              (offset - second - len(bytes.fromhex(between)), between))
    for start, expected in checks:
        data = bytes.fromhex(expected)
        if text[start:start + len(data)] != data:
            raise ValueError(f"info descriptor setup differs at {text_start + start:#x}")
    for back in (first, second):
        if branch_target(text_start, text, pc - back, isa) != symbols["discv5_copy"]:
            raise ValueError("protocol context copy resolves to an unexpected target")
    label = protocol_literal(text, offset, isa)
    if text[label:label + 26] != b"discovery v5 key agreement":
        raise ValueError("caller label differs from the reference")


def direct_expand_call(llvm, executable, text_start, text, symbols, isa, os):
    """Confirm the argument-address instructions and the linked branch target."""
    derive = "discv5_derive_keys"
    native_name = "_" + derive if os == "macos" else derive
    listing = check_output(
        [llvm / "llvm-objdump", "-d", f"--disassemble-symbols={native_name}", executable],
        text=True,
    )
    sites = re.findall(r"^\s*([0-9a-f]+):[^\n]+ <_?crypto_hkdf_expand>$", listing, re.M)
    if len(sites) != 1:
        raise ValueError(f"expected a unique direct Expand call in {derive}, found {len(sites)}")
    pc = int(sites[0], 16)
    offset = pc - text_start
    arguments = {
        "ARM64": bytes.fromhex(
            "090480d2 e9eb00f9 091c80d2 e9ef00f9 e9e30a91 3f0900f9 "
            "110780d2 310100f9 110380d2 310500f9 e0830491 e1630591 e2430791 e3630791 e4e30a91"),
        "RISCV64": bytes.fromhex(
            "93020002 23305124 9302000e 23345124 13038132 23380300 "
            "93088003 23301301 e148 23341301 080b ac03 9004 b404 3816"),
        "X86_64": bytes.fromhex(
            "48c78424d001000020000000 48c78424d8010000e0000000 "
            "488d8424b8020000 48c7401000000000 48c70038000000 48c7400818000000 "
            "488dbc2420010000 488db42458010000 488d9424d0010000 "
            "488d8c24d8010000 4c8d8424b8020000"),
    }[isa]
    if text[offset - len(arguments):offset] != arguments:
        raise ValueError(f"Expand argument preparation differs at {pc:#x}")
    check_info(text_start, text, symbols, pc, isa)
    target = branch_target(text_start, text, pc, isa)
    if target != symbols["crypto_hkdf_expand"]:
        raise ValueError(f"Expand branch at {pc:#x} binds {target:#x}")
    return pc - symbols[derive]


def modeled_caller(isa, layout):
    """Read the concrete instructions and offsets for the selected link layout."""
    models = Path(__file__).resolve().parents[2] / "Models"
    source = namespace((models / "Discv5DeriveKeysNativeImage.lean").read_text(),
                       f"Discv5.DeriveKeys.{isa}")

    def definition(name):
        match = re.search(rf"^def {name} : [^\n:=]+(?::=|$)(.*?)(?=\ndef |\Z)", source, re.M | re.S)
        if not match:
            raise ValueError(f"missing wrapper definition {name}")
        return match[1].strip()

    def selected(name):
        return re.search(rf"^ *\| \.{layout} => (.+)$", definition(name), re.M)[1]

    def numbers(literal):
        if not re.fullmatch(r"\[\s*0x[0-9a-f]+(?:,\s*0x[0-9a-f]+)*\s*]", literal):
            raise ValueError("expected a list of hexadecimal literals")
        return [int(x, 16) for x in literal[1:-1].split(",")]

    links = {name + "Link layout": selected(name + "Link") for name in ("ecdh", "extract", "expand")}
    body = re.search(r"def bytes \(layout : LinkLayout\) : List UInt8 :=(.*?)\n\ndef ", source, re.S)[1]
    wrapper = b"".join(bytes(numbers(links.get(x.strip(), x.strip()))) for x in body.split("++"))
    if len(wrapper) != int(definition("extent"), 0):
        raise ValueError("wrapper extent differs from the image")
    targets = {"crypto_secp256k1_ecdh": int(selected("ecdhOffset"), 0),
               "crypto_hkdf_extract": int(selected("extractOffset"), 0),
               "crypto_hkdf_expand": int(selected("expandOffset"), 0),
               "discv5_copy": int(definition("copyOffset"), 0)}
    copy = (models / "Discv5CopyImage.lean").read_text()
    copy_bytes = numbers(re.search(rf"def {isa.lower()} : [^=]+:=\s*(\[[^]]+])", copy)[1])
    copy_image = b"".join(x.to_bytes(4 if isa == "ARM64" else 1, "little") for x in copy_bytes)
    return wrapper, numbers(definition("callSites")), targets, int(definition("labelOffset"), 0), copy_image


def check_wrapper(blob, mappings, start, text, symbols, isa, os, name, extract, expand):
    layout = ("windows" if os == "windows" else os + "Node" if name == "node"
              else "linuxRunner" if isa == "RISCV64" else "unixRunner")
    code, sites, targets, label, copy = modeled_caller(isa, layout)
    base = symbols["discv5_derive_keys"]
    expected = ("crypto_secp256k1_ecdh", "discv5_copy", "crypto_hkdf_extract",
                "discv5_copy", "discv5_copy", "crypto_hkdf_expand")
    if len(sites) != len(expected) or sites[2] != extract or sites[-1] != expand:
        raise ValueError("inconsistent call locations")
    for site, callee in zip(sites, expected, strict=True):
        target = branch_target(start, text, base + site, isa)
        if target != symbols[callee] or target != base + targets[callee]:
            raise ValueError(f"unexpected {callee} link at {base + site:#x}")
    if start + protocol_literal(text, base - start + expand, isa) != base + label:
        raise ValueError("protocol literal address differs from the model")
    for address, image in ((base, code), (symbols["discv5_copy"], copy),
                           (base + label, b"discovery v5 key agreement")):
        offset = address - start
        if offset < 0 or text[offset:offset + len(image)] != image:
            raise ValueError(f"linked instructions or constants differ at {address:#x}")
        check_mapping(blob, mappings, address, image)
        if isa == "RISCV64" and address != base + label:
            pad = text[offset + len(image):offset + len(image) + 2]
            if len(pad) != 2:
                raise ValueError("missing RV64 fetch padding")
            check_mapping(blob, mappings, address, image + pad)
    return layout, sha256(code).hexdigest()


def expected_images(root, isa):
    hkdf = namespace((root / "HKDFSHA256Image.lean").read_text(), isa)
    hmac = namespace((root / "HMACSHA256Image.lean").read_text(), isa)
    sha_name = "X86" if isa == "X86_64" else isa
    sha = (root / f"{sha_name}SHA256Image.lean").read_text()
    sha_offset = int(re.search(r"sha256Offset : Int := (-?\d+)", hmac)[1])
    return {
        "crypto_hkdf_expand": routine(hkdf, "expand"),
        "crypto_hkdf_extract": routine(hkdf, "extract"),
        "crypto_hmac_sha256": routine(hmac, "entry"),
        "crypto_hmac_key": routine(hmac, "key"),
        "crypto_hmac_finish": routine(hmac, "finish"),
        "crypto_sha256": (sha_offset, decode(sha, 4 if isa == "ARM64" else 1)),
    }


def check_executable(llvm, executable, os, isa, name, modeled):
    start, text = read_text(llvm, executable, "__text" if os == "macos" else ".text")
    symbols = linked_symbols(llvm, executable)
    base = symbols["crypto_hmac_sha256"]
    blob = executable.read_bytes()
    mappings = tuple(executable_mappings(blob, os, isa))
    problems = []
    padding = []
    for symbol, (relative, code) in modeled.items():
        location = symbols[symbol]
        if location - base != relative:
            problems.append(f"{symbol}: expected offset {relative}, linked {location - base}")
        offset = location - start
        actual = text[offset:offset + len(code)]
        if actual != code:
            positions = ",".join(hex(i) for i, (a, b) in enumerate(zip(actual, code)) if a != b)
            problems.append(f"{symbol}: byte mismatch at {positions}")
        try:
            check_mapping(blob, mappings, location, code)
            if isa == "RISCV64" and symbol != "crypto_sha256":
                extra = text[offset + len(code):offset + len(code) + 4]
                if len(extra) != 4:
                    raise ValueError(f"truncated Sail fetch padding after {symbol}")
                check_mapping(blob, mappings, location, code + extra)
                padding.append(f"{symbol}={extra.hex()}")
        except ValueError as error:
            problems.append(str(error))
    try:
        if isa == "ARM64":
            a64_register_check(llvm, executable, modeled, symbols)
        call = direct_extract_call(llvm, executable, start, text, symbols, isa, os)
        expand = direct_expand_call(llvm, executable, start, text, symbols, isa, os)
        base = symbols["discv5_derive_keys"]
        width = 5 if isa == "X86_64" else 4
        if not 0 < call < expand or base < start or base + expand + width > start + len(text):
            raise ValueError("invalid derive_keys call range")
        layout, wrapper_digest = check_wrapper(blob, mappings, start, text, symbols, isa,
                                                 os, name, call, expand)
    except ValueError as error:
        problems.append(str(error))
    if problems:
        raise ValueError(f"{executable}: {problems}")
    check_mapping(blob, mappings, start, text)
    return symbols, (start, start + len(text)), layout, wrapper_digest, call, expand, padding


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--arch", choices=("arm64", "x86_64", "riscv64"))
    args = parser.parse_args()
    manifest = {}
    for line in args.manifest.read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        if name in manifest or not re.fullmatch("[a-f0-9]{64}", digest):
            raise ValueError(f"invalid artifact digest for {name}")
        manifest[name] = digest
    isas = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}
    targets = [("linux", "arm64"), ("linux", "riscv64"), ("linux", "x86_64"),
               ("macos", "arm64"), ("macos", "x86_64"),
               ("windows", "arm64"), ("windows", "x86_64")]
    failed = False
    for os, arch in targets:
        if args.arch and arch != args.arch:
            continue
        modeled = expected_images(args.models, isas[arch])
        for name in ("node", "runner"):
            executable = args.artifacts / f"{os}-{arch}" / (name + (".exe" if os == "windows" else ""))
            if sha256(executable.read_bytes()).hexdigest() != manifest[str(executable)]:
                raise ValueError(f"manifest mismatch for {executable}")
            try:
                _, _, layout, wrapper_digest, call, expand, padding = check_executable(
                    args.llvm, executable, os, isas[arch], name, modeled)
            except ValueError as error:
                print(error)
                failed = True
                continue
            with executable.open("rb") as binary:
                print(executable, file_digest(binary, "sha256").hexdigest(),
                      f"PASS {layout} wrapper={wrapper_digest} extract+{call:#x} expand+{expand:#x}", *padding)
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
