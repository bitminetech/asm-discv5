"""Bind the ARM64 message opener, Copy and transitive AES-GCM OPEN images."""

from contextlib import contextmanager
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


ABI = "aapcs64"
CRYPTO_PROOF = "0e78dcddb1b557574bd8c871eae3ee90ba2c0b91"
CRYPTO_NATIVE = "6df4597fa0c3584d5eef4f89cbc647797316853d"
OPENER = "discv5_message_decrypt"
COPY = "discv5_copy"
GCM = "crypto_aes128_gcm_ad"
COPY_CALL = {"function": COPY, "offset": 128}
GCM_ARM64 = {
    "repository": "asm-crypto",
    "revision": CRYPTO_PROOF,
    "module": "Proofs.AES128GCMAD.ARMEqual",
    "theorem": "Crypto.AES128GCMAD.ARM64.aes128_gcm_ad.equal",
    "requirements": "Crypto.AES128GCMAD.ARM64.aes128_gcm_ad.requirements",
    "symbol": GCM,
    "abi": ABI,
    "offset": 152,
}
BRANCH = bytes.fromhex("00000094")
SITES = ((128, COPY), (152, GCM))
RELOCATIONS = {
    "linux": "R_AARCH64_CALL26",
    "windows": "IMAGE_REL_ARM64_BRANCH26",
    "macos": "ARM64_RELOC_BRANCH26",
}


def command(*argv, text=False):
    return subprocess.check_output(argv, text=text)


def demand(valid, detail):
    if not valid:
        raise ValueError(detail)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def repository_revision(root):
    return command("git", "-C", root, "rev-parse", "HEAD", text=True).strip()


def check_crypto_source(source):
    demand(repository_revision(source) == CRYPTO_PROOF, f"{source}: incorrect crypto proof pin")
    demand(not command("git", "-C", source, "status", "--porcelain", "--untracked-files=all"),
           f"{source}: crypto proof checkout must be clean")
    assembly = "asm/core/arm64/aes.s"
    demand(command("git", "-C", source, "show", f"{CRYPTO_PROOF}:{assembly}") ==
           command("git", "-C", source, "show", f"{CRYPTO_NATIVE}:{assembly}"),
           "pinned production and proof AES assembly differ")


def ranges_from_models(source, ctr):
    def region(filename):
        model = (source / "lean/Models" / filename).read_text()
        match = re.search(r"^namespace ARM64\n(.*?)^end ARM64$", model, re.M | re.S)
        demand(match, f"{filename}: missing ARM64 definitions")
        return match[1]

    def integer(name, source_text):
        raw, = re.findall(rf"^def {name} : Nat := (0x[0-9a-f]+|[0-9]+)$", source_text, re.M)
        return int(raw, 0)

    def octets(definition):
        return bytes(int(byte, 16) for byte in re.findall(r"0x([0-9a-f]{2})\b", definition))

    contents = (source / "lean/Models/AES128CTRImage.lean").read_text()
    instructions = ctr["recorded_instructions"](contents)
    ctr_region = region("AES128CTRImage.lean")
    aes = {
        key: (integer(f"{key}Offset", ctr_region), b"".join(instructions["arm64", key]))
        for key in ctr["ROUTINES"]
    }
    literal, = re.findall(r"^def literals : Array UInt8 := (#\[.*?\])$", ctr_region, re.M | re.S)
    aes["literals"] = integer("literalsOffset", ctr_region), octets(literal)
    open_region = region("AES128GCMADImage.lean")
    definitions, = re.findall(r"^def instructions : List \(Array UInt8\) := \[\n(.*?)\n\]$", open_region, re.M | re.S)
    offsets = {name: integer(f"{name}Offset", open_region) for name in ("expand", "encrypt", "ctr", "ghash")}
    sites, = re.findall(r"^def callSites : List Nat := \[([0-9, ]+)\]$", open_region, re.M)
    return aes, octets(definitions), offsets, [int(site) for site in sites.split(",")]


def defined(path, symbol):
    matches = [
        (int(row[0], 16), row[2])
        for line in command("llvm-nm", "-an", path, text=True).splitlines()
        if len(row := line.split()) == 3 and row[2].removeprefix("_") == symbol and row[1] in ("T", "t")
    ]
    demand(len(matches) == 1, f"{path}: missing or ambiguous {symbol}")
    return matches[0]


def direct_branch(code, at, base):
    word = int.from_bytes(code[at:at + 4], "little")
    demand(word >> 26 == 37, f"{base + at:#x}: expected BL")
    immediate = word & ((1 << 26) - 1)
    delta = 4 * (immediate - (1 << 26) if immediate & (1 << 25) else immediate)
    return base + at + delta


def extract_member(archive, member, directory, scratch):
    members = command("llvm-ar", "t", archive, text=True).splitlines()
    demand(members.count(member) == 1, f"{archive}: missing or duplicate {member}")
    data = command("llvm-ar", "p", archive, member)
    demand(data == (directory / member).read_bytes(), f"{archive}: loose {member} differs")
    path = scratch / member
    path.write_bytes(data)
    return path


@contextmanager
def crypto_checkers(source):
    """Resolve sibling checker imports only from the exact crypto checkout."""
    directory = source / "tests/runner"
    names = {path.stem for path in directory.glob("*.py")}
    previous = {name: sys.modules.pop(name) for name in names if name in sys.modules}
    original_path = sys.path[:]
    sys.path.insert(0, str(directory))
    try:
        yield
    finally:
        sys.path[:] = original_path
        for name in names:
            sys.modules.pop(name, None)
        sys.modules.update(previous)


def verify(build, wrapper, copy_image, tools, crypto_source):
    check_crypto_source(crypto_source)
    with crypto_checkers(crypto_source):
        return _verify(build, wrapper, copy_image, tools, crypto_source)


def _verify(build, wrapper, copy_image, tools, crypto_source):
    demand(len(wrapper) == 200 and len(copy_image) == 48, "unexpected wrapper or Copy extent")
    demand(all(wrapper[site:site + 4] == BRANCH for site, _ in SITES), "missing canonical call holes")
    upstream = crypto_source / "tests/runner"
    gcm = runpy.run_path(str(upstream / "check_aes128_gcm_ae_linked_images.py"))
    ctr = runpy.run_path(str(upstream / "check_aes128_ctr_linked_images.py"))
    ghash = runpy.run_path(str(upstream / "check_aes128_ghash_linked_images.py"))
    model_hash = b"".join(ghash["model_chunks"]((crypto_source / ghash["IMAGE"]).read_text(), "arm64", 0xd4))
    binder = runpy.run_path(str(upstream / "check_x25519_add_linked_images.py"))
    code_at = gcm["code_at"]
    model_aes, model_open, model_offsets, model_sites = ranges_from_models(crypto_source, ctr)

    def checked_aes(path, system):
        base, ranges, insns, sites = gcm["inspect"](path, system, "arm64", "llvm-nm", "llvm-objdump", gcm["OPEN"])
        demand(b"".join(insns) == model_open and sites == model_sites, f"{path}: OPEN wrapper differs")
        demand({key: address - base for key, (address, _) in ranges.items() if key != "open"} == model_offsets,
               f"{path}: OPEN linked layout differs")
        demand(ranges["ghash"][1] == model_hash, f"{path}: GHASH model differs")
        aes_base, _ = defined(path, ctr["ROUTINES"]["ctr"][0])
        for key, (offset, expected) in model_aes.items():
            addr = aes_base + offset
            if key != "literals":
                demand(defined(path, ctr["ROUTINES"][key][0])[0] == addr, f"{path}: {key} symbol differs")
            demand(code_at(path, system, "arm64", addr, len(expected), key) == expected, f"{path}: {key} code differs")
        for name, leaf in (("expand", "expand"), ("encrypt", "encrypt4"), ("ctr", "ctrXor")):
            expected_offset, expected_code = model_aes[leaf]
            demand(ranges[name] == (aes_base + expected_offset, expected_code), f"{path}: OPEN {name} differs")
        return base, ranges, aes_base

    report = {}
    for system, relocation in RELOCATIONS.items():
        target = f"{system}-arm64"
        directory = build / target
        archive = directory / "libasm-discv5.a"
        section = "__text" if system == "macos" else ".text"
        with TemporaryDirectory(prefix="discv5-open-") as temp:
            scratch = Path(temp)
            obj = extract_member(archive, "discv5.o", directory, scratch)
            aes = directory / "crypto-aes.o"
            caller, export = defined(obj, OPENER)
            copy, _ = defined(obj, COPY)
            start, native = tools["text_bytes"](obj, section)
            archived = native[caller - start:caller - start + len(wrapper)]
            demand(native[copy - start:copy - start + len(copy_image)] == copy_image,
                   f"{target}: archive Copy differs")
            branches = [(at - caller, kind, name) for at, kind, name in tools["text_relocations"](obj, section)
                        if caller <= at < caller + len(wrapper)]
            demand(not any(copy <= at < copy + len(copy_image) for at, _, _ in tools["text_relocations"](obj, section)),
                   f"{target}: unexpected Copy relocation")
            imported = "_" + GCM if system == "macos" else GCM
            expected = [(152, relocation, imported)]
            normalized = bytearray(archived)
            if system == "windows":
                expected.append((128, relocation, COPY))
            else:
                demand(direct_branch(archived, 128, caller) == copy, f"{target}: archive Copy branch differs")
                normalized[128:132] = BRANCH
            demand(bytes(normalized) == wrapper and sorted(branches) == sorted(expected),
                   f"{target}: archive wrapper or relocations differ")
            undeclared = command("llvm-nm", "--undefined-only", "--format=just-symbols", obj, text=True).splitlines()
            demand(undeclared.count(imported) == 1, f"{target}: incorrect OPEN import")
            demand(not command("llvm-nm", "--undefined-only", "--format=just-symbols", aes),
                   f"{target}: unexpected reachable AES external binding")
            index = binder["archive_binding"](system, archive.read_bytes(), obj.read_bytes(), export.encode(), obj.name)

            # Relink just the archive-selected AES member to inspect all local
            # relocation destinations and compare the resulting native image.
            isolated_archive = scratch / "aes-only.a"
            command("llvm-ar", "rcs", isolated_archive, aes)
            isolated = scratch / "relinked"
            gcm["relink"]("arm64", system, isolated_archive, isolated, imported, "ld.lld", "lld-link", "ld64.lld")
            checked_aes(isolated, system)
            record = {
                "profile": f"{system}-{ABI}-position-independent-core-imported-call",
                "symbol": OPENER,
                "nativeSymbol": export,
                "loadMapping": "pc = linked text address + image loader slide",
                "archive": {"sha256": digest(archive.read_bytes()), "address": hex(caller), "length": len(wrapper)},
                "copyCall": {"archive": {"instruction": hex(caller + 128), "destination": hex(copy)}},
                "wrapper_object_sha256": digest(obj.read_bytes()),
                "aes_object_sha256": digest(aes.read_bytes()),
                "wrapper_archive_binding": index,
                "archive_relocations": branches,
                "relocated_aes_sha256": digest(isolated.read_bytes()),
            }
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if system == "windows" else ""))
            base, _ = defined(path, OPENER)
            code = code_at(path, system, "arm64", base, len(wrapper), OPENER)
            copy_base, _ = defined(path, COPY)
            demand(code_at(path, system, "arm64", copy_base, len(copy_image), COPY) == copy_image,
                   f"{path}: Copy differs")
            gcm_base, ranges, aes_base = checked_aes(path, system)
            demand(direct_branch(code, 128, base) == copy_base and direct_branch(code, 152, base) == gcm_base,
                   f"{path}: linked call targets differ")
            normalized = bytearray(code)
            for site, _ in SITES:
                normalized[site:site + 4] = BRANCH
            demand(bytes(normalized) == wrapper, f"{path}: linked wrapper differs")
            regions = {(base, len(wrapper)), (copy_base, len(copy_image))}
            regions.update((addr, len(raw)) for addr, raw in ranges.values())
            regions.update((aes_base + off, len(raw)) for off, raw in model_aes.values())
            ordered = sorted(regions)
            demand(all(addr % 4 == 0 for addr, _ in ordered) and
                   all(addr + size <= after for (addr, size), (after, _) in zip(ordered, ordered[1:])),
                   f"{path}: native ranges overlap or violate alignment")
            for address, size in ordered:
                tools["check_linked_mapping"](path, system, address, size)
            record[kind] = {
                "sha256": digest(path.read_bytes()), "address": hex(base), "length": len(wrapper),
                "wrapper": hex(base), "copy": hex(copy_base), "open": hex(gcm_base),
                "bindings": {symbol: code[site:site + 4].hex() for site, symbol in SITES},
                "load_mapping": "pc = linked text address + image loader slide",
                "ranges": {hex(address): size for address, size in ordered},
            }
            record["copyCall"][kind] = {"instruction": hex(base + 128), "destination": hex(copy_base)}
        report[target] = record
    return report


def lean_bindings(record):
    """Check the runner and node branch words in the proved ARM64 decoder."""
    examples = []
    for kind in ("runner", "node"):
        linked = record[kind]
        addresses = " ".join(f'{linked[field]}#64' for field in ("wrapper", "copy", "open"))
        words = ", ".join(
            f'{int.from_bytes(bytes.fromhex(linked["bindings"][symbol]), "little"):#x}#32'
            for _, symbol in SITES
        )
        examples.append(
            f"example : Discv5.MessageDecrypt.ARM64.CallRelocation {addresses} "
            f"⟨{words}⟩ := ⟨by decide +kernel, by decide +kernel⟩"
        )
    return examples


def check_receipt(target, record):
    """Require evidence of the reviewed import, Copy and both linked loader mappings."""
    system = target.removesuffix("-arm64")
    if target != f"{system}-arm64" or system not in RELOCATIONS:
        raise ValueError(f"{target}: unexpected opener target")
    demand(record["profile"] == f"{system}-{ABI}-position-independent-core-imported-call",
           f"{target}: incorrect ABI profile")
    expected = [(152, RELOCATIONS[system], ("_" if system == "macos" else "") + GCM)]
    if system == "windows":
        expected.append((128, RELOCATIONS[system], COPY))
    demand(sorted(map(tuple, record["archive_relocations"])) == sorted(expected),
           f"{target}: incorrect archive relocations")
    demand(set(record["copyCall"]) == {"archive", "runner", "node"}, f"{target}: missing Copy binding")
    for key in ("wrapper_object_sha256", "aes_object_sha256", "relocated_aes_sha256"):
        demand(re.fullmatch(r"[0-9a-f]{64}", record[key]), f"{target}: invalid {key}")
    for kind in ("runner", "node"):
        linked = record[kind]
        demand(linked["length"] == 200 and linked["wrapper"] == linked["address"],
               f"{target}/{kind}: incorrect caller extent")
        base = int(linked["wrapper"], 16)
        demand(record["copyCall"][kind] == {"instruction": hex(base + 128), "destination": linked["copy"]},
               f"{target}/{kind}: incorrect Copy receipt")
        demand(set(linked["bindings"]) == {GCM, COPY}, f"{target}/{kind}: missing linked branches")
        for symbol, field, offset in ((GCM, "open", 152), (COPY, "copy", 128)):
            data = bytes.fromhex(linked["bindings"][symbol])
            demand(len(data) == 4 and direct_branch(data, 0, base + offset) == int(linked[field], 16),
                   f"{target}/{kind}: incorrect {symbol} branch")
