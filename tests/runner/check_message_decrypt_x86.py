"""Bind the x86-64 message opener, Copy and transitive AES-GCM OPEN images."""

from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory


common = runpy.run_path(str(Path(__file__).with_name("check_message_decrypt_arm64.py")))
command, demand, digest = (common[name] for name in ("command", "demand", "digest"))
defined, extract_member = (common[name] for name in ("defined", "extract_member"))
CRYPTO_NATIVE = common["CRYPTO_NATIVE"]
OPENER, COPY, GCM = (common[name] for name in ("OPENER", "COPY", "GCM"))
ABI = "sysv-amd64"
COPY_CALL = {"function": COPY, "offset": 102}
GCM_X86 = {
    **common["GCM_ARM64"],
    "module": "Proofs.AES128GCMAD.X86Equal",
    "theorem": "Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.equal",
    "requirements": "Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.requirements",
    "abi": ABI,
    "offset": 127,
}
SITES = ((102, COPY), (127, GCM))
EXTENT = 161
CALL = bytes.fromhex("e800000000")
RELOCATIONS = {
    "linux": ("R_X86_64_PLT32", f"{GCM}-0x4"),
    "windows": ("IMAGE_REL_AMD64_REL32", GCM),
    "macos": ("X86_64_RELOC_BRANCH", "_" + GCM),
}


def check_crypto_source(source):
    demand(common["repository_revision"](source) == GCM_X86["revision"],
           f"{source}: incorrect crypto proof pin")
    demand(not command("git", "-C", source, "status", "--porcelain", "--untracked-files=all"),
           f"{source}: crypto proof checkout must be clean")
    assembly = "asm/core/x86_64/aes.s"
    demand(command("git", "-C", source, "show", f'{GCM_X86["revision"]}:{assembly}') ==
           command("git", "-C", source, "show", f"{CRYPTO_NATIVE}:{assembly}"),
           "pinned production and proof x86 AES assembly differ")


def relocations(system):
    kind, symbol = RELOCATIONS[system]
    expected = [(128, kind, symbol)]
    if system != "linux":
        expected.append((103, kind, COPY))
    return sorted(expected)


def direct_call(code, at, base):
    demand(code[at:at + 1] == b"\xe8" and at + 5 <= len(code), f"{base + at:#x}: expected rel32 CALL")
    return base + at + 5 + int.from_bytes(code[at + 1:at + 5], "little", signed=True)


def normalize(code):
    result = bytearray(code)
    for at, _ in SITES:
        demand(code[at:at + 1] == b"\xe8", f"{at:#x}: expected rel32 CALL")
        result[at:at + 5] = CALL
    return bytes(result)


def verify(build, wrapper, copy_image, tools, crypto_source):
    check_crypto_source(crypto_source)
    with common["crypto_checkers"](crypto_source):
        return _verify(build, wrapper, copy_image, tools, crypto_source)


def _verify(build, wrapper, copy_image, tools, crypto_source):
    demand(len(wrapper) == EXTENT and len(copy_image) == 9 and wrapper == normalize(wrapper),
           "unexpected canonical wrapper or Copy extent")
    upstream = crypto_source / "tests/runner"
    gcm = runpy.run_path(str(upstream / "check_aes128_gcm_ae_linked_images.py"))
    ctr = runpy.run_path(str(upstream / "check_aes128_ctr_linked_images.py"))
    ghash = runpy.run_path(str(upstream / "check_aes128_ghash_linked_images.py"))
    binder = runpy.run_path(str(upstream / "check_x25519_add_linked_images.py"))
    code_at = gcm["code_at"]

    def model(filename):
        source = (crypto_source / "lean/Models" / filename).read_text()
        region, = re.findall(r"^namespace X86_64\n(.*?)^end X86_64$", source, re.M | re.S)
        return source, region

    def offset(region, name):
        value, = re.findall(rf"^def {name}Offset : Nat := (0x[0-9a-f]+|[0-9]+)$", region, re.M)
        return int(value, 0)

    def octets(value):
        return bytes(int(byte, 16) for byte in re.findall(r"0x([0-9a-f]{2})\b", value))

    ctr_source, ctr_model = model("AES128CTRImage.lean")
    ctr_instructions = ctr["recorded_instructions"](ctr_source)
    aes = {key: (offset(ctr_model, key), b"".join(ctr_instructions["x86_64", key]))
           for key in ctr["ROUTINES"]}
    literals, = re.findall(r"^def literals : Array UInt8 := (#\[.*?\])$", ctr_model, re.M | re.S)
    aes["literals"] = offset(ctr_model, "literals"), octets(literals)

    _, open_model = model("AES128GCMADImage.lean")
    instructions, = re.findall(r"^def instructions : List \(Array UInt8\) := \[\n(.*?)\n\]$", open_model, re.M | re.S)
    model_sites, = re.findall(r"^def callSites : List Nat := \[([0-9, ]+)\]$", open_model, re.M)
    open_bytes = octets(instructions)
    sites = [int(site) for site in model_sites.split(",")]
    model_hash = b"".join(ghash["model_chunks"]((crypto_source / ghash["IMAGE"]).read_text(), "x86_64", 0xf5))

    def checked_aes(path, system):
        base, ranges, actual, calls = gcm["inspect"](path, system, "x86_64", "llvm-nm", "llvm-objdump",
                                                     gcm["OPEN"])
        demand(b"".join(actual) == open_bytes and calls == sites, f"{path}: OPEN wrapper differs")
        demand({name: addr - base for name, (addr, _) in ranges.items() if name != "open"} ==
               {name: offset(open_model, name) for name in ("expand", "encrypt", "ctr", "ghash")},
               f"{path}: OPEN linked layout differs")
        demand(ranges["ghash"][1] == model_hash, f"{path}: GHASH bytes differ")
        aes_base, _ = defined(path, ctr["ROUTINES"]["ctr"][0])
        demand(base - aes_base == 0x2b0, f"{path}: OPEN to CTR base differs")
        for name, (off, expected) in aes.items():
            address = aes_base + off
            if name != "literals":
                demand(defined(path, ctr["ROUTINES"][name][0])[0] == address, f"{path}: {name} symbol differs")
            demand(code_at(path, system, "x86_64", address, len(expected), name) == expected,
                   f"{path}: {name} bytes differ")
        for name, leaf in (("expand", "expand"), ("encrypt", "encrypt4"), ("ctr", "ctrXor")):
            expected_off, expected = aes[leaf]
            demand(ranges[name] == (aes_base + expected_off, expected), f"{path}: OPEN {name} differs")
        return base, {(address, len(body)) for address, body in ranges.values()} | {
            (aes_base + off, len(body)) for off, body in aes.values()
        }

    report = {}
    for system in RELOCATIONS:
        target = f"{system}-x86_64"
        directory = build / target
        archive = directory / "libasm-discv5.a"
        aes_object = directory / "crypto-aes.o"
        section = "__text" if system == "macos" else ".text"
        imported = ("_" if system == "macos" else "") + GCM
        with TemporaryDirectory(prefix="discv5-open-x86-") as temp:
            scratch = Path(temp)
            obj = extract_member(archive, "discv5.o", directory, scratch)
            caller, export = defined(obj, OPENER)
            copy, _ = defined(obj, COPY)
            start, native = tools["text_bytes"](obj, section)
            body = native[caller - start:caller - start + EXTENT]
            demand(native[copy - start:copy - start + len(copy_image)] == copy_image,
                   f"{target}: archive Copy differs")
            branches = []
            for at, kind, name in tools["text_relocations"](obj, section):
                demand(not copy <= at < copy + len(copy_image), f"{target}: unexpected Copy relocation")
                if caller <= at < caller + EXTENT:
                    branches.append((at - caller, kind, name))
            demand(sorted(branches) == relocations(system) and normalize(body) == wrapper,
                   f"{target}: archive wrapper differs")
            demand(body[127:132] == CALL, f"{target}: incorrect OPEN relocation addend")
            if system == "linux":
                demand(direct_call(body, 102, caller) == copy, f"{target}: archive Copy call differs")
            else:
                demand(body[102:107] == CALL, f"{target}: incorrect Copy relocation addend")
            demand(command("llvm-nm", "--undefined-only", "--format=just-symbols", obj,
                           text=True).splitlines().count(imported) == 1, f"{target}: missing OPEN import")
            demand(not command("llvm-nm", "--undefined-only", "--format=just-symbols", aes_object),
                   f"{target}: unexpected reachable AES external binding")
            index = binder["archive_binding"](system, archive.read_bytes(), obj.read_bytes(), export.encode(), obj.name)
            isolated_archive = scratch / "aes-only.a"
            command("llvm-ar", "rcs", isolated_archive, aes_object)
            isolated = scratch / "relinked"
            gcm["relink"]("x86_64", system, isolated_archive, isolated, imported, "ld.lld", "lld-link", "ld64.lld")
            checked_aes(isolated, system)
            record = {
                "profile": f"{system}-{ABI}-position-independent-core-imported-call",
                "symbol": OPENER,
                "nativeSymbol": export,
                "loadMapping": "pc = linked text address + image loader slide",
                "archive": {"sha256": digest(archive.read_bytes()), "address": hex(caller), "length": EXTENT},
                "copyCall": {"archive": {"instruction": hex(caller + 102), "destination": hex(copy)}},
                "wrapper_object_sha256": digest(obj.read_bytes()),
                "aes_object_sha256": digest(aes_object.read_bytes()),
                "relocated_aes_sha256": digest(isolated.read_bytes()),
                "wrapper_archive_binding": index,
                "archive_relocations": branches,
            }
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if system == "windows" else ""))
            base, _ = defined(path, OPENER)
            body = code_at(path, system, "x86_64", base, EXTENT, OPENER)
            copy_base, _ = defined(path, COPY)
            demand(code_at(path, system, "x86_64", copy_base, len(copy_image), COPY) == copy_image,
                   f"{path}: Copy differs")
            gcm_base, regions = checked_aes(path, system)
            demand(direct_call(body, 102, base) == copy_base and direct_call(body, 127, base) == gcm_base and
                   normalize(body) == wrapper, f"{path}: linked wrapper or destinations differ")
            regions.update(((base, len(wrapper)), (copy_base, len(copy_image))))
            ordered = sorted(regions)
            demand(all(addr + size <= after for (addr, size), (after, _) in zip(ordered, ordered[1:])),
                   f"{path}: linked spans overlap")
            for address, size in ordered:
                tools["check_linked_mapping"](path, system, address, size)
            record[kind] = {
                "sha256": digest(path.read_bytes()), "address": hex(base), "length": EXTENT,
                "wrapper": hex(base), "copy": hex(copy_base), "open": hex(gcm_base),
                "bindings": {name: body[at:at + 5].hex() for at, name in SITES},
                "load_mapping": "pc = linked text address + image loader slide",
                "ranges": {hex(address): size for address, size in ordered},
            }
            record["copyCall"][kind] = {"instruction": hex(base + 102), "destination": hex(copy_base)}
        report[target] = record
    return report


def lean_bindings(record):
    examples = []
    for kind in ("runner", "node"):
        linked = record[kind]
        bases = " ".join(f'{linked[field]}#64' for field in ("wrapper", "copy", "open"))
        words = " ".join(f'{int.from_bytes(bytes.fromhex(linked["bindings"][symbol])[1:], "little"):#x}'
                         for _, symbol in SITES)
        examples.append(f"example : Discv5.MessageDecrypt.X86_64.CallRelocation {bases} {words} "
                        ":= ⟨by decide +kernel, by decide +kernel⟩")
    return examples


def check_receipt(target, record):
    system = target.removesuffix("-x86_64")
    demand(target == f"{system}-x86_64" and system in RELOCATIONS, f"{target}: unexpected opener target")
    demand(record["profile"] == f"{system}-{ABI}-position-independent-core-imported-call",
           f"{target}: incorrect ABI profile")
    demand(sorted(map(tuple, record["archive_relocations"])) == relocations(system),
           f"{target}: incorrect archive relocations")
    demand(set(record["copyCall"]) == {"archive", "runner", "node"}, f"{target}: missing Copy binding")
    for key in ("wrapper_object_sha256", "aes_object_sha256", "relocated_aes_sha256"):
        demand(re.fullmatch(r"[0-9a-f]{64}", record[key]), f"{target}: invalid {key}")
    for kind in ("runner", "node"):
        linked = record[kind]
        demand(linked["length"] == EXTENT and linked["wrapper"] == linked["address"],
               f"{target}/{kind}: incorrect caller extent")
        base = int(linked["wrapper"], 16)
        demand(record["copyCall"][kind] == {"instruction": hex(base + 102), "destination": linked["copy"]},
               f"{target}/{kind}: incorrect Copy receipt")
        demand(set(linked["bindings"]) == {GCM, COPY}, f"{target}/{kind}: missing linked calls")
        for offset, symbol, field in ((102, COPY, "copy"), (127, GCM, "open")):
            data = bytes.fromhex(linked["bindings"][symbol])
            demand(len(data) == 5 and direct_call(data, 0, base + offset) == int(linked[field], 16),
                   f"{target}/{kind}: incorrect {symbol} call")
