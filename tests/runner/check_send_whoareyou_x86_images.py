"""Bind the x86-64 WHOAREYOU, Copy, SendPacket and CTR to the native artifacts."""

from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ARM = runpy.run_path(str(HERE / "check_send_whoareyou_arm64_images.py"))
GCM = runpy.run_path(str(HERE / "check_message_decrypt_arm64.py"))
TOOLS = ARM["TOOLS"]
CALLER, AES = (ARM[name] for name in ("CALLER", "AES"))
CTR_X86 = {
    **ARM["CTR_ARM64"],
    "module": "Proofs.AES128CTR.X86WrapperBaseline",
    "theorem": "Crypto.AES128CTR.X86_64.aes128_ctr.equal",
    "requirements": "Crypto.AES128CTR.X86_64.aes128_ctr.requirements",
    "abi": "sysv-amd64", "offset": 112,
}
CALLS = {
    94: "discv5_copy", 112: AES, 161: "discv5_copy",
    179: "discv5_copy", 191: "discv5_send_packet",
}
LOCAL_CALLS = [{"function": symbol, "offset": at} for at, symbol in CALLS.items() if symbol != AES]
NESTED = {
    "discv5_send_packet": {45: "discv5_action", 70: "discv5_copy", 90: "discv5_copy"},
    "discv5_action": {69: "discv5_zero"},
}
RELOCATIONS = {
    "linux": "R_X86_64_PLT32",
    "windows": "IMAGE_REL_AMD64_REL32",
    "macos": "X86_64_RELOC_BRANCH",
}
EXTENT = 211
PLACEHOLDER = bytes.fromhex("e800000000")
AES_X86_ASSEMBLY_BLOB = "294e957da6a1841f7b1f323fde036431005c4569"


def demand(condition, message):
    if not condition:
        raise ValueError(message)


def git(crypto, *arguments):
    return subprocess.check_output(["git", "-C", crypto, *arguments])


def check_crypto_source(crypto):
    demand(git(crypto, "rev-parse", "HEAD").decode().strip() == CTR_X86["revision"]
           and not git(crypto, "status", "--porcelain", "--untracked-files=all"),
           "expected the exact clean AES CTR proof source")
    name = "asm/core/x86_64/aes.s"
    demand(all(git(crypto, "rev-parse", f"{pin}:{name}").decode().strip() == AES_X86_ASSEMBLY_BLOB
               for pin in (ARM["AES_NATIVE_PIN"], CTR_X86["revision"])), "native and proof x86 AES sources differ")


def octets(source):
    return bytes.fromhex(" ".join(re.findall(r"0x([0-9a-f]{2})\b", source)))


def model_bytes(path, field):
    contents, = re.findall(rf"^def {field} .*?:=\s*#?\[([^]]*)\]", path.read_text(), re.M)
    return octets(contents)


def symbol_name(system, symbol):
    if system == "macos" and symbol == AES:
        return "_" + symbol
    return symbol


def relocation_name(system, symbol):
    if system == "linux":
        return f"{symbol}-0x4"
    return symbol_name(system, symbol)


def displacement(encoding):
    demand(len(encoding) == 5 and encoding[0] == 0xe8, "expected one rel32 CALL")
    return int.from_bytes(encoding[1:], "little", signed=True)


def call_image(image, symbol, expected, edges, *, archive=False):
    base = image.address(symbol)
    original = image.read(base, len(expected))
    actual = bytearray(original)
    relocations = []
    if archive:
        relocations = [(at - base, kind, name)
                       for at, kind, name in TOOLS["text_relocations"](image.path, image.section)
                       if base <= at < base + len(expected)]
    required = {
        site: (RELOCATIONS[image.os_name], relocation_name(image.os_name, callee))
        for site, callee in edges.items()
        if archive and (callee == AES or image.os_name != "linux")
    }
    demand(sorted(relocations) == sorted((site + 1, *row) for site, row in required.items()),
           f"{image.path}: {symbol} relocation table differs")
    report = {}
    for site, callee in edges.items():
        pc = base + site
        encoding = original[site:site + 5]
        delta = displacement(encoding)
        row = {"address": hex(pc), "encoding": encoding.hex()}
        if site in required:
            demand(encoding == PLACEHOLDER, f"{image.path}: {symbol} nonzero call addend")
            row["relocation"] = required[site]
        if not archive or callee != AES:
            target = image.address(symbol_name(image.os_name, callee))
            row["destination"] = hex(target)
            if site not in required:
                demand(pc + 5 + delta == target, f"{image.path}: {symbol} call misses {callee}")
            elif expected[site:site + 5] != PLACEHOLDER:
                actual[site + 1:site + 5] = (target - pc - 5).to_bytes(4, "little", signed=True)
        if expected[site:site + 5] == PLACEHOLDER:
            actual[site:site + 5] = PLACEHOLDER
        report[site] = row
    demand(actual == expected, f"{image.path}: {symbol} instructions differ from Lean")
    return {"address": hex(base), "length": len(expected), "sites": report}


def aes_reference(crypto, upstream):
    source = crypto / upstream["IMAGE"]
    demand(ARM["digest"](source) == ARM["AES_SOURCE_SHA256"], "AES image source differs from the pin")
    contents = source.read_text()
    region, = re.findall(r"^namespace X86_64\n(.*?)^end X86_64$", contents, re.M | re.S)
    chunks = upstream["recorded_instructions"](contents)

    def offset(name):
        value, = re.findall(rf"^def {name}Offset : Nat := (0x[0-9a-f]+|[0-9]+)$", region, re.M)
        return int(value, 0)

    ranges = {name: (offset(name), b"".join(chunks["x86_64", name])) for name in upstream["ROUTINES"]}
    literals, = re.findall(r"^def literals : Array UInt8 := #\[(.*?)\]", region, re.M | re.S)
    ranges["literals"] = offset("literals"), octets(literals)
    return ranges


def check(build, crypto, *, expected_body, expected_copy, root=ARM["ROOT"]):
    check_crypto_source(crypto)
    demand((root / "platform/deps.sh").read_text().splitlines().count(f'fetch asm-crypto {ARM["AES_NATIVE_PIN"]}') == 1,
           "native AES dependency pin differs")
    model = root / "lean/Models"
    images = {
        CALLER: model_bytes(root / "lean/ImportedProofs/Discv5SendWhoareyouX86_64/Image.lean", "archiveTemplate"),
        "discv5_send_packet": model_bytes(model / "Discv5SendPacketX86Image.lean", "x86Image"),
        "discv5_action": model_bytes(model / "Discv5ActionX86_64.lean", "image"),
        "discv5_copy": model_bytes(model / "Discv5CopyImage.lean", "x86_64"),
        "discv5_zero": model_bytes(model / "Discv5ZeroX86_64.lean", "image"),
    }
    demand(images[CALLER] == expected_body and images["discv5_copy"] == expected_copy
           and list(map(len, images.values())) == [211, 110, 100, 9, 11], "unexpected x86 proof images")
    digest = ARM["digest"]
    with GCM["crypto_checkers"](crypto):
        upstream = runpy.run_path(str(crypto / "tests/runner/check_aes128_ctr_linked_images.py"))
    expected = aes_reference(crypto, upstream)
    report = {}
    for system in RELOCATIONS:
        target = f"{system}-x86_64"
        folder = build / target
        archive = folder / "libasm-discv5.a"
        obj = folder / "discv5.o"
        aes_object = folder / "crypto-aes.o"
        demand(subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines().count(obj.name) == 1
               and subprocess.check_output(["llvm-ar", "p", archive, obj.name]) == obj.read_bytes(),
               f"{archive}: ambiguous or different object")
        undefined = ["llvm-nm", "--undefined-only", "--format=just-symbols"]
        demand(subprocess.check_output([*undefined, obj], text=True).splitlines().count(symbol_name(system, AES)) == 1
               and not subprocess.check_output([*undefined, aes_object]),
               f"{target}: missing CTR import or unexpected AES dependency")
        actual = upstream["native_image"](aes_object, target, expected, "llvm-nm", "llvm-objdump")
        origin = actual["ctr"][0]
        demand({name: (address - origin, body) for name, (address, body) in actual.items()} == expected,
               f"{aes_object}: modeled AES images differ")
        record = {
            "profile": f"{system}-sysv-amd64-position-independent-core-imported-call",
            "symbol": CALLER, "nativeSymbol": CALLER,
            "loadMapping": "pc = linked symbol address + image loader slide + instruction offset",
            "dependency": {"sha256": digest(aes_object)},
        }
        for kind in ("archive", "runner", "node"):
            path = obj if kind == "archive" else folder / (kind + (".exe" if system == "windows" else ""))
            image = ARM["Text"](path, system)
            bound = call_image(image, CALLER, images[CALLER], CALLS, archive=kind == "archive")
            row = {"sha256": digest(archive if kind == "archive" else path),
                   "address": bound["address"], "length": bound["length"], "calls": bound["sites"]}
            row["localBindings"] = {site: {"instruction": edge["address"], "destination": edge["destination"]}
                                    for site, edge in row["calls"].items() if CALLS[site] != AES}
            for symbol, edges in NESTED.items():
                row[symbol] = call_image(image, symbol, images[symbol], edges, archive=kind == "archive")
            for symbol in ("discv5_copy", "discv5_zero"):
                address = image.address(symbol)
                demand(image.read(address, len(images[symbol])) == images[symbol], f"{path}: {symbol} differs")
                if kind == "archive":
                    demand(not any(address <= at < address + len(images[symbol])
                                   for at, _, _ in TOOLS["text_relocations"](path, image.section)),
                           f"{path}: unexpected {symbol} relocation")
            if kind == "archive":
                row["objectSHA256"] = digest(obj)
            else:
                ctr_base = image.address(symbol_name(system, AES))
                row["ctrBase"] = hex(ctr_base)
                row["copyBase"] = hex(image.address("discv5_copy"))
                row["sendBase"] = hex(image.address("discv5_send_packet"))
                row["actionBase"] = hex(image.address("discv5_action"))
                row["zeroBase"] = hex(image.address("discv5_zero"))
                placed = [(image.address(name), len(body)) for name, body in images.items()]
                for name, (offset, body) in expected.items():
                    address = ctr_base + offset
                    demand(image.read(address, len(body)) == body, f"{path}: linked AES {name} differs")
                    if name != "literals":
                        native = symbol_name(system, upstream["ROUTINES"][name][0])
                        demand(image.address(native) == address, f"{path}: wrong AES {name} entry")
                    placed.append((address, len(body)))
                ordered = sorted(placed)
                demand(all(at + size <= next_at for (at, size), (next_at, _) in zip(ordered, ordered[1:])),
                       f"{path}: linked spans overlap")
                for address, length in ordered:
                    TOOLS["check_linked_mapping"](path, system, address, length)
            record[kind] = row
        report[target] = record
    return report


def check_receipt(target, record):
    system = target.removesuffix("-x86_64")
    demand(system in RELOCATIONS and target == f"{system}-x86_64"
           and record["profile"] == f"{system}-sysv-amd64-position-independent-core-imported-call",
           f"{target}: WHOAREYOU image or ABI differs")
    for kind in ("archive", "runner", "node"):
        row = record[kind]
        base = int(row["address"], 16)
        demand(row["length"] == EXTENT and set(map(int, row["calls"])) == set(CALLS),
               f"{target}/{kind}: wrong extent or call sites")
        for site, symbol in CALLS.items():
            edge = ARM["receipt_site"](row, site)
            encoding = bytes.fromhex(edge["encoding"])
            delta = displacement(encoding)
            demand(edge["address"] == hex(base + site), f"{target}/{kind}: wrong instruction address")
            if kind == "archive" and (symbol == AES or system != "linux"):
                demand(encoding == PLACEHOLDER
                       and tuple(edge["relocation"]) == (RELOCATIONS[system], relocation_name(system, symbol)),
                       f"{target}: wrong relocation")
            else:
                demand(edge["destination"] == hex(base + site + 5 + delta),
                       f"{target}/{kind}: wrong branch destination")


def lean_bindings(record):
    examples = []
    for kind in ("runner", "node"):
        row = record[kind]
        args = " ".join(row[key] for key in ("address", "copyBase", "ctrBase", "sendBase"))
        words = ", ".join(f'{int.from_bytes(bytes.fromhex(ARM["receipt_site"](row, site)["encoding"])[1:], "little"):#x}'
                          for site in CALLS)
        examples.extend((
            f"example : Discv5.SendPacket.X86_64.actionPC {row['sendBase']} = {row['actionBase']} := by decide +kernel",
            f"example : Discv5.SendPacket.X86_64.zeroPC {row['sendBase']} = {row['zeroBase']} := by decide +kernel",
            f"example : Crypto.AES128CTR.X86_64.wrapperPC {row['ctrBase']} 0 = {row['ctrBase']} := by decide +kernel",
            f"example : Discv5.SendWhoareyou.X86_64.Relocations {args} ⟨{words}⟩ := by constructor <;> decide +kernel",
            f"example : Discv5.SendWhoareyou.X86_64.LinkedTexts "
            f"  ⟨{row['address']}, {row['copyBase']}, {row['ctrBase']}, {row['sendBase']}, ⟨{words}⟩⟩ := by",
            "  constructor",
            "  · decide +kernel",
            "  · intro text; unfold Crypto.Baseline.Region.Valid; cases text <;> decide +kernel",
            "  · intro left right different; cases left <;> cases right",
            "    all_goals first | exact False.elim (different rfl) | "
            "exact Discv5.SendWhoareyou.X86_64.disjoint_of_order (Or.inl (by decide +kernel)) | "
            "exact Discv5.SendWhoareyou.X86_64.disjoint_of_order (Or.inr (by decide +kernel))",
        ))
    return examples
