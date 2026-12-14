"""Bind the x86-64 packet decoder and its exact callees to native images."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess

SEND = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_x86_images.py")))
ARM = SEND["ARM"]
TOOLS = SEND["TOOLS"]
AES = SEND["AES"]
COPY = "discv5_copy"
LOAD_BE = "discv5_load_be"
SYMBOL = "discv5_packet_decode"
CALLS = {
    163: COPY, 187: AES, 286: COPY, 408: COPY, 431: COPY, 516: COPY,
    555: COPY, 569: LOAD_BE, 658: COPY, 677: COPY, 699: COPY, 727: COPY,
}
PROTOCOL_SITE = 200
PROTOCOL_OFFSET = 1696
PROTOCOL = b"discv5"
EXTENT = 759
CTR_PACKET_X86 = {
    **SEND["CTR_X86"], "offset": 187,
    "referenceTheorem": "Discv5.PacketDecode.unmasked_agrees",
}
LOCAL_CALLS = [{"function": name, "offset": site} for site, name in CALLS.items() if name != AES]
LOCAL_DATA = [{"name": "protocol", "site": PROTOCOL_SITE, "view": "Discv5.PacketDecode.X86_64.protocolImage"}]
demand = SEND["demand"]


def decoder_symbol(system):
    return f"_{SYMBOL}" if system == "macos" else SYMBOL


def bind_decoder(image, body, archive):
    system = image.os_name
    base = image.address(decoder_symbol(system))
    original = image.read(base, len(body))
    normalized = bytearray(original)
    relocations = {}
    if archive:
        relocations = {
            site + 1: (SEND["RELOCATIONS"][system], SEND["relocation_name"](system, callee))
            for site, callee in CALLS.items() if system != "linux" or callee == AES
        }
        if system == "macos":
            relocations[PROTOCOL_SITE + 3] = ("X86_64_RELOC_SIGNED", "_discv5_packet_encode")
        actual = [(at - base, kind, name)
                  for at, kind, name in TOOLS["text_relocations"](image.path, image.section)
                  if base <= at < base + len(body)]
        demand(sorted(actual) == sorted((site, *row) for site, row in relocations.items()),
               f"{image.path}: decoder relocation table differs")
    sites = {}
    for site, callee in CALLS.items():
        encoding = original[site:site + 5]
        relative = SEND["displacement"](encoding)
        row = {"address": hex(base + site), "encoding": encoding.hex()}
        relocation = relocations.get(site + 1)
        if relocation is not None:
            demand(relative == 0, f"{image.path}: nonzero decoder call addend at {site}")
            row["relocation"] = relocation
        if not archive or callee != AES:
            address = image.address(SEND["symbol_name"](system, callee))
            demand(relocation is not None or base + site + 5 + relative == address,
                   f"{image.path}: decoder call at {site} misses {callee}")
            row["destination"] = hex(address)
        normalized[site:site + 5] = SEND["PLACEHOLDER"]
        sites[site] = row
    field = PROTOCOL_SITE + 3
    addend = int.from_bytes(original[field:field + 4], "little", signed=True)
    protocol = (image.address("_discv5_packet_encode") if field in relocations
                else base + PROTOCOL_SITE + 7) + addend
    demand(protocol == base + PROTOCOL_OFFSET and image.read(protocol, len(PROTOCOL)) == PROTOCOL,
           f"{image.path}: decoder protocol binding differs")
    model_delta = int.from_bytes(body[field:field + 4], "little", signed=True)
    demand(PROTOCOL_SITE + 7 + model_delta == PROTOCOL_OFFSET, "Lean protocol operand differs")
    if field in relocations:
        normalized[field:field + 4] = body[field:field + 4]
    demand(normalized == body, f"{image.path}: decoder instructions differ from Lean")
    return {"address": hex(base), "length": len(body), "protocolAddress": hex(protocol), "calls": sites}


def check(build, crypto, root=ARM["ROOT"], expected_body=None, expected_copy=None, expected_load_be=None,
          expected_protocol=None):
    SEND["check_crypto_source"](crypto)
    pin = ARM["AES_NATIVE_PIN"]
    demand((root / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-crypto {pin}") == 1,
           "native AES dependency pin differs")
    models = root / "lean/Models"
    model_bytes = SEND["model_bytes"]
    body = model_bytes(root / "lean/ImportedProofs/Discv5PacketDecode/X86_64/Image.lean", "archiveTemplate")
    local = {
        COPY: model_bytes(models / "Discv5CopyImage.lean", "x86_64"),
        LOAD_BE: model_bytes(models / "Discv5LoadBEImage.lean", "x86_64Bytes"),
    }
    for actual, expected, length in ((body, expected_body, EXTENT), (local[COPY], expected_copy, 9),
                                     (local[LOAD_BE], expected_load_be, 26)):
        demand(len(actual) == length and (expected is None or actual == expected),
               "the requirements and loaded image have different instruction bytes")
    demand(expected_protocol is None or expected_protocol == {
        "name": "protocol", "site": PROTOCOL_SITE, "offset": PROTOCOL_OFFSET, "bytes": PROTOCOL,
    }, "the requirements and loaded image have different protocol data")
    with SEND["GCM"]["crypto_checkers"](crypto):
        upstream = runpy.run_path(str(crypto / "tests/runner/check_aes128_ctr_linked_images.py"))
    expected = SEND["aes_reference"](crypto, upstream)
    digest = ARM["digest"]
    report = {}
    for system in SEND["RELOCATIONS"]:
        target = f"{system}-x86_64"
        folder = build / target
        archive = folder / "libasm-discv5.a"
        obj, aes_obj = folder / "discv5.o", folder / "crypto-aes.o"
        aes_symbol = SEND["symbol_name"](system, AES)
        demand(subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines().count(obj.name) == 1
               and subprocess.check_output(["llvm-ar", "p", archive, obj.name]) == obj.read_bytes(),
               f"{archive}: ambiguous or different decoder object")
        undefined = ["llvm-nm", "--undefined-only", "--format=just-symbols"]
        demand(subprocess.check_output([*undefined, obj], text=True).splitlines().count(aes_symbol) == 1
               and not subprocess.check_output([*undefined, aes_obj]),
               f"{target}: missing CTR import or unexpected AES dependency")
        actual = upstream["native_image"](aes_obj, target, expected, "llvm-nm", "llvm-objdump")
        origin = actual["ctr"][0]
        demand({name: (address - origin, data) for name, (address, data) in actual.items()} == expected,
               f"{aes_obj}: modeled AES images differ")
        record = {
            "profile": f"{system}-sysv-amd64-position-independent-core-imported-call",
            "symbol": SYMBOL, "nativeSymbol": decoder_symbol(system),
            "loadMapping": "pc = linked symbol address + image loader slide + instruction offset",
            "dependencySHA256": digest(aes_obj),
        }
        for kind in ("archive", "runner", "node"):
            is_object = kind == "archive"
            path = obj if is_object else folder / (kind + (".exe" if system == "windows" else ""))
            image = ARM["Text"](path, system)
            bound = bind_decoder(image, body, is_object)
            bound["localBindings"] = {
                site: {"instruction": bound["calls"][site]["address"],
                       "destination": bound["calls"][site]["destination"]}
                for site, name in CALLS.items() if name != AES
            }
            bound["sha256"] = digest(archive if is_object else path)
            placed = [(int(bound["address"], 16), len(body)), (int(bound["protocolAddress"], 16), len(PROTOCOL))]
            for name, data in local.items():
                address = image.address(name)
                demand(image.read(address, len(data)) == data, f"{path}: {name} differs from the proved image")
                placed.append((address, len(data)))
                bound[name] = hex(address)
            if is_object:
                bound["objectSHA256"] = digest(obj)
                demand(not any(at <= loc < at + size
                               for loc, _, _ in TOOLS["text_relocations"](path, image.section)
                               for at, size in placed[1:]),
                       f"{path}: unexpected relocation in the protocol or local callee")
            else:
                ctr_base = image.address(aes_symbol)
                bound["ctrBase"] = hex(ctr_base)
                for name, (offset, data) in expected.items():
                    address = ctr_base + offset
                    demand(image.read(address, len(data)) == data, f"{path}: linked AES {name} differs")
                    if name != "literals":
                        native = SEND["symbol_name"](system, upstream["ROUTINES"][name][0])
                        demand(image.address(native) == address, f"{path}: wrong AES {name} entry")
                    placed.append((address, len(data)))
                ordered = sorted(placed)
                demand(all(at + size <= next_at for (at, size), (next_at, _) in zip(ordered, ordered[1:])),
                       f"{path}: linked spans overlap")
                for address, size in ordered:
                    TOOLS["check_linked_mapping"](path, system, address, size)
            record[kind] = bound
        report[target] = record
    return report


def receipt_site(row, site):
    return row["calls"].get(site, row["calls"].get(str(site)))


def check_receipt(target, record):
    system = target.removesuffix("-x86_64")
    demand(system in SEND["RELOCATIONS"] and target == f"{system}-x86_64"
           and record["profile"] == f"{system}-sysv-amd64-position-independent-core-imported-call"
           and record["symbol"] == SYMBOL and record["nativeSymbol"] == decoder_symbol(system),
           f"{target}: packet decoder image or ABI differs")
    for kind in ("archive", "runner", "node"):
        row = record[kind]
        base = int(row["address"], 16)
        local = {int(site): binding for site, binding in row["localBindings"].items()}
        demand(row["length"] == EXTENT and set(map(int, row["calls"])) == set(CALLS)
               and set(local) == {site for site, name in CALLS.items() if name != AES}
               and row["protocolAddress"] == hex(base + PROTOCOL_OFFSET),
               f"{target}/{kind}: wrong extent, call sites, or protocol address")
        for site, symbol in CALLS.items():
            edge = receipt_site(row, site)
            encoding = bytes.fromhex(edge["encoding"])
            delta = SEND["displacement"](encoding)
            demand(edge["address"] == hex(base + site), f"{target}/{kind}: wrong instruction address")
            if symbol != AES:
                demand(local[site] == {"instruction": edge["address"], "destination": row[symbol]}
                       and edge["destination"] == row[symbol],
                       f"{target}/{kind}: wrong local binding for {symbol}")
            if kind == "archive" and (symbol == AES or system != "linux"):
                demand(encoding == SEND["PLACEHOLDER"] and tuple(edge["relocation"]) == (
                    SEND["RELOCATIONS"][system], SEND["relocation_name"](system, symbol)),
                    f"{target}: wrong relocation for {symbol}")
            else:
                expected = row["ctrBase"] if symbol == AES else row[symbol]
                demand(edge["destination"] == expected == hex(base + site + 5 + delta),
                       f"{target}/{kind}: wrong branch destination for {symbol}")


def lean_bindings(record):
    examples = [
        "example : Discv5.PacketDecode.X86_64.decode Discv5.PacketDecode.X86_64.archiveTemplate "
        "Discv5.PacketDecode.X86_64.protocolSite = some Discv5.PacketDecode.X86_64.locateProtocol "
        ":= by decide +kernel",
    ]
    for kind in ("runner", "node"):
        row = record[kind]
        args = " ".join(f"{address}#64" for address in (
            row["address"], row[COPY], row["ctrBase"], row[LOAD_BE]))
        words = ", ".join(
            f'{int.from_bytes(bytes.fromhex(receipt_site(row, site)["encoding"])[1:], "little"):#x}'
            for site in CALLS)
        examples.append(
            f"example : Discv5.PacketDecode.X86_64.Relocations {args} ⟨{words}⟩ := by"
            " constructor <;> decide +kernel")
    return examples


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("crypto", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.crypto), indent=2))
