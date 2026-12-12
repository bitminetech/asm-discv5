"""Verify the ARM64 packet decoder and its linked Copy, LoadBE, and CTR images."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess

SEND = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_arm64_images.py")))
AES = SEND["AES"]
AES_NATIVE_PIN = SEND["AES_NATIVE_PIN"]
RELOCATIONS = SEND["RELOCATIONS"]
ROOT = SEND["ROOT"]
TOOLS = SEND["TOOLS"]
Text = SEND["Text"]
aes_reference = SEND["aes_reference"]
call_image = SEND["call_image"]
check_crypto_source = SEND["check_crypto_source"]
digest = SEND["digest"]
words = SEND["words"]

SYMBOL = "discv5_packet_decode"
COPY = "discv5_copy"
LOAD_BE = "discv5_load_be"
CALLS = {
    152: COPY, 172: AES, 256: COPY, 352: COPY, 364: COPY, 428: COPY,
    464: COPY, 476: LOAD_BE, 556: COPY, 572: COPY, 588: COPY, 604: COPY,
}
PROTOCOL_OFFSET = 0x5D0
PROTOCOL = b"discv5"
EXTENT = 644
CTR_PACKET_ARM64 = {
    **SEND["CTR_ARM64"], "offset": 172,
    "referenceTheorem": "Discv5.PacketDecode.unmasked_agrees",
}
LOCAL_CALLS = [{"function": target, "offset": at} for at, target in CALLS.items() if target != AES]
LOCAL_DATA = [{"name": "protocol", "site": 184, "view": "Discv5.PacketDecode.ARM64.protocolImage"}]


def check_target(folder, os_name, body, local, aes, aes_images):
    target = f"{os_name}-arm64"
    archive = folder / "libasm-discv5.a"
    obj = folder / "discv5.o"
    dep = folder / "crypto-aes.o"
    if subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines().count("discv5.o") != 1:
        raise ValueError(f"{archive}: expected exactly one discv5.o member")
    if subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]) != obj.read_bytes():
        raise ValueError(f"{archive}: archive member differs from the checked object")
    native_symbol = f"_{SYMBOL}" if os_name == "macos" else SYMBOL
    native_ctr = f"_{AES}" if os_name == "macos" else AES
    undefined = subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True)
    if undefined.splitlines().count(native_ctr) != 1:
        raise ValueError(f"{obj}: expected one unresolved public CTR dependency")
    if subprocess.check_output(["llvm-nm", "--undefined-only", "--format=just-symbols", dep]):
        raise ValueError(f"{dep}: AES object contains unexplained undefined symbols")
    if aes["native_image"](dep, target, aes_images, "llvm-nm", "llvm-objdump") != aes_images:
        raise ValueError(f"{dep}: AES object disagrees with the proved dependency")

    result = {
        "profile": f"{os_name}-aapcs64-position-independent-core-imported-call",
        "symbol": SYMBOL, "nativeSymbol": native_symbol,
        "loadMapping": "pc = linked symbol address + image loader slide + instruction offset",
        "dependencySHA256": digest(dep),
    }
    for artifact in ("archive", "runner", "node"):
        is_object = artifact == "archive"
        path = obj if is_object else folder / (artifact + (".exe" if os_name == "windows" else ""))
        image = Text(path, os_name)
        start = image.address(native_symbol)
        protocol = start + PROTOCOL_OFFSET
        report = call_image(image, native_symbol, body, CALLS, archive=is_object)
        report.update(sha256=digest(archive if is_object else path), protocolAddress=hex(protocol))
        if is_object:
            report["objectSHA256"] = digest(path)
        report["localBindings"] = {
            site: {"instruction": report["sites"][site]["address"], "destination": hex(image.address(name))}
            for site, name in CALLS.items() if name != AES
        }
        result[artifact] = report
        if image.read(protocol, len(PROTOCOL)) != PROTOCOL:
            raise ValueError(f"{path}: decoder protocol literal differs")
        placed = [(start, len(body)), (protocol, len(PROTOCOL))]
        for name, data in local.items():
            address = image.address(name)
            if image.read(address, len(data)) != data:
                raise ValueError(f"{path}: {name} differs from the proved image")
            placed.append((address, len(data)))
        if is_object:
            if any(protocol <= loc < protocol + len(PROTOCOL)
                   for loc, _, _ in TOOLS["text_relocations"](path, image.section)):
                raise ValueError(f"{path}: unexpected relocation in the protocol literal")
        else:
            dependency = image.address(native_ctr)
            report["ctrBase"] = hex(dependency)
            for name, (offset, data) in aes_images.items():
                address = dependency + offset
                if name != "literals":
                    label = native_ctr if name == "ctr" else aes["ROUTINES"][name][0]
                    if image.address(label) != address:
                        raise ValueError(f"{path}: linked CTR {name} entry differs")
                if image.read(address, len(data)) != data:
                    raise ValueError(f"{path}: linked CTR {name} bytes differ")
                placed.append((address, len(data)))
            for address, size in placed:
                TOOLS["check_linked_mapping"](path, os_name, address, size)
        placed.sort()
        if any(at + length > after for (at, length), (after, _) in zip(placed, placed[1:])):
            raise ValueError(f"{path}: checked linked images overlap")
    return result


def check(build, crypto, root=ROOT, expected_body=None, expected_copy=None, expected_load_be=None,
          expected_protocol=None):
    check_crypto_source(crypto)
    if (root / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-crypto {AES_NATIVE_PIN}") != 1:
        raise ValueError("decoder native AES dependency pin differs")
    body = words(root / "lean/Models/Discv5PacketDecodeARM64.lean", "words", replace_calls=True)
    copy = words(root / "lean/Models/Discv5CopyImage.lean", "arm64")
    load_be = words(root / "lean/Models/Discv5LoadBEImage.lean", "arm64Words")
    for actual, expected, length in [(body, expected_body, EXTENT), (copy, expected_copy, 48),
                                     (load_be, expected_load_be, 32)]:
        if len(actual) != length or expected is not None and actual != expected:
            raise ValueError("the requirements and loaded image have different instruction bytes")
    if expected_protocol is not None and expected_protocol != {
        "name": "protocol", "site": LOCAL_DATA[0]["site"], "offset": PROTOCOL_OFFSET, "bytes": PROTOCOL,
    }:
        raise ValueError("the requirements and loaded image have different protocol data")
    aes, aes_images = aes_reference(crypto)
    return {f"{os}-arm64": check_target(build / f"{os}-arm64", os, body,
                                        {COPY: copy, LOAD_BE: load_be}, aes, aes_images)
            for os in RELOCATIONS}


def receipt_site(record, offset):
    return record["sites"].get(offset, record["sites"].get(str(offset)))


def check_receipt(target, record):
    os_name = target.removesuffix("-arm64")
    if target != f"{os_name}-arm64" or os_name not in RELOCATIONS:
        raise ValueError(f"{target}: unknown ARM64 packet decoder target")
    if record["profile"] != f"{os_name}-aapcs64-position-independent-core-imported-call":
        raise ValueError(f"{target}: packet decoder ABI differs")
    for kind in ("archive", "runner", "node"):
        row = record[kind]
        entry = int(row["address"], 16)
        if entry % 4 or row["length"] != EXTENT or set(map(int, row["sites"])) != set(CALLS):
            raise ValueError(f"{target}/{kind}: wrong decoder alignment, extent, or call sites")
        if row["protocolAddress"] != hex(entry + PROTOCOL_OFFSET):
            raise ValueError(f"{target}/{kind}: wrong protocol address")
        local = {int(at): binding for at, binding in row["localBindings"].items()}
        if set(local) != {at for at, name in CALLS.items() if name != AES}:
            raise ValueError(f"{target}/{kind}: wrong local call sites")
        for offset, symbol in CALLS.items():
            site = receipt_site(row, offset)
            pc = entry + offset
            if site["address"] != hex(pc) or (symbol != AES and local[offset]["instruction"] != hex(pc)):
                raise ValueError(f"{target}/{kind}: wrong instruction address for {symbol}")
            if kind == "archive" and (symbol == AES or os_name == "windows"):
                name = "_" + symbol if os_name == "macos" else symbol
                if tuple(site["relocation"]) != (RELOCATIONS[os_name], name):
                    raise ValueError(f"{target}: wrong decoder archive relocation for {symbol}")
                continue
            word = int.from_bytes(bytes.fromhex(site["encoding"]), "little")
            imm = word & 0x3ffffff
            destination = pc + 4 * (imm - (1 << 26) if imm >= 1 << 25 else imm)
            bound = row["ctrBase"] if symbol == AES else local[offset]["destination"]
            if word >> 26 != 37 or site["destination"] != hex(destination) or bound != hex(destination):
                raise ValueError(f"{target}/{kind}: wrong decoder destination for {symbol}")


def lean_bindings(record):
    examples = [
        "example : Arm64.decode ((Discv5.PacketDecode.ARM64.words "
        "Discv5.PacketDecode.ARM64.objectCalls)[46]!) = some (.adr false .x16 "
        "(Discv5.PacketDecode.ARM64.protocolOffset - 184#64)) := by decide +kernel",
    ]
    for kind in ("runner", "node"):
        row = record[kind]
        args = " ".join(f"{a}#64" for a in (
            row["address"], receipt_site(row, 152)["destination"],
            receipt_site(row, 172)["destination"], receipt_site(row, 476)["destination"]))
        encodings = ", ".join(
            f'{int.from_bytes(bytes.fromhex(receipt_site(row, at)["encoding"]), "little"):#x}#32'
            for at in CALLS)
        examples.append(
            f"example : Discv5.PacketDecode.ARM64.Relocations {args} ⟨{encodings}⟩ := by"
            " constructor <;> decide +kernel")
    return examples


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--crypto", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.crypto), indent=2))
