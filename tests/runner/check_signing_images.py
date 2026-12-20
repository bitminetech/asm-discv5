"""Match the discv5 signing calls and their pinned asm-crypto executable images."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TOOLS = runpy.run_path(str(ROOT / "tests/runner/check_byte_helper_images.py"))
PIN = "8d5954e13d12a42427acdfe4004679ca1c569168"
SIGN = "crypto_secp256k1_sign"
CALLERS = ("discv5_id_sign", "discv5_record_build")
# Each pair gives the start of the call instruction in the archive and final link.
SITES = {
    "arm64": ((136, 136), (184, 184)),
    "x86_64": ((137, 137), (206, 206)),
    "riscv64": ((120, 100), (190, 166)),
}
TYPES = {
    "arm64": {"linux": "R_AARCH64_CALL26", "macos": "ARM64_RELOC_BRANCH26",
              "windows": "IMAGE_REL_ARM64_BRANCH26"},
    "x86_64": {"linux": "R_X86_64_PLT32", "macos": "X86_64_RELOC_BRANCH",
               "windows": "IMAGE_REL_AMD64_REL32"},
    "riscv64": {"linux": "R_RISCV_CALL_PLT"},
}
IMAGES = {SIGN, "crypto_secp256k1_verify", "crypto_secp256k1_public_key", "crypto_secp256k1_ecdh",
          "crypto_secp256k1_decompress", "crypto_hmac_key", "crypto_hmac_finish", "crypto_hmac_sha256",
          "crypto_sha256"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


LAYOUTS = {
    isa: (("linuxNode", "linuxRunner") if isa == "riscv64" else
          ("linuxNode", "unixRunner", "macosNode", "windows"))
    for isa in SITES
}
LOCAL = {
    "arm64": ((64, 76, 88, 100, 120), -0x198),
    "x86_64": ((47, 63, 79, 95, 118), -0x1f8),
    "riscv64": ((46, 56, 66, 76, 90), -0x170),
}


def read_models(path):
    result = {}
    for line in path.read_text().splitlines():
        isa, name, *data = line.split()
        require((isa, name) not in result and data, f"duplicate or empty model {isa}/{name}")
        result[isa, name] = bytes(map(int, data))
    expected = {(isa, name) for isa in SITES for name in IMAGES}
    expected.update((isa, f"discv5_id_sign.{layout}") for isa in SITES for layout in LAYOUTS[isa])
    require(set(result) == expected, "wrong signing image inventory")
    return result


def address(table, system, name):
    prefix = "_" if system == "macos" and name != "discv5_record_build" else ""
    return TOOLS["symbol_address"](table, prefix + name)


def archive_calls(archive, isa, system):
    section = "__text" if system == "macos" else ".text"
    target = ("_" if system == "macos" else "") + SIGN
    if isa == "x86_64" and system == "linux":
        target += "-0x4"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    require(members.count("discv5.o") == 1, f"{archive}: ambiguous core member")
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        table = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        relocs = TOOLS["text_relocations"](obj, section)
        base, text = TOOLS["text_bytes"](obj, section)
    required = []
    placeholder = {"x86_64": "e800000000", "arm64": "00000094", "riscv64": "97000000e7800000"}[isa]
    for name, (site, _) in zip(CALLERS, SITES[isa], strict=True):
        pc = address(table, system, name) + site
        off = pc - base
        require(off >= 0 and text[off:off + len(placeholder) // 2].hex() == placeholder,
                f"{archive}: unexpected signing call at {pc:#x}")
        required.append((pc + int(isa == "x86_64"), TYPES[isa][system], target))
        if isa == "riscv64":
            require(relocs.count((pc, "R_RISCV_RELAX", "*ABS*")) == 1, f"{archive}: missing relaxation")
    require(sorted(r for r in relocs if SIGN in r[2]) == sorted(required),
            f"{archive}: signing relocations differ")
    return required


def linked(binary, isa, system, models, source, signer, hmac, key, finish):
    syms = signer.symbols(binary)
    table = subprocess.check_output(["llvm-nm", "--defined-only", binary], text=True)
    images = {name: models[isa, name] for name in IMAGES}
    images.update(signer.child_images(source, isa))

    def read(pc, size):
        return signer.executable(binary, system, isa, pc, size)

    bound = {}
    for name, code in images.items():
        if name not in syms:
            syms[name] = address(table, system, name)
        pc = syms[name]
        require(pc % 16 == 0 and read(pc, len(code)) == code, f"{binary}: different image at {name}")
        bound[name] = {"entry": pc, "size": len(code), "sha256": sha256(code).hexdigest()}
    pool = syms[signer.PREFIX + "public_key"] + signer.PUBLIC_SITES[isa][4]
    constants = signer.constants()
    require(read(pool, len(constants)) == constants, f"{binary}: curve constants differ")
    for op in ("sign", "verify"):
        name = signer.PREFIX + op
        pc = syms[name]
        body = images[name][:signer.SIZES[op][isa]]
        instructions = signer.chunks(binary, pc, body, isa, "llvm-objdump")
        signer.literal_references(isa, op, pc, instructions, pool)
        calls = signer.calls(instructions, pc, isa)
        require([dest for _, dest in calls] == [syms[s] for s in signer.expected_calls(op, isa)],
                f"{binary}: incorrect {op} destinations")
        bound[name]["calls"] = calls
    sites, suffix = hmac.layout(source, isa)
    hmac.verify_entry(isa, syms[signer.HMAC], images[signer.HMAC], key.modeled(source, isa, "entry"),
                      suffix, sites, syms)
    for helper, positions in ((key.KEY, [key.CALL_AT[isa]]),
                              (finish.FINISH, finish.layout(source, isa, "linux", "")[0])):
        for site in positions:
            require(key.call_target(isa, images[helper], site, syms[helper]) == syms["crypto_sha256"],
                    f"{binary}: incorrect SHA-256 destination in {helper}")
    for name, (_, site) in zip(CALLERS, SITES[isa], strict=True):
        pc = address(table, system, name) + site
        insn = read(pc, 5 if isa == "x86_64" else 4)
        require(key.call_target(isa, insn, 0, pc) == syms[SIGN], f"{binary}: {name} misses signer")
        bound[name] = {"site": pc, "instruction": insn.hex(), "target": syms[SIGN]}
    layout = ("windows" if system == "windows" else system + "Node" if binary.stem == "node"
              else "linuxRunner" if isa == "riscv64" else "unixRunner")
    caller = CALLERS[0]
    start = address(table, system, caller)
    wrapper = models[isa, f"{caller}.{layout}"]
    require(read(start, len(wrapper)) == wrapper, f"{binary}: different IDSign wrapper or fetch padding")
    offsets, delta = LOCAL[isa]
    literal = b"discovery v5 identity proof"
    require(read(start + delta, len(literal)) == literal, f"{binary}: wrong IDSign domain separator")
    calls = {}
    for site, name in zip(offsets, ["discv5_copy"] * 4 + ["discv5_hash"], strict=True):
        target = key.call_target(isa, wrapper, site, start)
        require(target == TOOLS["symbol_address"](table, name), f"{binary}: wrong {name} call at {site}")
        calls[site] = target
    bound[caller].update(entry=start, layout=layout, localCalls=calls, domain=start + delta,
                         sha256=sha256(wrapper).hexdigest(), size=len(wrapper))
    return {"executable": sha256(binary.read_bytes()).hexdigest(), "symbols": bound}


def check(build, source, models, isa):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True).strip()
    require(git("rev-parse", "HEAD") == PIN and not git("status", "--porcelain", "--untracked-files=all"),
            "the supplier must be at the clean reviewed pin")
    require((ROOT / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-crypto {PIN}") == 1,
            "the crypto build pin differs")
    sys.path.insert(0, str(source / "tests/runner"))
    import check_secp256k1_sign_linked_images as signer
    import check_hmac_entry_linked_images as hmac
    import check_hmac_key_linked_images as key
    import check_hmac_finish_linked_images as finish
    records = {}
    for system in TYPES[isa]:
        directory = build / f"{system}-{isa}"
        archive = directory / "libasm-discv5.a"
        entry = {"archive": sha256(archive.read_bytes()).hexdigest(),
                 "relocations": archive_calls(archive, isa, system)}
        for exe in ("node", "runner"):
            binary = directory / (exe + (".exe" if system == "windows" else ""))
            entry[exe] = linked(binary, isa, system, models, source, signer, hmac, key, finish)
        records[directory.name] = entry
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("isa", choices=SITES)
    args = parser.parse_args()
    print(json.dumps(check(args.build.resolve(), args.source.resolve(), read_models(args.images), args.isa),
                     sort_keys=True))
