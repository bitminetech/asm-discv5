"""Match the discv5 curve calls and their pinned asm-crypto executable images."""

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
CALLERS = (
    ("discv5_enr_decode", "decompress"),
    ("discv5_enr_decode", "verify"),
    ("discv5_derive_keys", "ecdh"),
    ("discv5_id_sign", "sign"),
    ("discv5_id_verify", "verify"),
    ("discv5_record_build", "sign"),
    ("discv5_init", "public_key"),
    ("discv5_init", "decompress"),
    ("discv5_on_whoareyou", "public_key"),
)
# Offsets are relative to the caller. RISC-V CALL_PLT relaxation changes the final sites.
SITES = {
    "arm64": [(i, i) for i in (0x3dc, 0x478, 0x58, 0x88, 0x90, 0xb8, 0x40, 0x64, 0x68)],
    "x86_64": [(i, i) for i in (0x3ba, 0x46e, 0x45, 0x89, 0x94, 0xce, 0x30, 0x59, 0x60)],
    "riscv64": ((0x376, 0x356), (0x412, 0x3da), (0x48, 0x48), (0x78, 0x64), (0x84, 0x70),
                (0xbe, 0xa6), (0x40, 0x3c), (0x62, 0x56), (0x6e, 0x66)),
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
    expected.update((isa, "discv5_on_whoareyou.draw") for isa in SITES)
    expected.update((isa, f"discv5_id_sign.{layout}") for isa in SITES for layout in LAYOUTS[isa])
    expected.add(("riscv64", "discv5_id_sign.archive"))
    expected.update((isa, f"discv5_id_sign.{system}.archive")
                    for isa in ("arm64", "x86_64") for system in TYPES[isa])
    require(set(result) == expected, "wrong signing image inventory")
    return result


def address(table, system, name):
    prefix = "_" if system == "macos" and name not in ("discv5_record_build", "discv5_on_whoareyou") else ""
    return TOOLS["symbol_address"](table, prefix + name)


def check_riscv_sign_object(archive, table, base, text, relocs, expected):
    start = address(table, "linux", "discv5_id_sign")
    off = start - base
    require(len(expected) == 164 and off >= 0 and text[off:off + 164] == expected,
            f"{archive}: wrong RISC-V IDSign object or fetch padding")
    literal = b"discovery v5 identity proof"
    require(off >= 0x1a8 and text[off - 0x1a8:off - 0x1a8 + len(literal)] == literal,
            f"{archive}: wrong IDSign domain in object")
    # Resolve local labels by address. The assembler can renumber temporary symbols.
    actual = []
    for pc, kind, target in relocs:
        if start <= pc < start + 162:
            if kind in ("R_RISCV_PCREL_HI20", "R_RISCV_PCREL_LO12_I", "R_RISCV_BRANCH"):
                target = TOOLS["symbol_address"](table, target) - start
            actual.append((pc - start, kind, target))
    wanted = [(0x24, "R_RISCV_PCREL_HI20", -0x1a8),
              (0x28, "R_RISCV_PCREL_LO12_I", 0x24), (0x82, "R_RISCV_BRANCH", 0x88)]
    calls = (0x2e, 0x3c, 0x4a, 0x58, 0x6a, 0x78)
    names = ("discv5_copy",) * 4 + ("discv5_hash", SIGN)
    wanted.extend((pc, "R_RISCV_CALL_PLT", name) for pc, name in zip(calls, names, strict=True))
    wanted.extend((pc, "R_RISCV_RELAX", "*ABS*") for pc in (0x24, 0x28, *calls))
    require(sorted(actual) == sorted(wanted), f"{archive}: wrong IDSign relocations")


def check_sign_object(archive, isa, system, table, base, text, relocs, expected):
    start = address(table, system, "discv5_id_sign")
    off = start - base
    size = 184 if isa == "arm64" else 171
    require(len(expected) == size and off >= 0 and text[off:off + size] == expected,
            f"{archive}: wrong {isa} IDSign object")
    sites, delta = LOCAL[isa]
    literal = b"discovery v5 identity proof"
    pos = off + delta
    require(pos >= 0 and text[pos:pos + len(literal)] == literal, f"{archive}: wrong IDSign domain")
    kind = TYPES[isa][system]
    addend = int(isa == "x86_64")
    target = ("_" if system == "macos" else "") + SIGN
    if isa == "x86_64" and system == "linux":
        target += "-0x4"
    wanted = [(SITES[isa][3][0] + addend, kind, target)]
    if system == "windows" or (isa, system) == ("x86_64", "macos"):
        names = ("discv5_copy",) * 4 + ("discv5_hash",)
        wanted.extend((pc + addend, kind, name) for pc, name in zip(sites, names, strict=True))
    if (isa, system) == ("x86_64", "macos"):
        wanted.append((38, "X86_64_RELOC_SIGNED", "_discv5_packet_encode"))
        displacement = int.from_bytes(expected[38:42], "little", signed=True)
        require(address(table, system, "discv5_packet_encode") + displacement == start + delta,
                f"{archive}: wrong IDSign domain relocation")
    actual = [(pc - start, kind, name) for pc, kind, name in relocs if start <= pc < start + size]
    require(sorted(actual) == sorted(wanted), f"{archive}: wrong {isa} IDSign relocations")


def archive_calls(archive, isa, system, models):
    section = "__text" if system == "macos" else ".text"
    members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
    require(members.count("discv5.o") == 1, f"{archive}: ambiguous core member")
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "discv5.o"
        obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
        table = subprocess.check_output(["llvm-nm", "--defined-only", obj], text=True)
        relocs = TOOLS["text_relocations"](obj, section)
        base, text = TOOLS["text_bytes"](obj, section)
    if isa == "riscv64":
        check_riscv_sign_object(archive, table, base, text, relocs, models[isa, "discv5_id_sign.archive"])
    else:
        check_sign_object(archive, isa, system, table, base, text, relocs,
                          models[isa, f"discv5_id_sign.{system}.archive"])
    required = []
    placeholder = {"x86_64": "e800000000", "arm64": "00000094", "riscv64": "97000000e7800000"}[isa]
    for (name, op), (site, _) in zip(CALLERS, SITES[isa], strict=True):
        target = ("_" if system == "macos" else "") + "crypto_secp256k1_" + op
        if isa == "x86_64" and system == "linux":
            target += "-0x4"
        pc = address(table, system, name) + site
        off = pc - base
        require(off >= 0 and text[off:off + len(placeholder) // 2].hex() == placeholder,
                f"{archive}: unexpected curve call at {pc:#x}")
        required.append((pc + int(isa == "x86_64"), TYPES[isa][system], target))
        if isa == "riscv64":
            require(relocs.count((pc, "R_RISCV_RELAX", "*ABS*")) == 1, f"{archive}: missing relaxation")
    require(sorted(r for r in relocs if "crypto_secp256k1_" in r[2]) == sorted(required),
            f"{archive}: curve relocations differ")
    return required


def bind_curve(binary, isa, read, syms, images, pool, constants, bound):
    import check_secp256k1_projective_linked_images as point
    import check_secp256k1_point_affine_linked_images as affine

    def bind(name, targets, offsets=(), registers=(), tables=()):
        raw, pc = images[name], syms[name]
        if isa == "riscv64":
            suffix = bytes.fromhex("0100" if name == "crypto_secp256k1_mod_sub" else "1300")
            require(read(pc + len(raw), 2) == suffix, f"{binary}: wrong {name} fetch suffix")
            bound[name]["fetchSuffix"] = suffix.hex()
        code = point.chunks(binary, pc, raw, isa, "llvm-objdump")
        calls = point.calls(code, pc, isa)
        require([target for _, target in calls] == [syms[t] for t in targets],
                f"{binary}: wrong {name} child targets")
        literals = []
        for site, reg, table in zip(offsets, registers, tables, strict=True):
            address = point.literal_address(isa, raw, pc, site, reg)
            delta = address - pool
            require(0 <= delta and constants[delta:delta + len(table)] == table,
                    f"{binary}: {name} literal at {site:#x} misses the checked constant pool")
            literals.append((site, address))
        bound[name].update(calls=calls, literals=literals)

    for op in ("public_key", "ecdh", "decompress", "lift_x", "mul", "double", "add"):
        name = point.entry_symbol(op)
        require(len(images[name]) == point.SIZES[op][isa], f"{binary}: wrong {name} extent")
        tables = point.tables_for(op)
        regs = point.REGS[isa]
        if op == "lift_x":
            regs = point.LIFT_LITERALS[isa][1]
        elif op in ("public_key", "ecdh"):
            regs = point.PUBLIC_SITES[isa][1]
        bind(name, point.children_of(op), point.literal_sites(op, isa), regs[:len(tables)], tables)
    bind(affine.ENTRY, [affine.POW] + [affine.MUL] * 3,
         affine.LITERALS[isa], affine.REGS[isa], affine.TABLES)
    bind(affine.POW, [affine.MUL] * 2)
    for name in point.LEAVES:
        bind(name, ())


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
    bind_curve(binary, isa, read, syms, images, pool, constants, bound)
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
    for (name, op), (_, site) in zip(CALLERS, SITES[isa], strict=True):
        pc = address(table, system, name) + site
        insn = read(pc, 5 if isa == "x86_64" else 4)
        dest = syms[signer.PREFIX + op]
        require(key.call_target(isa, insn, 0, pc) == dest, f"{binary}: {name} misses {op}")
        edges = bound.setdefault(name, {"curveCalls": {}})["curveCalls"]
        edges[op] = {"site": pc, "instruction": insn.hex(), "target": dest}
    caller = "discv5_on_whoareyou"
    gate = models[isa, caller + ".draw"]
    site = bound[caller]["curveCalls"]["public_key"]["site"]
    resume = site + (5 if isa == "x86_64" else 4)
    require(read(resume, len(gate)) == gate, f"{binary}: invalid ephemeral rejection branch")
    bound[caller].update(drawReturn=resume, drawBranch=gate.hex())
    layout = ("windows" if system == "windows" else system + "Node" if binary.stem == "node"
              else "linuxRunner" if isa == "riscv64" else "unixRunner")
    caller = "discv5_id_sign"
    start = address(table, system, caller)
    if isa == "riscv64":
        expected_pc = {"linuxNode": 0x42160, "linuxRunner": 0x463a0}[layout]
        require(start == expected_pc, f"{binary}: wrong IDSign load address")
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
                 "relocations": archive_calls(archive, isa, system, models)}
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
