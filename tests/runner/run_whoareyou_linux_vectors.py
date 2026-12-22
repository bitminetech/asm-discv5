"""Compare Linux WHOAREYOU state and action bytes to the pinned Lean reference."""

import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}
SECTIONS = ["state header", "session", "request", "queue header", "action header", "packet"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="directory containing linux-<isa> object directories")
    parser.add_argument("--qemu-bin", type=Path, help="directory containing qemu-aarch64 and qemu-riscv64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        vectors = root / "Who.bin"
        subprocess.run(["lean", "--tstack=400000", "-DwarningAsError=true", "--run",
                        HERE / "lean/WhoareyouVectors.lean", vectors], cwd=HERE.parents[1] / "lean", check=True)
        if vectors.stat().st_size != 8 * (245392 * 2 + 65536 + 2048 * 2):
            raise ValueError("incomplete WHOAREYOU fixtures")
        for isa, machine in TARGETS.items():
            source = args.build.resolve() / f"linux-{isa}"
            # Expose the local entry in a temporary object, leaving the built object intact.
            obj = root / f"who-{isa}.o"
            binary = root / isa
            subprocess.run(["llvm-objcopy", "--globalize-symbol=discv5_on_whoareyou",
                            source / "discv5.o", obj], check=True)
            subprocess.run(["clang", f"--target={machine}-linux-gnu", "-O2", "-ffreestanding",
                            "-fno-builtin", "-fno-stack-protector", "-fno-pie", "-static", "-nostdlib",
                            "-fuse-ld=lld", "-Wl,-e,_start", HERE / "whoareyou_vectors.c", obj,
                            *sorted(source.glob("crypto-*.o")), source / "rlp.o", "-o", binary],
                           cwd=root, check=True)
            qemu = f"qemu-{machine}"
            command = [] if isa == "x86_64" else [args.qemu_bin / qemu if args.qemu_bin else qemu]
            result = subprocess.run([*command, binary])
            case, field = divmod(result.returncode, 10)
            if 0 <= case < 8 and 1 <= field <= len(SECTIONS):
                raise ValueError(f"{isa} WHOAREYOU case {case} differs in {SECTIONS[field-1]}")
            result.check_returncode()
            print(f"PASS linux/{isa} 8 WHOAREYOU cases")


if __name__ == "__main__":
    main()
