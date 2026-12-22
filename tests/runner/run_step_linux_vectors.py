"""Compare Linux Step state, actions, status and context against the Lean fixtures."""

import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}
SECTIONS = ["init", "status", "state prefix", "tables", "actions", "action tail",
            "guard bytes", "rejected scratch", "context"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="directory containing linux-<isa> object directories")
    parser.add_argument("--qemu-bin", type=Path, help="directory containing qemu-aarch64 and qemu-riscv64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        vectors = root / "Step.bin"
        subprocess.run(["lean", "--tstack=400000", "-DwarningAsError=true", "--run",
                        HERE / "lean/StepVectors.lean", vectors], cwd=HERE.parents[1] / "lean", check=True)
        if vectors.stat().st_size != 152 + 21 * 3480:
            raise ValueError("incomplete step fixtures")
        for isa, machine in TARGETS.items():
            source = args.build.resolve() / f"linux-{isa}"
            binary = root / isa
            subprocess.run(["clang", f"--target={machine}-linux-gnu", "-O2", "-ffreestanding",
                            "-fno-builtin", "-fno-stack-protector", "-fno-pie", "-static", "-nostdlib",
                            "-fuse-ld=lld", "-Wl,-e,_start", HERE / "step_vectors.c", source / "discv5.o",
                            *sorted(source.glob("crypto-*.o")), source / "rlp.o", "-o", binary],
                           cwd=root, check=True)
            qemu = f"qemu-{machine}"
            command = [] if isa == "x86_64" else [args.qemu_bin / qemu if args.qemu_bin else qemu]
            result = subprocess.run([*command, binary])
            case, field = divmod(result.returncode, 10)
            if 0 <= case < 21 and 1 <= field <= len(SECTIONS):
                raise ValueError(f"{isa} step case {case} differs in {SECTIONS[field-1]}")
            result.check_returncode()
            print(f"PASS linux/{isa} 21 Step cases")


if __name__ == "__main__":
    main()
