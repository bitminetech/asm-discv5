"""Compare Linux datagram dispatch with the Lean decode and selected assembly handler."""

import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = {"x86_64": "x86_64", "arm64": "aarch64", "riscv64": "riscv64"}
SECTIONS = ["endpoint", "packet", "decoded header", "state", "actions", "message"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="directory containing linux-<isa> object directories")
    parser.add_argument("fixtures", type=Path, help="directory containing packet.bin and step.bin")
    parser.add_argument("--qemu-bin", type=Path, help="directory containing qemu-aarch64 and qemu-riscv64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        vectors = root / "Datagram.bin"
        subprocess.run(["lean", "--tstack=400000", "-DwarningAsError=true", "--run",
                        HERE / "lean/DatagramVectors.lean", args.fixtures.resolve() / "packet.bin",
                        args.fixtures.resolve() / "step.bin", vectors], cwd=HERE.parents[1] / "lean", check=True)
        if vectors.stat().st_size != 16 * 3776:
            raise ValueError("incomplete datagram fixtures")
        for isa, machine in TARGETS.items():
            source = args.build.resolve() / f"linux-{isa}"
            # Expose the local entry in a temporary object, leaving the built object intact.
            obj = root / f"datagram-{isa}.o"
            binary = root / isa
            subprocess.run(["llvm-objcopy", *(f"--globalize-symbol=discv5_on_{part}" for part in
                            ("datagram", "message_packet", "handshake", "whoareyou")), source / "discv5.o", obj], check=True)
            subprocess.run(["clang", f"--target={machine}-linux-gnu", "-O2", "-ffreestanding",
                            "-fno-builtin", "-fno-stack-protector", "-fno-pie", "-static", "-nostdlib",
                            "-fuse-ld=lld", "-Wl,-e,_start", HERE / "datagram_vectors.c", obj,
                            *sorted(source.glob("crypto-*.o")), source / "rlp.o", "-o", binary],
                           cwd=root, check=True)
            qemu = f"qemu-{machine}"
            command = [] if isa == "x86_64" else [args.qemu_bin / qemu if args.qemu_bin else qemu]
            result = subprocess.run([*command, binary])
            case, field = divmod(result.returncode, 10)
            if 0 <= case < 16 and 1 <= field <= len(SECTIONS):
                raise ValueError(f"{isa} datagram case {case} differs in {SECTIONS[field-1]}")
            result.check_returncode()
            print(f"PASS linux/{isa} 16 datagram cases")


if __name__ == "__main__":
    main()
