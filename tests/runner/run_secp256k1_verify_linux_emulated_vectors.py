"""Execute the exact Linux ARM64 and RV64 verification code under QEMU."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

TARGETS = {
    "linux-arm64": ("aarch64-linux-gnu", "aarch64", "bl testVectors\nmov x8, #93\nsvc #0"),
    "linux-riscv64": ("riscv64-linux-gnu", "riscv64", "call testVectors\nli a7, 93\necall"),
}
FILL = b"\xa5" * 16
ROW = 168


def llvm_bytes(data):
    return 'c"' + "".join(f"\\{byte:02x}" for byte in data) + '"'


def inputs(case):
    key = bytes.fromhex(case["key"])
    return key + FILL[:7] + bytes.fromhex(case["hash"]) + bytes.fromhex(case["signature"])


def caller(cases):
    table = []
    expected = []
    for case in cases:
        values = inputs(case)
        output = FILL[:8] if case["output"] is None else bytes.fromhex(case["output"])
        table.append(values + FILL + FILL)
        expected.append(values + FILL + output + FILL[:8])
    assert all(len(row) == ROW for row in table + expected)
    size = len(cases) * ROW
    statuses = ", ".join(f'i64 {case["status"]}' for case in cases)
    return f"""
declare i64 @verify(ptr, ptr, ptr, ptr)
@inputs = internal global [{size} x i8] {llvm_bytes(b''.join(table))}, align 16
@expected = internal constant [{size} x i8] {llvm_bytes(b''.join(expected))}, align 16
@statuses = internal constant [{len(cases)} x i64] [{statuses}], align 8
define i32 @testVectors() {{
entry:
  br label %case
case:
  %index = phi i64 [0, %entry], [%next, %continue]
  %offset = mul i64 %index, {ROW}
  %key = getelementptr i8, ptr @inputs, i64 %offset
  %expectedRow = getelementptr i8, ptr @expected, i64 %offset
  %hash = getelementptr i8, ptr %key, i64 40
  %signature = getelementptr i8, ptr %key, i64 72
  %out = getelementptr i8, ptr %key, i64 152
  %expectedStatus = getelementptr i64, ptr @statuses, i64 %index
  %targetStatus = load i64, ptr %expectedStatus, align 8
  %gotStatus = call i64 @verify(ptr %key, ptr %hash, ptr %signature, ptr %out)
  %statusOK = icmp eq i64 %targetStatus, %gotStatus
  br i1 %statusOK, label %byte, label %failure
byte:
  %i = phi i64 [0, %case], [%j, %same]
  %actualPtr = getelementptr i8, ptr %key, i64 %i
  %wantedPtr = getelementptr i8, ptr %expectedRow, i64 %i
  %actual = load volatile i8, ptr %actualPtr, align 1
  %wanted = load i8, ptr %wantedPtr, align 1
  %matches = icmp eq i8 %actual, %wanted
  br i1 %matches, label %same, label %failure
same:
  %j = add i64 %i, 1
  %rowDone = icmp eq i64 %j, {ROW}
  br i1 %rowDone, label %continue, label %byte
continue:
  %next = add i64 %index, 1
  %done = icmp eq i64 %next, {len(cases)}
  br i1 %done, label %success, label %case
success:
  ret i32 0
failure:
  %number = trunc i64 %index to i32
  %code = add i32 %number, 1
  ret i32 %code
}}
"""


def run(path, row, vectors, llvm, emulators, directory):
    target = row["target"]
    triple, emulator, entry = TARGETS[target]
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"], path
    base, end = row["mapped_text"]
    begin = row["file_offset"]
    text = raw[begin:begin + end - base]
    assert len(text) == end - base
    assert 0 <= row["entry_offset"] < len(text)
    (directory / "release.bin").write_bytes(text)
    (directory / "entry.s").write_text(
        '.text\n.globl _start\n_start:\n' + entry + '\n'
        '.section .text.release,"ax",%progbits\n.balign 65536\n'
        f'.space {base % 65536}\nreleaseText:\n.incbin "release.bin"\n'
        f'.globl verify\n.set verify, releaseText + {row["entry_offset"]}\n'
    )
    subprocess.run([llvm / "llvm-mc", "-triple", triple, "-filetype=obj", "entry.s",
                    "-o", "entry.o"], cwd=directory, check=True)
    # Each batch keeps all failure indices representable as an exit code.
    for begin in range(0, len(vectors), 250):
        batch = vectors[begin:begin + 250]
        (directory / "test.ll").write_text(caller(batch))
        subprocess.run([llvm / "llc", "-mtriple", triple, "-filetype=obj", "test.ll",
                        "-o", "test.o"], cwd=directory, check=True)
        subprocess.run([llvm / "ld.lld", "-static", "entry.o", "test.o", "-o", "vector-call"],
                       cwd=directory, check=True)
        execution = subprocess.run([emulators / f"qemu-{emulator}", "./vector-call"], cwd=directory)
        if 1 <= execution.returncode <= len(batch):
            raise RuntimeError(f'{path} failed {batch[execution.returncode - 1]["name"]}')
        execution.check_returncode()
    version = subprocess.check_output([emulators / f"qemu-{emulator}", "--version"], text=True)
    return {"target": target, "artifact": path.name, "sha256": row["sha256"],
            "emulator": version.splitlines()[0], "passed": len(vectors)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the vector harness with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("emulators", type=Path)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    results = []
    vectors = json.loads(args.vectors.read_text())
    for row in json.loads(args.receipt.read_text()):
        if row["target"] not in TARGETS:
            continue
        with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
            results.append(run(args.artifacts / row["target"] / row["artifact"], row, vectors,
                               args.llvm.resolve(), args.emulators.resolve(), Path(directory)))
    assert {(r["target"], r["artifact"]) for r in results} == {
        (target, artifact) for target in TARGETS for artifact in ("node", "runner")
    }
    print(json.dumps({"vectors_sha256": hashlib.sha256(args.vectors.read_bytes()).hexdigest(),
                      "results": results}, indent=2))
