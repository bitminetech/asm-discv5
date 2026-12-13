#!/usr/bin/env bash
set -euo pipefail

if [ "$#" != 2 ]; then
  printf '%s\n' 'Usage: check_riscv64.sh LEAN_SOURCE_ROOT CLEAN_OUTPUT_DIRECTORY' >&2
  exit 2
fi

audit=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
out=$(realpath -m "$2")
prefix=ImportedProofs.Secp256k1PointMul.RISCV64
equal=RISCV64.crypto_secp256k1_point_mul.equal
replay=Discv5.Imported.Secp256k1PointMul.RISCV64.run_linux

lean --version
python3 "$audit/rebuild.py" "$src" "$out" --target "$prefix.Equal"
export LEAN_PATH="$out/lib:${LEAN_PATH:-}"
lean -DwarningAsError=true -s 131072 "$audit/ExpectedRISCV64.lean"
printf '%s\n' "EXPECTED TYPE PASS $equal" "EXPECTED TYPE PASS $replay"
lean -s 131072 --run "$audit/CheckImportedBaseline.lean" \
  "$prefix.Equal" "$prefix.Equal" "$equal" RISCV64.crypto_secp256k1_point_mul.requirements \
  Discv5.Imported.Secp256k1PointAdd.RISCV64.serial \
  Discv5.Imported.Secp256k1PointDouble.RISCV64.serial \
  Discv5.Imported.Secp256k1PointAdd.RISCV64.public_trace \
  Discv5.Imported.Secp256k1PointDouble.RISCV64.public_trace
lean -s 131072 --run "$audit/Replay.lean" "$prefix.Equal" "$equal" "$prefix.Equal" "$replay"
