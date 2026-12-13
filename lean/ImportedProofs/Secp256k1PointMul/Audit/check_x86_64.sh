#!/usr/bin/env bash
set -euo pipefail

if [ "$#" != 2 ]; then
  printf '%s\n' 'Usage: check_x86_64.sh LEAN_SOURCE_ROOT CLEAN_OUTPUT_DIRECTORY' >&2
  exit 2
fi

audit=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
out=$(realpath -m "$2")
prefix=ImportedProofs.Secp256k1PointMul.X86_64
equal=X86_64.crypto_secp256k1_point_mul.equal
callable=Discv5.Imported.Secp256k1PointMul.X86_64.callable

lean --version
python3 "$audit/rebuild.py" "$src" "$out" --target "$prefix.Equal"
export LEAN_PATH="$out/lib:${LEAN_PATH:-}"
lean -DwarningAsError=true -s 131072 "$audit/ExpectedX86_64.lean"
printf '%s\n' "EXPECTED TYPE PASS $equal" "EXPECTED TYPE PASS $callable"
lean -s 131072 --run "$audit/CheckImportedBaseline.lean" \
  "$prefix.Equal" "$prefix.Equal" "$equal" X86_64.crypto_secp256k1_point_mul.requirements \
  Discv5.Imported.Secp256k1PointAdd.X86_64.execute_serial \
  Discv5.Imported.Secp256k1PointDouble.X86_64.execute_serial \
  Discv5.Imported.Secp256k1PointAdd.X86_64.SerialEffect.public_trace \
  Discv5.Imported.Secp256k1PointDouble.X86_64.SerialEffect.public_trace
lean -s 131072 --run "$audit/Replay.lean" \
  "$prefix.Equal" "$equal" "$prefix.Callable" "$callable"
