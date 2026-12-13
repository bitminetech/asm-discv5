#!/usr/bin/env bash
set -euo pipefail

if [ "$#" != 2 ]; then
  printf '%s\n' 'Usage: check_arm64.sh LEAN_SOURCE_ROOT CLEAN_OUTPUT_DIRECTORY' >&2
  exit 2
fi

audit=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
out=$(realpath -m "$2")
prefix=ImportedProofs.Secp256k1PointMul.ARM64
equal=ARM64.crypto_secp256k1_point_mul.equal
framed=Discv5.Imported.Secp256k1PointMul.ARM64.execute_framed

lean --version
python3 "$audit/rebuild.py" "$src" "$out"
export LEAN_PATH="$out/lib:${LEAN_PATH:-}"
lean -DwarningAsError=true "$audit/ExpectedARM64.lean"
printf '%s\n' "EXPECTED TYPE PASS $equal" "EXPECTED TYPE PASS $framed"
lean -s 131072 --run "$audit/CheckImportedBaseline.lean" \
  "$prefix.Equal" "$prefix.Equal" "$equal" ARM64.crypto_secp256k1_point_mul.requirements \
  Discv5.Imported.Secp256k1PointAdd.ARM64.execute_serial \
  Discv5.Imported.Secp256k1PointDouble.ARM64.execute_serial \
  Discv5.Imported.Secp256k1PointAdd.ARM64.SerialEffect.public_trace \
  Discv5.Imported.Secp256k1PointDouble.ARM64.SerialEffect.public_trace
lean -s 131072 --run "$audit/Replay.lean" \
  "$prefix.Equal" "$equal" "$prefix.FPCR" "$framed"
