#!/bin/bash
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'usage: check_expected.sh TRUSTED_LEAN_PATH CANDIDATE_LEAN_PATH RECEIPTS_DIR' >&2
  exit 2
fi
trusted=$1
candidate=$2
receipts=$3
scripts=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$receipts"
roots=(
  Discv5.RLPDecode.arm64Supplier
  Discv5.RLPDecode.X86.equal
  Discv5.RLPDecode.RISCV64User.rlp_decode_equal
  Rlp.ARM64.rlp_decode.equal
  Rlp.X86_64.rlp_decode.equal
  Rlp.RISCV64.rlp_decode.equal
)
for role in trusted candidate; do
  if [[ $role == trusted ]]; then export LEAN_PATH=$trusted; else export LEAN_PATH=$candidate; fi
  lean --tstack=400000 -DwarningAsError=true "$scripts/ExpectedTypes.lean"
  lean --tstack=400000 --run "$scripts/StatementClosure.lean" "${roots[@]}" > "$receipts/$role.tsv"
done
cmp "$receipts/trusted.tsv" "$receipts/candidate.tsv"
sha256sum "$receipts/trusted.tsv" "$receipts/candidate.tsv"
