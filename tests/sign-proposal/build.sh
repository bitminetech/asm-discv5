#!/usr/bin/env bash
set -euo pipefail

os=$1
isa=$2
crypto=$(cd "$3" && pwd)
out=$4
harness=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
out=$(cd "$out" && pwd)
pinned=6df4597fa0c3584d5eef4f89cbc647797316853d
if [[ $(git -C "$crypto" rev-parse HEAD) != "$pinned" ]]; then
  echo "Unexpected asm-crypto checkout" >&2
  exit 1
fi

python3 -I "$harness/make-proposal.py" "$isa" "$crypto" "$out/sign.s"
asm=("$out/sign.s")
headers=(-Wa,-I,"$crypto/include",-I,"$crypto/platform/$os")
core="$crypto/asm/core/$isa"
corpus="$harness/public-corpus.bin"
python3 -I -c '
from hashlib import sha256
from pathlib import Path
from sys import argv
if sha256(Path(argv[1]).read_bytes()).hexdigest() != "34cb7eeb46c9b68b757eca792df13bd11286341a36eef2a2866f93b37e0fe136":
    raise SystemExit("Unexpected public signing corpus")
' "$corpus"

for mode in real retry exhausted; do
  vector_args=(--mode "$mode")
  sources=("${asm[@]}")
  if [[ $mode == real ]]; then
    vector_args+=(--corpus "$corpus")
    sources=("$core/sha256.s" "$core/keccak.s" "$core/hmac.s" "$core/aes.s" "${asm[@]}")
  fi
  python3 -I "$harness/public-vectors.py" "${vector_args[@]}" > "$out/$mode.c"
  if [[ $os == macos ]]; then
    clang -arch "$isa" -O1 "${headers[@]}" "$out/$mode.c" "${sources[@]}" -o "$out/$mode"
  else
    machine=$isa
    if [[ $isa == arm64 ]]; then machine=aarch64; fi
    objects=()
    for source in "${sources[@]}"; do
      object="$out/$mode-${source##*/}.o"
      clang -target "$machine-windows-gnu" "${headers[@]}" -c "$source" -o "$object"
      objects+=("$object")
    done
    clang -target "$machine-windows-gnu" -O1 -ffreestanding -fno-stack-protector \
      -c "$out/$mode.c" -o "$out/$mode.o"
    lld-link /entry:run_vectors /subsystem:console /nodefaultlib \
      "/out:$out/$mode.exe" "$out/$mode.o" "${objects[@]}"
  fi
done
