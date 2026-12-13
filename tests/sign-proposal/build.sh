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
for mode in real retry exhausted; do
  python3 -I "$harness/public-vectors.py" --mode "$mode" > "$out/$mode.c"
  sources=("${asm[@]}")
  if [[ $mode == real ]]; then
    sources=("$core/sha256.s" "$core/keccak.s" "$core/hmac.s" "$core/aes.s" "${asm[@]}")
  fi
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
