#!/bin/sh
# Build the asm-discv5 library, its dependency objects, the test runner and
# the conformance node for one Windows ISA.
# Usage: platform/windows/build.sh ISA OUT_DIR    (ISA: x86_64 or arm64)
# Runs inside the image from platform/linux/Dockerfile, after platform/deps.sh.
# The library uses the pinned LLVM; the runner and the node use llvm-mingw for the Windows C runtime.
set -eu
isa=$1
out=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
crypto=$root/build/deps/asm-crypto
rlp=$root/build/deps/asm-rlp

case "$isa" in
  x86_64) target=x86_64-w64-windows-gnu;  march="-march=x86-64"; mingw=x86_64-w64-mingw32 ;;
  arm64)  target=aarch64-w64-windows-gnu; march="-march=armv8-a"; mingw=aarch64-w64-mingw32 ;;
  *) echo "unknown ISA: $isa" >&2; exit 2 ;;
esac

mkdir -p "$out"
clang --target=$target $march -I"$root/include" -I"$crypto/include" -I"$rlp/include" -I"$root/platform/windows" \
    -c "$root/asm/core/$isa/discv5.s" -o "$out/discv5.o"
clang --target=$target $march -I"$root/include" -I"$root/platform/windows" \
    -c "$root/asm/shell/windows/$isa/shell.s" -o "$out/shell.o"
rm -f "$out/libasm-discv5.a"
llvm-ar rcs "$out/libasm-discv5.a" "$out/discv5.o" "$out/shell.o"
deps=""
for name in sha256 keccak hmac aes; do
    clang --target=$target $march -I"$crypto/include" -I"$crypto/platform/windows" \
        -c "$crypto/asm/core/$isa/$name.s" -o "$out/crypto-$name.o"
    deps="$deps $out/crypto-$name.o"
done
awk -f "$root/platform/secp256k1-public-key.awk" "$crypto/asm/core/$isa/secp256k1.s" \
    > "$out/crypto-secp256k1.s"
clang --target=$target $march -I"$crypto/include" -I"$crypto/platform/windows" -I"$root/asm/core/$isa" \
    -c "$out/crypto-secp256k1.s" -o "$out/crypto-secp256k1.o"
deps="$deps $out/crypto-secp256k1.o"
clang --target=$target $march -I"$rlp/include" -I"$rlp/platform/windows" \
    -c "$rlp/asm/core/$isa/rlp.s" -o "$out/rlp.o"
deps="$deps $out/rlp.o"

/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/runner/runner.c" "$root/tests/runner/step.c" -I"$root/platform/windows" "$root/tests/runner/abi_$isa.s" \
    "$out/libasm-discv5.a" $deps -o "$out/runner.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/runner/enr_layout.c" "$root/tests/runner/step.c" -I"$root/platform/windows" "$root/tests/runner/abi_$isa.s" \
    "$out/libasm-discv5.a" $deps -o "$out/enr-layout-test.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/conformance/node.c" "$out/libasm-discv5.a" $deps -lws2_32 -lbcrypt -lmincore -o "$out/node.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/runner/shell_close_windows.c" "$out/libasm-discv5.a" -lws2_32 -lbcrypt -lmincore \
    -o "$out/shell-close-test.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/runner/shell_open_windows.c" "$out/libasm-discv5.a" -lws2_32 -lbcrypt -lmincore \
    -o "$out/shell-open-test.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    -DDISCV5_TEST_REAL_WINSOCK "$root/tests/runner/shell_open_windows.c" "$out/libasm-discv5.a" \
    -lws2_32 -lbcrypt -lmincore -o "$out/shell-open-winsock-test.exe"
/opt/llvm-mingw/bin/$mingw-clang $march -std=c11 -O2 -Wall -Wextra -Werror -static \
    "$root/tests/runner/shell_receive_windows.c" "$out/libasm-discv5.a" -lws2_32 -lbcrypt -lmincore \
    -o "$out/shell-receive-test.exe"
