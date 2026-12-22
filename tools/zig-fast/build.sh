#!/bin/bash
# Builds the Zig that tools/fast.sh uses: 0.17.1 without LLVM, with its Mach-O linker fixed so that x86_64 Mac
# programs from its own code generator start. Once per Mac, about 4 to 9 minutes. The patch does three things:
#   - gives __TEXT_ZIG, __CONST_ZIG, __DATA_ZIG, __BSS_ZIG ascending addresses and file offsets (dyld refuses others)
#   - aligns a global by its type; it got the alignment of a function, 16
#   - saves rdi before it passes a thread-local's descriptor there; an argument in rdi was lost (tls.zig)
# Each patch has its own directory, so checkouts with different patches work side by side.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
patch=$here/zig-0.17.1.patch
out=$HOME/.local/zig-fast/$(shasum -a 256 "$patch" | cut -c1-16)
zig=${ZIG_REAL:-$HOME/.local/zig/zig}
[ "$("$zig" version)" = 0.17.1 ] || { echo "zig-fast: needs zig 0.17.1 at $zig" >&2; exit 2; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
curl -fsS -A blaze https://ziglang.org/download/0.17.1/zig-0.17.1.tar.xz -o "$work/src.tar.xz"
echo "1e89bf06610b769a8c77676c6c8d54b093a0db60f4891f2f91014829012f0e24  $work/src.tar.xz" | shasum -a 256 -c - >/dev/null
mkdir "$work/src"; tar xf "$work/src.tar.xz" -C "$work/src" --strip-components 1
patch -s -d "$work/src" -p1 < "$patch"
(cd "$work/src" && nice -n 5 "$zig" build -Doptimize=fast -Dno-lib -Dversion-string=0.17.1 --prefix "$work/out")
(cd "$work" && ZIG_LIB_DIR="$(dirname "$zig")/lib" out/bin/zig build-exe -fno-llvm -target x86_64-macos -lc "$here/tls.zig" -femit-bin=tls && ./tls) ||
    { echo "zig-fast: the new compiler loses an argument when a thread-local is written (tls.zig)" >&2; exit 1; }
mkdir -p "$out"; mv "$work/out/bin/zig" "$out/zig.$$"; mv "$out/zig.$$" "$out/zig"
echo "zig-fast: $out/zig"
