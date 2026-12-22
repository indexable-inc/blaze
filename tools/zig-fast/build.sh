#!/bin/bash
# Builds the Zig that tools/fast.sh uses: 0.17.1 without LLVM, with its Mach-O linker fixed so that x86_64 Mac
# programs from its own code generator start. Once per Mac, about 4 to 9 minutes. The patch does two things:
#   - gives __TEXT_ZIG, __CONST_ZIG, __DATA_ZIG, __BSS_ZIG ascending addresses and file offsets (dyld refuses others)
#   - aligns a global by its type; it got the alignment of a function, 16
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$HOME/.local/zig-fast
zig=${ZIG_REAL:-$HOME/.local/zig/zig}
[ "$("$zig" version)" = 0.17.1 ] || { echo "zig-fast: needs zig 0.17.1 at $zig" >&2; exit 2; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
curl -fsS -A blaze https://ziglang.org/download/0.17.1/zig-0.17.1.tar.xz -o "$work/src.tar.xz"
echo "1e89bf06610b769a8c77676c6c8d54b093a0db60f4891f2f91014829012f0e24  $work/src.tar.xz" | shasum -a 256 -c - >/dev/null
mkdir "$work/src"; tar xf "$work/src.tar.xz" -C "$work/src" --strip-components 1
patch -s -d "$work/src" -p1 < "$here/zig-0.17.1.patch"
(cd "$work/src" && nice -n 5 "$zig" build -Doptimize=fast -Dno-lib -Dversion-string=0.17.1 --prefix "$work/out")
mkdir -p "$out"; mv "$work/out/bin/zig" "$out/zig.new"; mv "$out/zig.new" "$out/zig"
shasum -a 256 "$here/zig-0.17.1.patch" | cut -d' ' -f1 > "$out/patch"
echo "zig-fast: $out/zig"
