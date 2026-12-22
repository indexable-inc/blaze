#!/usr/bin/env bash
# A compiler built in one mode reads what one built in another mode wrote, in both orders. No test in one program can
# find bytes that differ between two: a stored body once began with a number that Zig gives anew in each build.
# Usage: tools/two-modes.sh LADDER LADDER     e.g. the ones of `zig build ladder-dev` and `zig build ladder-score`.
set -euo pipefail
[ $# = 2 ] || { sed -n '2,5p' "$0" >&2; exit 2; }
one=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); two=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
cd "$(dirname "$0")/../compiler"
library=$(sed -n 's/.*".blaze", "library", "\([0-9a-f]*\)".*/\1/p' src/rust/front.zig)
# rustup looks below HOME. In a new one it would load a toolchain from the network.
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup} RUSTUP_AUTO_INSTALL=0
tmp=$(cd "$(mktemp -d)" && pwd -P); trap 'rm -rf "$tmp"' EXIT
run() { # HOME LADDER: G instructions
    HOME=$1 "$2" src/rust/mono --rung=run --only=hex --jobs=2 </dev/null > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; return 1; }
    if rg -i 'refused|does not fit|not written' "$tmp/out" >&2; then return 1; fi
    sed -n 's|^run: 1/1 programs match rustc, .* \([0-9]*\) G instructions$|\1|p' "$tmp/out"
}
for order in "$one $two" "$two $one"; do
    read -r writer reader <<< "$order"
    # A store of its own, so that nothing is there yet. A compiler reads only below its home, so links do not do.
    home=$tmp/$(basename "$writer"); mkdir -p "$home/.blaze/store" "$home/.blaze/library" "$home/.blaze/corpus/src" "$home/.blaze/corpus/index"
    cp -cR "$HOME/.blaze/library/$library" "$home/.blaze/library/"
    cp -cR "$HOME"/.blaze/corpus/src/hex-0.4.3 "$home/.blaze/corpus/src/"
    cp -c "$HOME"/.blaze/corpus/index/hex "$home/.blaze/corpus/index/"
    wrote=$(run "$home" "$writer"); read=$(run "$home" "$reader"); again=$(run "$home" "$writer")
    echo "$(basename "$writer") wrote with $wrote G instructions, $(basename "$reader") read with $read G, $(basename "$writer") again with $again G"
    # The modes share a store, so the writer finds nothing left to do, whatever the reader added.
    [ -n "$wrote" ] && [ -n "$read" ] && [ -n "$again" ] && [ $((again * 3)) -lt "$wrote" ] || { echo "FAIL two modes: nothing was read back" >&2; exit 1; }
    [ "$(find "$home/.blaze/store/images-1" -name '*.names' | wc -l)" -eq 1 ] || { echo "FAIL two modes: each has an image of its own" >&2; exit 1; }
done
