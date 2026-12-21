#!/bin/sh
# Run from compiler/. A filtered test build can leave zig-out/bin/blaze stale.
set -eu
suite=${1:?usage: measure.sh manytests-directory [baseline-executable]}
zig build -j6
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
measure() {
    printf '%s test %s --stats\n' "$1" "$suite"
    "$1" test "$suite" --stats > "$tmp/result"
    tail -n 2 "$tmp/result"
}
if [ "$#" = 2 ]; then measure "$2"; fi
measure zig-out/bin/blaze
