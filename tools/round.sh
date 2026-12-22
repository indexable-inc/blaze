#!/usr/bin/env bash
# One scoring round for many workers: build the ladder once from this checkout, then score one thing at a time.
# Usage: tools/round.sh OUT     JOBS=6 threads; ALL=1 scores 5,000 crates in place of the top 300
# OUT/score: every rung on the library and the crates, what got worse. OUT/<rung>: every blocker in the library with
# places. OUT/before/: the last round. Workers read OUT and fix causes; they never score everything themselves.
set -euo pipefail
[ $# -eq 1 ] || { sed -n '2,6p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
# The library that --score reads: the one pinned in session.zig.
library=$HOME/.blaze/library/$(sed -nE 's/.*"library", "([0-9a-f]{64})".*/\1/p' "$here/compiler/src/rust/session.zig")/library
[ -d "$library" ] || { echo "round: no library at $library" >&2; exit 1; }
jobs=--jobs=${JOBS:-6}
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH"
rm -rf "$out/before"; mkdir "$out/before"
for f in score names items bodies flow code; do [ ! -f "$out/$f" ] || mv "$out/$f" "$out/before/"; done
cd "$here/compiler"
{ git log -1 --format='%h %cd %s'; zig build ladder-score 2>&1; zig-out/bin/blaze-ladder --score ${ALL:+--all} "$jobs" 2>&1; } | tee "$out/score"
ladder=zig-out/bin/blaze-ladder
for rung in names items bodies flow code; do
    code=0
    "$ladder" "$library" --rung=$rung "$jobs" --top=400 > "$out/$rung" 2>&1 || code=$?
    [ $code -le 1 ] || { echo "$rung stopped with exit $code:"; tail -3 "$out/$rung"; } | tee -a "$out/score"
done
