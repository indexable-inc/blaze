#!/usr/bin/env bash
# One scoring round for many workers: build the ladder once from this checkout, then score one thing at a time.
# Usage: tools/round.sh OUT     JOBS=6 threads; ALL=1 scores 5,000 crates in place of the top 300
# OUT/score: ok, gap and wrong per rung on the library and the crates. OUT/worse: every function the last round had and
# this one lost, by cause; the round exits 1 when there is any. OUT/<rung>: every blocker in the library with
# places. OUT/before/: the last round. Workers read OUT and fix causes; they never score everything themselves.
set -euo pipefail
[ $# -eq 1 ] || { sed -n '2,7p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
# The library that --score reads: the one pinned in session.zig.
library=$HOME/.blaze/library/$(sed -nE 's/.*"library", "([0-9a-f]{64})".*/\1/p' "$here/compiler/src/rust/session.zig")/library
[ -d "$library" ] || { echo "round: no library at $library" >&2; exit 1; }
jobs=--jobs=${JOBS:-6}
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH"
# A round that stopped before its ledger does not replace the last one that has it.
if [ -f "$out/ledger" ] || [ ! -d "$out/before" ]; then
    rm -rf "$out/before"; mkdir "$out/before"
    for f in score ledger worse names items bodies flow code; do [ ! -f "$out/$f" ] || mv "$out/$f" "$out/before/"; done
fi
cd "$here/compiler"
{ git log -1 --format='%h %cd %s'; zig build ladder-score 2>&1; zig-out/bin/blaze-ladder --score ${ALL:+--all} --ledger="$out/ledger" "$jobs" 2>&1; } | tee "$out/score"
ladder=zig-out/bin/blaze-ladder
worse=0
if [ -f "$out/before/ledger" ]; then
    "$ladder" --compare "$out/before/ledger" "$out/ledger" > "$out/worse" 2>&1 || worse=$?
    [ $worse -eq 0 ] || head -40 "$out/worse"
fi
for rung in names items bodies flow code; do
    code=0
    "$ladder" "$library" --rung=$rung "$jobs" --top=400 > "$out/$rung" 2>&1 || code=$?
    [ $code -le 1 ] || { echo "$rung stopped with exit $code:"; tail -3 "$out/$rung"; } | tee -a "$out/score"
done
exit $worse
