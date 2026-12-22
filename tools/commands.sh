#!/usr/bin/env bash
# Do `blaze check` and `blaze build` say what the score says? Usage: tools/commands.sh OUT [A-B]     ranks, 1-30 without
# LEDGER=F compares with that ledger; without it this scores the same ranks first, up to flow. JOBS=6 threads.
# OUT/commands: each package where they differ and how, programs that are not built, then time and instructions of a
# first check, a second one, one after an added line, and two builds. OUT/src: the copies that it checked.
set -euo pipefail
[ $# -ge 1 ] && [ $# -le 2 ] || { sed -n '2,5p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd); ranks=${2:-1-30}
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH" BLAZE_JOBS=${JOBS:-6}
cd "$here/compiler"
zig build ladder-score user
ledger=${LEDGER:-$out/ledger}
[ -n "${LEDGER:-}" ] || zig-out/bin/blaze-ladder --score --rung=flow --ranks="$ranks" --ledger="$ledger" --jobs="$BLAZE_JOBS" > "$out/score" 2>&1
zig-out/bin/blaze-ladder --commands "$PWD/zig-out/bin/blaze-user" "$ledger" "$out" --ranks="$ranks" | tee "$out/commands"
