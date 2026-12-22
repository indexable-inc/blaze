#!/usr/bin/env bash
# What a join of branches must pass before it is pushed. About 15 minutes on a busy Mac; a full round comes later.
# Usage: tools/join-check.sh LEDGER [OUT]     LEDGER: the last full score. JOBS=4 threads.
# 1. `zig build check` for four systems. 2. Both halves of the test suite. 3. A program that an unoptimised and an
# optimised compiler build in turn (tools/two-modes.sh). 4. Compared with LEDGER, where every function that it had and
# this checkout lost is named: the 300 most used crates through the borrow checker, and to machine code the 60 most used
# and the 100 of tools/sample100.txt. A smaller choice once missed a refused nom and a crash.
set -euo pipefail
{ [ $# -ge 1 ] && [ -f "$1" ]; } || { sed -n '2,8p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
base=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
out=${2:-/tmp/blaze-join-check}; rm -rf "$out"; mkdir -p "$out"; out=$(cd "$out" && pwd)
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH" ZIG_SLOT=1
cd "$here/compiler"
if rg -n '^(<<<<<<<|>>>>>>>)' src; then echo "join-check: a conflict marker is left" >&2; exit 1; fi
bad=0
stage() { # NAME PID...
    local name=$1 failed=0 p; shift
    for p in "$@"; do wait "$p" || failed=1; done
    if [ $failed = 0 ]; then echo "ok   $name"; else echo "FAIL $name"; bad=1; fi
}
pids=()
for t in native x86_64-linux aarch64-linux x86_64-windows; do zig build check -Dtarget=$t > "$out/check-$t" 2>&1 & pids+=($!); done
stage "check on four systems" "${pids[@]}"
[ $bad = 0 ] || { rg -I 'error:' "$out"/check-* | sort -u | head -20; exit 1; }
# tools/fast.sh translates its tests, so what needs the sandbox or the Mac's own code runs in a native build.
(cd "$here"; tools/fast.sh test gate) > "$out/fast" 2>&1 & fast=$!
native=(); for f in codegen rust.ext_comptime rust.mono rust.code rust.host project. fast. ir. link; do native+=("-Dfilter=$f"); done
zig build test "${native[@]}" > "$out/native" 2>&1 & tests=$!
stage "tests" $fast $tests
rg --no-filename '^FAIL' "$out/fast" "$out/native" | sort -u | head -20 || true
zig build ladder-score --prefix "$out/build" > "$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
ladder=$out/build/bin/blaze-ladder
zig build ladder-dev --prefix "$out/dev" > "$out/dev.log" 2>&1 || { tail -20 "$out/dev.log"; exit 1; }
mains; "$here/tools/two-modes.sh" "$out/dev/bin/blaze-ladder-dev" "$ladder" > "$out/modes" 2>&1 & modes=$!
stage "two builds read each other's store" $modes
score() { # NAME RUNG ARGS...
    local name=$1 rung=$2; shift 2
    mains
    "$ladder" "$@" --rung="$rung" --ledger="$out/$name.ledger" --jobs="${JOBS:-4}" </dev/null > "$out/$name" 2>&1 || true
    [ -f "$out/$name.ledger" ] || { echo "FAIL $name: no ledger"; tail -5 "$out/$name"; bad=1; return; }
    if "$ladder" --compare-part "$base" "$out/$name.ledger" > "$out/$name.worse" 2>&1; then echo "ok   $name"
    else echo "FAIL $name"; rg '^(LOST|UNLOADED)' -A3 "$out/$name.worse" | cut -c1-200 | sed -n '1,30p' || true; bad=1; fi
    tail -1 "$out/$name.worse"
}
# A crate that waits for the output of a build script is named and judged as far as it goes.
score most flow --score --ranks=1-300 --without-outputs
score sample code --score --crates="$here/tools/sample100.txt" --without-outputs
score top code --score --ranks=1-60 --without-outputs
echo "details: $out"
exit $bad
