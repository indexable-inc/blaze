#!/usr/bin/env bash
# What a join of branches must pass before it is pushed. About 15 minutes on a busy Mac; a full round comes later.
# Usage: tools/join-check.sh LEDGER [OUT]     LEDGER: the last full score. JOBS=4 threads.
#        tools/join-check.sh --judge LEDGER OUT     only compares the ledgers in OUT again, with the ladder built there.
# The end repeats every part, the failed ones first, then `join-check: PASS` or `FAIL` as the last line. Exit 1 when any
# failed; a pipe hides that without pipefail, so read the last line.
# 1. `zig build check` for four systems. 2. Both halves of the test suite. 3. A program that an unoptimised and an
# optimised compiler build in turn (tools/two-modes.sh). 4. Compared with LEDGER, where every function that it had and
# this checkout lost is named: the 300 most used crates through the borrow checker, and to machine code the 60 most used
# and the 100 of tools/sample100.txt. A smaller choice once missed a refused nom and a crash.
set -euo pipefail
judge=; [ "${1:-}" != --judge ] || { judge=1; shift; [ -d "${2:-}" ] || { echo "join-check: --judge LEDGER OUT" >&2; exit 2; }; }
{ [ $# -ge 1 ] && [ -f "$1" ]; } || { sed -n '2,11p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
base=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
out=${2:-/tmp/blaze-join-check}; [ "$judge" ] || rm -rf "$out"; mkdir -p "$out"; out=$(cd "$out" && pwd)
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH" ZIG_SLOT=1
cd "$here/compiler"
if rg -n '^(<<<<<<<|>>>>>>>)' src; then echo "join-check: a conflict marker is left" >&2; exit 1; fi
# What each part printed last, for the end. A part that failed long before the last line was once overread.
passed=() failed=() lost=0
part() { # ok|FAIL TEXT
    echo "$1   $2"
    if [ "$1" = ok ]; then passed+=("$2"); else failed+=("$2"); fi
}
finish() {
    echo; echo "details: $out"
    [ ${#failed[@]} = 0 ] || printf 'FAIL %s\n' "${failed[@]}"
    [ ${#passed[@]} = 0 ] || printf 'ok   %s\n' "${passed[@]}"
    # Last, so that output cut to its end still has the verdict. No such line: the check did not end.
    local verdict=PASS; [ ${#failed[@]} = 0 ] || verdict=FAIL
    echo "join-check: $verdict, ${#failed[@]} failed, ${#passed[@]} ok, $lost functions lost"
    [ $verdict = PASS ] || exit 1
    exit 0
}
stage() { # NAME PID...
    local name=$1 verdict=ok p; shift
    for p in "$@"; do wait "$p" || verdict=FAIL; done
    part $verdict "$name"
}
score() { # NAME RUNG ARGS...
    local name=$1 rung=$2 verdict=ok sum n; shift 2
    if [ ! "$judge" ]; then
        mains
        "$ladder" "$@" --rung="$rung" --ledger="$out/$name.ledger" --jobs="${JOBS:-4}" </dev/null > "$out/$name" 2>&1 || true
    fi
    [ -f "$out/$name.ledger" ] || { tail -5 "$out/$name" || true; part FAIL "$name: no ledger"; return; }
    "$ladder" --compare-part "$base" "$out/$name.ledger" > "$out/$name.worse" 2>&1 || verdict=FAIL
    [ $verdict = ok ] || rg '^(LOST|UNLOADED)' -A3 "$out/$name.worse" | cut -c1-200 | sed -n '1,30p' || true
    sum=$(tail -1 "$out/$name.worse")
    n=$(sed -n 's/^compare: \([0-9]*\) lost.*/\1/p' <<< "$sum")
    # A comparison that did not end says nothing about losses.
    [ -n "$n" ] || verdict=FAIL
    lost=$((lost + ${n:-0}))
    part $verdict "$name: $sum"
}
scores() {
    # A crate that waits for the output of a build script is named and judged as far as it goes.
    score most flow --score --ranks=1-300 --without-outputs
    score sample code --score --crates="$here/tools/sample100.txt" --without-outputs
    score top code --score --ranks=1-60 --without-outputs
}
ladder=$out/build/bin/blaze-ladder
if [ "$judge" ]; then scores; finish; fi
# Without it "a program that uses std runs" skips on a Mac, and two failures of it once reached CI.
std=$(rg -No '"library", "([0-9a-f]{64})"' -r '$1' src/rust/front.zig) || { echo "join-check: src/rust/front.zig names no library" >&2; exit 1; }
export BLAZE_STD="${BLAZE_STD:-$HOME/.blaze/library/$std/library}"
[ -f "$BLAZE_STD/std/src/lib.rs" ] || { echo "join-check: no standard library in $BLAZE_STD" >&2; exit 1; }
pids=()
for t in native x86_64-linux aarch64-linux x86_64-windows; do zig build check -Dtarget=$t > "$out/check-$t" 2>&1 & pids+=($!); done
stage "check on four systems" "${pids[@]}"
[ ${#failed[@]} = 0 ] || { rg -I 'error:' "$out"/check-* | sort -u | head -20 || true; finish; }
# tools/fast.sh translates its tests, so what needs the sandbox or the Mac's own code runs in a native build.
(cd "$here"; tools/fast.sh test gate) > "$out/fast" 2>&1 & fast=$!
native=(); for f in codegen rust.ext_comptime rust.mono rust.code rust.host project. fast. ir. link; do native+=("-Dfilter=$f"); done
zig build test "${native[@]}" > "$out/native" 2>&1 & tests=$!
stage "tests" $fast $tests
rg --no-filename '^FAIL' "$out/fast" "$out/native" | sort -u | head -20 || true
zig build ladder-score --prefix "$out/build" > "$out/build.log" 2>&1 || { tail -20 "$out/build.log"; part FAIL "the ladder does not build"; finish; }
zig build ladder-dev --prefix "$out/dev" > "$out/dev.log" 2>&1 || { tail -20 "$out/dev.log"; part FAIL "the unoptimised ladder does not build"; finish; }
mains; "$here/tools/two-modes.sh" "$out/dev/bin/blaze-ladder-dev" "$ladder" > "$out/modes" 2>&1 & modes=$!
stage "two builds read each other's store" $modes
scores
finish
