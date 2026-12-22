#!/usr/bin/env bash
# One scoring round for many workers: build the ladder once from this checkout, then score one thing at a time.
# Usage: tools/round.sh OUT     JOBS=6 threads; ALL=1 scores 5,000 crates in place of the top 300; FULL=1 every crate
# With the ledger of a last round in OUT it scores the library, the crates that failed, are new or are built from
# something else now, and a tenth of the rest, so that ten rounds see all. What it skipped is named and counts as
# nothing. A landing needs FULL=1, which also builds all programs of OUT/run twice from nothing; else a few are.
# Build scripts that have no outputs for this source run first, in their sandbox.
# OUT/score: ok, gap and wrong per rung on the library and the crates; whole crates last. OUT/worse: every function the
# last round had and this one lost, by cause; the round exits 1 when there is any. OUT/reject: rustc's own tests that
# must not compile, and each error that we accept; one that we refused last round is a loss too. OUT/<rung>: every
# blocker in the library with places. OUT/plan: which causes to fix together, best first, for the most whole crates,
# and the library functions most waited for. OUT/slow: the crates and functions that took the most instructions and
# memory. OUT/run: programs compiled and run against rustc's; one that ran last round and fails now is a loss, and
# so is a program whose bytes depend on the process that builds it.
# OUT/before/: the last round. Workers read OUT and fix causes; they never score everything.
set -euo pipefail
[ $# -eq 1 ] || { sed -n '2,15p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
jobs=--jobs=${JOBS:-6}
export PATH="$here/tools/bin:$HOME/.local/zig:$PATH"
# A round that stopped before its ledger does not replace the last one that has it.
if [ -f "$out/ledger" ] || [ ! -d "$out/before" ]; then
    rm -rf "$out/before"; mkdir "$out/before"
    for f in score ledger plan slow worse reject reject.ledger names items bodies flow code run; do [ ! -f "$out/$f" ] || mv "$out/$f" "$out/before/"; done
fi
cd "$here/compiler"
zig build dev # A new checkout has no tools yet.
dev mains
ladder=zig-out/bin/blaze-ladder
corpus=$HOME/.blaze/corpus
# ZIG_SLOT: every worker waits for this score, so its build does not queue behind theirs.
ZIG_SLOT=1 zig build ladder-score
# SCRIPTS=0 scores with the build outputs and macro programs that exist.
if [ "${SCRIPTS:-1}" != 0 ] && ! "$ladder" --ready "$corpus" ${ALL:+--all}; then
    ZIG_SLOT=1 zig build host-scripts
    # Exit 1 is a script that was refused: its crates say so.
    # A crate that is for another system needs what its scripts say there. The last score knows which.
    systems=
    if [ -f "$out/before/ledger" ]; then systems=--systems=$out/before/ledger; fi
    "$ladder" --scripts "$corpus" ${ALL:+--all} ${systems:+"$systems"} "$jobs" > "$out/scripts" 2>&1 || [ $? -eq 1 ] || { tail -5 "$out/scripts"; exit 1; }
    tail -1 "$out/scripts"
fi
without=
if [ "${SCRIPTS:-1}" = 0 ]; then without=--without-outputs; fi
since=
if [ -z "${FULL:-}" ] && [ -f "$out/before/ledger" ]; then since=--since=$out/before/ledger; fi
{ git log -1 --date=iso --format='%h %cd %s'; "$ladder" --score ${ALL:+--all} ${without:+"$without"} ${since:+"$since"} --ledger="$out/ledger" "$jobs" 2>&1; } | tee "$out/score"
"$ladder" --slow "$out/ledger" > "$out/slow"
# A cause in the plan may be fixed since: the plan names the commit that was scored.
{ git log -1 --date=iso --format='Scored at %h, %cd. What landed since may have fixed a cause: git log --oneline --no-merges %h.. -- compiler/src/rust'; "$ladder" --plan "$out/ledger"; } > "$out/plan"
sed -nE '/^[0-9]+\. /p' "$out/plan" | head -3 | cut -c1-200
worse=0
if [ -f "$out/before/ledger" ]; then
    "$ladder" --compare "$out/before/ledger" "$out/ledger" > "$out/worse" 2>&1 || worse=$?
    [ $worse -eq 0 ] || head -40 "$out/worse"
fi
# rustc's tests at the commit whose library is pinned. They are data: nothing in them ever runs.
commit=$(sed -nE 's/^const commit = "([0-9a-f]{40})";/\1/p' src/rust/probe.zig)
ui=$HOME/.blaze/ui/$commit
if [ ! -d "$ui" ]; then
    mkdir -p "$HOME/.blaze/ui"; new=$(mktemp -d "$HOME/.blaze/ui/new.XXXXXX")
    git -C "$new" init -q
    git -C "$new" sparse-checkout set --no-cone /tests/ui/
    git -C "$new" fetch -q --depth 1 --filter=blob:none https://github.com/rust-lang/rust "$commit"
    git -C "$new" -c core.hooksPath=/dev/null -c remote.origin.url=https://github.com/rust-lang/rust -c remote.origin.promisor=true checkout -q "$commit"
    mv "$new" "$ui"
fi
"$ladder" "$ui/tests/ui" --rung=reject --ledger="$out/reject.ledger" "$jobs" > "$out/reject" 2>&1 || { tail -3 "$out/reject"; exit 1; }
head -4 "$out/reject" | tee -a "$out/score"
if [ -f "$out/before/reject.ledger" ]; then
    code=0
    "$ladder" --compare "$out/before/reject.ledger" "$out/reject.ledger" > "$out/worse.reject" 2>&1 || code=$?
    [ $code -eq 0 ] || { head -40 "$out/worse.reject"; worse=1; }
    cat "$out/worse.reject" >> "$out/worse"; rm "$out/worse.reject"
fi
for rung in names items bodies flow code; do "$ladder" --blockers "$out/ledger" --rung=$rung > "$out/$rung"; done
# Exit 1 is a program that failed, or an error that stopped the rung before its last line.
code=0
"$ladder" src/rust/mono --rung=run ${FULL:+--twice} "$jobs" > "$out/run" 2>&1 || code=$?
# Order can leak in through threads, macros, tables of methods and generics, and these have all of them.
[ -n "${FULL:-}" ] || "$ladder" src/rust/mono --rung=run --twice --only=virtual.rs,closure.rs,std_threads,rayon,derives "$jobs" > "$out/steady" 2>&1 || { rg -q '^steady: FAILED' "$out/steady" || tail -3 "$out/steady"; worse=1; }
{ echo "run: $(rg -c '^run: .* rustc$' "$out/run" || echo 0) programs as rustc's"; rg '^run: .* FAILED' "$out/run" || true; } | tee -a "$out/score"
twice=$out/steady; [ -z "${FULL:-}" ] || twice=$out/run
rg '^steady: ' "$twice" | tee -a "$out/score" || true
! rg -q '^steady: FAILED' "$twice" || worse=1
rg -q '^run: [0-9]+/[0-9]+ programs' "$out/run" || { worse=1; { echo "run stopped with exit $code:"; tail -3 "$out/run"; } | tee -a "$out/score"; }
if [ -f "$out/before/run" ]; then
    ran() { sed -nE 's/^run: ([^ ]+) .* rustc$/\1/p' "$1" | sort -u; }
    comm -23 <(ran "$out/before/run") <(ran "$out/run") | sed 's/^/run lost: /' > "$out/worse.run"
    [ ! -s "$out/worse.run" ] || { cat "$out/worse.run"; worse=1; }
    cat "$out/worse.run" >> "$out/worse"; rm "$out/worse.run"
fi
exit $worse
