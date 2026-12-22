#!/usr/bin/env bash
# The whole gate, as tools/land.sh runs it: `zig build gate` and, on an Apple Silicon Mac, at the same
# time the same tests as an x86-64 program under Rosetta, because the native suite executes no x86 code.
set -uo pipefail
cd "$(dirname "$0")/.."
# A new checkout has no tools yet.
(cd compiler && zig build dev) || exit
tools/bin/dev mains
logs=$(mktemp -d)
rosetta=
if [ "$(uname -sm)" = "Darwin arm64" ]; then
    tools/bin/dev fast test gate > "$logs/x86-64" 2>&1 &
    rosetta=$!
fi
failed=()
(cd compiler && zig build gate --summary all) > "$logs/gate" 2>&1 || failed+=(gate)
[ -z "$rosetta" ] || wait "$rosetta" || failed+=(x86-64)
for run in ${failed[@]+"${failed[@]}"}; do
    grep -E '^FAIL|^dev|error:|passed,|no test has' "$logs/$run" | head -40 >&2 || tail -20 "$logs/$run" >&2
    echo "gate: $run failed; full log: $logs/$run" >&2
done
[ ${#failed[@]} = 0 ] || exit 1
grep -E 'passed,' "$logs/gate"
if [ -n "$rosetta" ]; then
    for run in gate x86-64; do grep '^SKIP ' "$logs/$run" | sort > "$logs/$run.skipped" || true; done
    # Skipped only there: the test needs an aarch64 host.
    echo "x86-64 under Rosetta: $(grep -E 'passed,' "$logs/x86-64"); $(comm -13 "$logs/gate.skipped" "$logs/x86-64.skipped" | wc -l | tr -d ' ') of the skipped need aarch64"
fi
rm -rf "$logs"
