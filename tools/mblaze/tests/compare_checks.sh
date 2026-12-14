#!/bin/sh
# From the repository root: sh tools/mblaze/tests/compare_checks.sh BASELINE FINAL
# A compiler diagnostic (exit 1) is a valid comparison result on this tree.
set -eu
export LC_ALL=C
baseline=${1:?expected baseline and final binary paths}
final=${2:?expected final binary path}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/mblaze-checks.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 2' HUP INT TERM

measure() {
    prefix=$tmp/$1
    shift
    rc=0
    # Save the command's stderr on fd 3 before redirecting time's stderr.
    { /usr/bin/time -p sh -c 'exec "$@" 2>&3 3>&-' sh "$@" 2>"$prefix.time" || rc=$?; } \
        >"$prefix.out" 3>"$prefix.err"
    printf '%s\n' "$rc" >"$prefix.status"
    printf '%s status=%s stdout=%dB stderr=%dB ' "${prefix##*/}" "$rc" \
        "$(wc -c <"$prefix.out")" "$(wc -c <"$prefix.err")"
    cat "$prefix.time"
    if [ "$rc" -gt 1 ]; then cat "$prefix.err" >&2; exit "$rc"; fi
}

failed=0
compare() {
    workload=$1
    shift
    for jobs in 1 4; do
        measure "$workload-j$jobs" "$final" -j "$jobs" "$@"
        for part in out err status; do
            cmp "$tmp/$workload-before.$part" "$tmp/$workload-j$jobs.$part" || failed=1
        done
    done
}

set -- --check --workspace crates/blaze-bootstrap crates/blaze-bootstrap/src/main.rs
measure bootstrap-before "$baseline" "$@"
compare bootstrap "$@"

# Older binaries lack --check-crates. Include graph discovery in the timing.
echo 'code-before uses --print-graph and one --workspace-pkg process per crate'
measure code-before sh -eu -c '
    "$1" --workspace crates/blaze-code --print-graph >"$2" || exit 2
    test -s "$2" || exit 2
    rc=0
    while read -r index name path; do
        "$1" --check --workspace crates/blaze-code --workspace-pkg "$name" </dev/null ||
            { rc=$?; [ "$rc" -eq 1 ] || exit "$rc"; }
    done <"$2"
    exit "$rc"
' sh "$baseline" "$tmp/graph"
compare code --check --workspace crates/blaze-code --check-crates
exit "$failed"
