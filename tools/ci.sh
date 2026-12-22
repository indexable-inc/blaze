#!/usr/bin/env bash
# CI state and readable logs. Usage: tools/ci.sh [BRANCH | RUN_ID | JOB_ID] [REGEX]
# No regex: every job's state, then each failed job's `FAIL` lines with the test source lines
# that failed, or its last 25 lines when it has none.
# Regex: matching log lines from every finished job. BRANCH defaults to the current one and
# means the newest run of each workflow at its newest commit. Exit: 0 passed, 1 failed, 3 running.
set -euo pipefail
what=${1:-$(git branch --show-current)} regex=${2:-}
repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner)
api() { gh api --allow-escape-sequences "repos/$repo/$1" "${@:2}"; }
row='[.id, .status, (.conclusion // "-"), .name] | @tsv'
if [[ $what =~ ^[0-9]+$ ]]; then
    if ! jobs=$(api "actions/runs/$what/jobs?per_page=100" --paginate --jq ".jobs[] | $row" 2>/dev/null); then
        jobs=$(api "actions/jobs/$what" --jq "$row")
    fi
else
    ref=$(jq -rn --arg b "$what" '$b|@uri')
    runs=$(api "actions/runs?branch=$ref&per_page=30" \
        --jq '.workflow_runs | (.[0].head_sha // "") as $s | map(select(.head_sha == $s)) | unique_by(.workflow_id) | .[].id')
    [ -n "$runs" ] || { echo "ci: no runs for branch $what (GitHub lists a new push after a few seconds)" >&2; exit 2; }
    jobs=$(for r in $runs; do api "actions/runs/$r/jobs?per_page=100" --paginate --jq ".jobs[] | $row"; done)
fi
# Drop timestamps, colour, each step's echoed script and everything after the first error.
log() {
    gh api --allow-escape-sequences "repos/$1/actions/jobs/$2/logs" | cut -c30- | perl -ne '
        s/\e\[[0-9;?]*[A-Za-z]//g; s/\r//g;
        if (/^##\[group\]/) { $in = 1 } elsif (/^##\[endgroup\]/) { $in = 0; next }
        next if $in || /^\s*$/ || /^##\[debug/; print; exit if /^##\[error\]/'
}
export -f log
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
want=failure; [ -z "$regex" ] || want=completed
printf '%s\n' "$jobs" | awk -F'\t' -v w="$want" '$2 == w || $3 == w {print $1}' |
    xargs -P 12 -I{} bash -c 'log "$1" "$2" > "$3/$2" 2>&1' _ "$repo" {} "$dir"
[ -n "$regex" ] || printf '%s\n' "$jobs"
while IFS=$'\t' read -r id _ _ name; do
    [ -f "$dir/$id" ] || continue
    if [ -n "$regex" ]; then
        { rg -- "$regex" "$dir/$id" || true; } | cut -c1-400 | sed "s|^|$name: |"
    else
        printf '\n== %s (tools/ci.sh %s REGEX)\n' "$name" "$id"
        if rg -q '^FAIL ' "$dir/$id"; then
            rg -B1 -A4 -- '^FAIL |^expected|\) in test\.|0x[0-9a-f]+ in test\.|: Test[A-Z]\w+$' "$dir/$id" | cut -c1-300 | tail -40
        else
            tail -25 "$dir/$id" | cut -c1-400
        fi
    fi
done <<< "$jobs"
case $jobs in *$'\tfailure\t'* | *$'\ttimed_out\t'*) exit 1 ;; *$'\tqueued\t'* | *$'\tin_progress\t'*) exit 3 ;; esac
