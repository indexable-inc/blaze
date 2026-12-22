#!/usr/bin/env bash
# Run one Codex worker on a brief, resuming it until its report starts with DONE or BLOCKED.
# Usage: tools/worker.sh BRIEF.md CHECKOUT [ROUNDS=4] [SESSION]     run it in the background
# Beside the brief: .out (last report), .reports (all), .log. A round without a commit ends it.
# The worker commits locally; review, then land with LAND=merge while it goes on.
set -euo pipefail
[ $# -ge 2 ] && [ -s "$1" ] && [ -d "$2" ] || { sed -n '2,5p' "$0" >&2; exit 2; }
brief=$(realpath "$1") slot=$(realpath "$2") rounds=${3:-4} id=${4:-}
base=${brief%.*}
opts=(--yolo -m gpt-6.3-astra -c model_reasoning_effort="${EFFORT:-medium}" -c service_tier=fast)
cd "$slot"
next='Read your brief again, it may have changed: BRIEF_PATH. Continue with its next unfinished step. Merge origin/main first. Do not stop at
a milestone: commit and go on. Finish only when every step is done or something outside your files
blocks all of them. Start the final report with one word: DONE, BLOCKED (say by what) or PARTIAL.'
next=${next/BRIEF_PATH/$brief}
for ((i = 1; i <= rounds; i++)); do
    before=$(git rev-parse HEAD)
    if [ -z "$id" ]; then
        codex exec --subagents "${opts[@]}" -C "$slot" -o "$base.out" - < "$brief" > "$base.log" 2>&1
        id=$(sed -n 's/^session id: //p' "$base.log" | head -1)
        [ -n "$id" ] || { echo "worker: no session id in $base.log" >&2; exit 1; }
    else
        codex exec resume "$id" "${opts[@]}" -o "$base.out" - <<< "$next" >> "$base.log" 2>&1
    fi
    { echo "== round $i, $(date +%H:%M), session $id"; cat "$base.out"; echo; } >> "$base.reports"
    if tr -d '*#' < "$base.out" | head -1 | grep -qE '^ *(DONE|BLOCKED)'; then break; fi
    [ "$(git rev-parse HEAD)" != "$before" ] || { echo "worker: round $i made no commit" >> "$base.reports"; break; }
done
cat "$base.reports"
