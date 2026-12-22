#!/usr/bin/env bash
# Land the current branch on main: merge main in, gate, push, pull request, squash merge.
# Usage: tools/land.sh "Title" BODY.md     (from a clean checkout, on a branch)
# LAND=merge keeps the commits, for a branch whose author goes on working on it.
# Stops at the first failure and leaves the branch with main merged in.
set -euo pipefail
[ $# -eq 2 ] && [ -s "$2" ] || { sed -n '2,5p' "$0" >&2; exit 2; }
title=$1
body=$(cat "$2")
cd "$(git rev-parse --show-toplevel)"
# The shared Mac keeps the pinned Zig beside another version.
[ -x "$HOME/.local/zig/zig" ] && export PATH="$HOME/.local/zig:$PATH"
branch=$(git branch --show-current)
[ -n "$branch" ] && [ "$branch" != main ] || { echo "land: check out a branch first" >&2; exit 2; }
[ -z "$(git status --porcelain)" ] || { echo "land: commit or remove these first:" >&2; git status --short >&2; exit 2; }
# A stalled transfer fails in 15 s instead of hanging.
export GIT_TERMINAL_PROMPT=0 GIT_HTTP_LOW_SPEED_LIMIT=1000 GIT_HTTP_LOW_SPEED_TIME=15
retry() { "$@" || { echo "land: retrying: $*" >&2; "$@"; }; }

retry git fetch -q origin main
# Squashed at the end, so a merge gives the same result and keeps resolved conflicts resolved.
git merge -q --no-edit origin/main
if ! git diff --quiet origin/main HEAD -- compiler; then
    # Merged branches are often unformatted. That is not a reason to run the gate twice.
    (cd compiler && zig fmt . > /dev/null)
    git diff --quiet || git commit -qam "Format"
    log=$(mktemp)
    if ! (cd compiler && zig build gate --summary all) > "$log" 2>&1; then
        grep -E '^FAIL|error:|passed,' "$log" | head -40 >&2 || true
        echo "land: the gate failed; full log: $log" >&2
        exit 1
    fi
    grep -E 'passed,' "$log"
    rm -f "$log"
fi
retry git push -q -u origin "$branch"
gh pr view "$branch" --json url --jq .url 2>/dev/null ||
    gh pr create --head "$branch" --base main --title "$title" --body "$body"
gh pr edit "$branch" --title "$title" --body "$body" > /dev/null
gh pr merge "$branch" "--${LAND:-squash}" --admin --subject "$title"
[ "$(gh pr view "$branch" --json state --jq .state)" = MERGED ]
echo "land: merged"
