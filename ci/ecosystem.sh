#!/usr/bin/env bash
# Build and smoke-test the open-source projects in ci/ecosystem.json with the `blaze` on PATH.
# Usage: ci/ecosystem.sh [project]. Exits 1 if a "stable-required" project fails.
# "climbing" projects are reported and never fail the run.
set -uo pipefail
cd "$(dirname "$0")/.."
root=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
only=${1:-}
summary=${GITHUB_STEP_SUMMARY:-/dev/null}
failed=0
ran=0
printf '| Project | Tier | Result | Seconds |\n|---|---|---|---|\n' >> "$summary"

run_project() { # name repo ref path, smoke commands on stdin
    local dir=$work/$1 command
    if [ -n "$4" ]; then
        dir=$root/$4
    else
        git init -q "$dir" && git -C "$dir" fetch -q --depth 1 "$2" "$3" &&
            git -C "$dir" checkout -q FETCH_HEAD || { result="could not fetch $3"; return 1; }
    fi
    while IFS= read -r command; do
        echo "+ $command"
        (cd "$dir" && bash -euo pipefail -c "$command" < /dev/null) || { result="failed: $command"; return 1; }
    done
    result=passed
}

projects=$(jq -ce --arg only "$only" '.projects[] | select($only == "" or .name == $only)' ci/ecosystem.json) ||
    { echo "no project named '$only' in ci/ecosystem.json" >&2; exit 2; }
while IFS= read -r project; do
    field() { jq -r --arg key "$1" '.[$key] // ""' <<< "$project"; }
    name=$(field name) tier=$(field tier)
    echo "::group::$name ($tier)"
    SECONDS=0
    if ! run_project "$name" "$(field repo)" "$(field ref)" "$(field path)" < <(jq -r '.smoke[]' <<< "$project"); then
        case $tier in
            climbing) echo "::warning::$name: $result" ;;
            *) echo "::error::$name: $result"; failed=$((failed + 1)) ;;
        esac
    fi
    echo "::endgroup::"
    echo "$name: $result (${SECONDS} s)"
    printf '| %s | %s | %s | %s |\n' "$name" "$tier" "${result//|/\\|}" "$SECONDS" >> "$summary"
    ran=$((ran + 1))
done <<< "$projects"
echo "$ran projects, $failed required failures"
[ "$failed" -eq 0 ]
