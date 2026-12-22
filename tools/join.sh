#!/usr/bin/env bash
# Join branches into the current one, one at a time. A branch stays only if every test that passed before still passes.
# Usage: tools/join.sh BRANCH...     OUT=dir for logs (default: a new temporary directory)
# Per branch: joined, or left out with its conflicts or the tests it broke. Exit 1 when any was left out.
# Branches that pass alone still break each other: here the one that did it is named before anything lands.
set -euo pipefail
[ $# -gt 0 ] || { sed -n '2,5p' "$0" >&2; exit 2; }
cd "$(git rev-parse --show-toplevel)"
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "join: commit or remove your changes first" >&2; exit 2; }
export PATH="$PWD/tools/bin:$HOME/.local/zig:$PATH"
out=${OUT:-$(mktemp -d)}; mkdir -p "$out"
# Prints the names of failing tests. A build that stops before the tests prints its first errors.
failing() {
    local code=0
    (cd compiler && zig build test) > "$1" 2>&1 || code=$?
    [ $code = 0 ] && return
    rg -q ' passed, ' "$1" && { rg -o '^FAIL [^:]+' "$1" | sort; return; }
    echo "does not build: $(rg -m1 'error:' "$1" || tail -1 "$1")"
}
failing "$out/start.log" > "$out/known"
[ ! -s "$out/known" ] || { echo "already failing before any join:"; sed 's/^/    /' "$out/known"; }
left=0
for branch; do
    before=$(git rev-parse HEAD)
    name=${branch//\//-}
    if ! git merge -q --no-edit "$branch" > "$out/$name.merge" 2>&1; then
        files=$(git diff --name-only --diff-filter=U)
        git merge --abort 2> /dev/null || true
        echo "left out $branch: conflicts"; sed 's/^/    /' <<< "${files:-$(tail -3 "$out/$name.merge")}"
        left=1; continue
    fi
    [ "$(git rev-parse HEAD)" != "$before" ] || { echo "joined $branch: nothing new"; continue; }
    failing "$out/$name.log" > "$out/now"
    broke=$(comm -13 "$out/known" "$out/now")
    if [ -n "$broke" ]; then
        # The joined commit stays reachable for the branch's worker, to fix on the joined code.
        git branch -f "join/$name" HEAD; git reset -q --hard "$before"
        echo "left out $branch: broke tests; merge join/$name and fix there; log $out/$name.log"; sed 's/^/    /' <<< "$broke"
        left=1; continue
    fi
    mv "$out/now" "$out/known"
    echo "joined $branch: $(rg -o '[0-9]+ passed.* failed' "$out/$name.log" | tail -1)"
done
exit $left
