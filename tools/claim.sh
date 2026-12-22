#!/usr/bin/env bash
# Who fixes which cause, across all checkouts of this repo on this machine, so that no two workers fix the same one.
# Usage: tools/claim.sh                 every claim, oldest first
#        tools/claim.sh CAUSE [note]    take it, before the first edit; exit 1 names the branch that has it
#        tools/claim.sh --plan PLAN     a round's plan, each cause with who holds it or FREE: pick a FREE one
#        tools/claim.sh --done CAUSE    give it back: fixed and merged, or dropped
# CAUSE is spelled as in the score (GapOutlives, argument_count). Two errors often share one bug: once you know the
# function to change, claim that too (paths.zig.path), before the edit. Same rule for finding a claim: look for both. A claim whose branch is gone is free.
set -euo pipefail
dir=$(cd "$(git rev-parse --git-common-dir)" && pwd)/claims
mkdir -p "$dir"
case ${1-} in
    '') for f in $(ls -tr "$dir"); do printf '%s  %s\n' "$f" "$(cat "$dir/$f")"; done; exit 0 ;;
    --plan)
        [ -f "${2-}" ] || { echo "claim: no plan at '${2-}'" >&2; exit 2; }
        # A claim may name one shape of a cause (no_method.opaque_deref_clone): that is told, and the rest is free.
        for f in "$dir"/*; do [ ! -f "$f" ] || printf '%s\t%s\n' "${f##*/}" "$(cut -d' ' -f1 "$f")"; done |
            awk -F'\t' 'NR==FNR { held[$1]=$2; i=index($1,"."); if (i) { b=substr($1,1,i-1); part[b]=part[b] " " substr($1,i+1) "=" $2 }; next }
                $0 ~ /^    [a-z]+ [A-Za-z0-9_]+: [0-9]+ crates/ { split($0,w,/[ :]+/); c=w[3]; print $0 "  " (c in held ? held[c] : "FREE") (c in part ? " parts:" part[c] : "") }' - "$2"
        exit 0 ;;
    --done) [ $# -eq 2 ] || { sed -n '3,7p' "$0" >&2; exit 2; }; cause=$2 ;;
    *) cause=$1 ;;
esac
case $cause in *[!A-Za-z0-9_.-]*|-*|.*) echo "claim: a cause is one word: $cause" >&2; exit 2 ;; esac
f=$dir/$cause
# A claim is freed with its branch, so a checkout without one cannot hold any.
me=$(git symbolic-ref -q --short HEAD) || { echo "claim: this checkout is on no branch" >&2; exit 2; }
holder=$(cut -d' ' -f1 "$f" 2>/dev/null || true)
if [ -n "$holder" ] && [ "$holder" != "$me" ]; then
    if git show-ref -q --verify "refs/heads/$holder"; then echo "claim: $cause is held: $(cat "$f")" >&2; exit 1; fi
    rm "$f"
fi
if [ "$1" = --done ]; then rm -f "$f"; exit 0; fi
[ -z "$holder" ] || [ "$holder" != "$me" ] || exit 0
# noclobber creates the file or fails, so two that ask at once cannot both have it.
(set -C; printf '%s %s %s\n' "$me" "$(date +%H:%M)" "${2-}" > "$f") 2>/dev/null || { echo "claim: $cause is held: $(cat "$f")" >&2; exit 1; }
