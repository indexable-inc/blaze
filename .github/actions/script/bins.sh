#!/usr/bin/env bash
# `bins.sh JOB`: prints the sorted, deduplicated list of `<pkg>/src/bin/<name>.rs` binaries
# needed by caller job JOB (`scripts`, `lean`, or `release`).
# `bins.sh --package JOB`: prints the workspace package (`scripts` or `scripts-release`) for JOB.
# One home shared by action.yml, key.sh, build.sh and check.sh so cache keys, builds and cache
# checks never drift.
set -euo pipefail
die() { echo "::error::$*" >&2; echo "bins.sh: $*" >&2; exit 1; }

mode=bins
if [ $# = 2 ] && [ "$1" = "--package" ]; then
  mode=package
  job=$2
elif [ $# = 1 ]; then
  job=$1
else
  die "takes [--package] JOB (scripts, lean, or release), not: $*"
fi

case "$job" in
  lean)
    pkg="scripts"
    bins="lean_gate"
    ;;
  release)
    pkg="scripts-release"
    bins=$(printf '%s\n' library_archive r2_put toolchain_cut)
    ;;
  scripts)
    pkg="scripts"
    [ -f tools/gate.txt ] || die "no tools/gate.txt in $(pwd -P): run from the checkout's top"
    [ -f scripts/src/bin/blaze_scripts.rs ] || die "no scripts/src/bin/blaze_scripts.rs in $(pwd -P)"
    bins=$(
      {
        echo gate
        echo blaze_scripts
        echo changed
        sed -nE 's/.*\$BLAZE_SCRIPTS\/([A-Za-z0-9_-]+).*/\1/p' tools/gate.txt
        sed -nE 's/^[[:space:]]*\("([a-z0-9_]+)",[[:space:]]+[a-z0-9_]+::run_cli\),$/\1/p' scripts/src/bin/blaze_scripts.rs
      } | LC_ALL=C sort -u
    )
    ;;
  *)
    die "unknown job '$job' (expected scripts, lean, or release)"
    ;;
esac

if [ "$mode" = package ]; then
  printf '%s\n' "$pkg"
  exit 0
fi

[ -n "$bins" ] || die "job '$job' resolved to no scripts"
while IFS= read -r name; do
  [ -f "$pkg/src/bin/$name.rs" ] || die "job '$job' requires '$name', which has no $pkg/src/bin/$name.rs"
  printf '%s\n' "$name"
done <<< "$bins"
