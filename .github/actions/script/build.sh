#!/usr/bin/env bash
# `build.sh DIR KEY JOB`: builds the job-scoped Rust scripts (`bins.sh JOB`) as standalone AOT
# binaries with the pinned v2 `blaze` on PATH (.github/blaze-cli-version; zero cargo, zero rustc)
# and places them at DIR/<name> with DIR/KEY holding KEY.
#
# For `job=scripts` (28 gate scripts in package `scripts`), builds ONE multicall binary
# `blaze-scripts` and symlinks every script name to `blaze-scripts` (~20x faster cold builds and
# ~28x smaller cache artifacts).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
die() { echo "::error::$*" >&2; echo "build.sh: $*" >&2; exit 1; }
[ $# = 3 ] || die "takes DIR, KEY, and JOB, not: $*"
dir=$1 key=$2 job=$3

command -v blaze >/dev/null 2>&1 || die "no blaze on PATH (.github/blaze-cli-version names $(cat .github/blaze-cli-version))"

# Scrub caller environment variables so the cache key covers the build.
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTDOCFLAGS RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER \
  CARGO_BUILD_TARGET CARGO_BUILD_JOBS CARGO_INCREMENTAL BLAZE_BACKEND BLAZE_OPT BLAZE_EMIT
for name in $(env | sed -nE 's/^(CARGO_PROFILE_[A-Z0-9_]*|CARGO_TARGET_[A-Z0-9_]*)=.*/\1/p'); do unset "$name"; done

run_bounded() {
  local secs=$1; shift
  if command -v timeout >/dev/null 2>&1; then
    timeout -k 30 "$secs" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout -k 30 "$secs" "$@"
  else
    "$@"
  fi
}

# Mechanical tripwire for the one-release `0.20261203.1` `--aot-experimental` stopgap:
# On Linux ARM64 `0.20261203.1`, slot-JIT binaries hit `thread_locals.rs:219` (`TlsRoot` bit-63),
# fixed in PR #3078. Gate `--aot-experimental` strictly to `0.20261203.1` so bumping the pin
# forces immediate deletion and a switch to fast default JIT (`blaze build` / `blaze run`).
AOT_STOPGAP_VERSION="0.20261203.1"
if [ -n "${BLAZE_CLI_VERSION_OVERRIDE:-}" ]; then
  pinned_blaze_ver="${BLAZE_CLI_VERSION_OVERRIDE#v}"
elif [ -f .github/blaze-cli-version ]; then
  pinned_blaze_ver=$(tr -d '[:space:]' < .github/blaze-cli-version)
  pinned_blaze_ver="${pinned_blaze_ver#v}"
else
  die "missing .github/blaze-cli-version (and BLAZE_CLI_VERSION_OVERRIDE unset)"
fi
if [ "$pinned_blaze_ver" != "$AOT_STOPGAP_VERSION" ]; then
  die "pinned blaze version is '$pinned_blaze_ver' (stopgap gated strictly to '$AOT_STOPGAP_VERSION'): delete the 0.20261203.1 --aot-experimental stopgap in .github/actions/script/build.sh (TlsRoot fixed in PR #3078) and switch to fast default JIT (blaze build / blaze run)"
fi

pkg=$("$here/bins.sh" --package "$job")
bins_arr=()
while IFS= read -r name; do
  [ -n "$name" ] || continue
  bins_arr+=("$name")
done <<< "$("$here/bins.sh" "$job")"

[ "${#bins_arr[@]}" -gt 0 ] || die "bins.sh $job returned no binaries"

real_home="$HOME"
base_home="${BLAZE_HOME:-$real_home/.blaze}"
export CARGO_HOME="${CARGO_HOME:-$real_home/.cargo}"
fresh="$dir.new"
rm -rf "$fresh"
mkdir -p "$fresh"

build_one() {
  local bin_name=$1
  local out_path=$2
  local t0 t1
  t0=$(date +%s)
  if ! HOME="$real_home" BLAZE_HOME="$base_home" run_bounded 1800 blaze build --aot-experimental -p "$pkg" --bin "$bin_name" -o "$out_path"; then
    echo "build.sh: blaze build --aot-experimental -p $pkg --bin $bin_name failed" >&2
    return 1
  fi
  if [ ! -x "$out_path" ]; then
    echo "build.sh: blaze build produced no executable at $out_path" >&2
    return 1
  fi
  t1=$(date +%s)
  echo "build.sh: built ${pkg}::${bin_name} in $((t1 - t0))s"
}

total_start=$(date +%s)

if [ "$pkg" = "scripts" ] && [ "${#bins_arr[@]}" -gt 1 ]; then
  # Single multicall binary + relative symlinks for all requested gate scripts.
  build_one "blaze-scripts" "$fresh/blaze-scripts" || die "blaze build --aot-experimental -p scripts --bin blaze-scripts failed"
  for name in "${bins_arr[@]}"; do
    ln -sf blaze-scripts "$fresh/$name"
    [ -x "$fresh/$name" ] || die "symlink $fresh/$name -> blaze-scripts is not executable"
  done
else
  for name in "${bins_arr[@]}"; do
    build_one "$name" "$fresh/$name" || die "blaze build --aot-experimental -p $pkg --bin $name failed"
  done
fi

total_end=$(date +%s)
echo "$key" > "$fresh/KEY"
rm -rf "$dir"
mv "$fresh" "$dir"
echo "build.sh: ${#bins_arr[@]} script(s) for job '$job' in $((total_end - total_start))s ($dir under $key)"
