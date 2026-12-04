#!/usr/bin/env bash
# `build.sh DIR KEY JOB`: builds the job-scoped Rust scripts (`bins.sh JOB`) as standalone AOT
# binaries with the pinned v2 `blaze` on PATH (.github/blaze-cli-version; zero cargo, zero rustc)
# and places them at DIR/<name> with DIR/KEY holding KEY.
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

# Newer blaze releases (post-v0.20261127.1) use `--aot-experimental` for standalone AOT executables
# (replacing the removed `--standalone` flag).
if blaze build --help 2>&1 | grep -q -- '--aot-experimental'; then
  aot_flag="--aot-experimental"
else
  aot_flag="--standalone"
fi

# Temporary one-time pure-blaze bootstrap hop: blaze 0.20261202.1 predates #3036 (confined
# proc-macros + removal of `[workspace.metadata.blaze.unsafe-scripts]` from Cargo.toml). Pass the
# exact pre-#3036 allowlist ONLY when building with 0.20261202.1; remove once v0.20261203.0 ships.
extra_flags=()
case "$(blaze --version 2>/dev/null || true)" in
  "blaze 0.20261202.1 "*|"blaze 0.20261202.1")
    extra_flags=(
      --allow-unsafe-script=asn1-rs-derive
      --allow-unsafe-script=asn1-rs-impl
      --allow-unsafe-script=blake3
      --allow-unsafe-script=blaze-cli
      --allow-unsafe-script=blaze-emit
      --allow-unsafe-script=displaydoc
      --allow-unsafe-script=ring
      --allow-unsafe-script=serde_derive
      --allow-unsafe-script=thiserror-impl
    )
    ;;
esac

pkg=$("$here/bins.sh" --package "$job")
bins=$("$here/bins.sh" "$job")
fresh="$dir.new"
rm -rf "$fresh"
mkdir -p "$fresh"
total_start=$(date +%s)
while IFS= read -r name; do
  [ -n "$name" ] || continue
  t0=$(date +%s)
  if ! run_bounded 1800 blaze build "$aot_flag" ${extra_flags[@]+"${extra_flags[@]}"} -p "$pkg" --bin "$name" -o "$fresh/$name"; then
    die "blaze build $aot_flag -p $pkg --bin $name failed"
  fi
  [ -x "$fresh/$name" ] || die "blaze build $aot_flag produced no executable at $fresh/$name"
  t1=$(date +%s)
  echo "build.sh: built $pkg::$name in $((t1 - t0))s"
done <<< "$bins"
total_end=$(date +%s)
echo "$key" > "$fresh/KEY"
rm -rf "$dir"
mv "$fresh" "$dir"
echo "build.sh: $(ls "$dir" | grep -vx KEY | wc -l | tr -d ' ') scripts for job '$job' in $((total_end - total_start))s ($dir under $key)"
