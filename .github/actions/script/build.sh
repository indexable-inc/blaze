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
bins_arr=()
while IFS= read -r name; do
  [ -n "$name" ] || continue
  bins_arr+=("$name")
done <<< "$("$here/bins.sh" "$job")"

[ "${#bins_arr[@]}" -gt 0 ] || die "bins.sh $job returned no binaries"

# Determine bounded parallel build jobs for Stage 2 (after Stage 1 warms shared `scripts` deps once).
cores=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)
default_jobs=$(( cores / 2 ))
if [ "$default_jobs" -lt 2 ]; then default_jobs=2; fi
if [ "$default_jobs" -gt 4 ]; then default_jobs=4; fi
max_jobs="${BLAZE_SCRIPT_BUILD_JOBS:-$default_jobs}"
if [ "$max_jobs" -lt 1 ]; then max_jobs=1; fi

workers_flag=()
if [ "$max_jobs" -gt 1 ] && blaze build --help 2>&1 | grep -q -- '--workers'; then
  per_job_workers=$(( cores / max_jobs ))
  if [ "$per_job_workers" -lt 1 ]; then per_job_workers=1; fi
  workers_flag=(--workers "$per_job_workers")
fi

fresh="$dir.new"
log_dir="$dir.logs"
rm -rf "$fresh" "$log_dir"
mkdir -p "$fresh" "$log_dir"
trap 'rm -rf "$log_dir"' EXIT

build_one() {
  local name=$1
  local use_worker_cap=$2
  local t0 t1
  local wargs=()
  if [ "$use_worker_cap" = "true" ] && [ "${#workers_flag[@]}" -gt 0 ]; then
    wargs=("${workers_flag[@]}")
  fi
  t0=$(date +%s)
  if ! run_bounded 1800 blaze build "$aot_flag" ${wargs[@]+"${wargs[@]}"} ${extra_flags[@]+"${extra_flags[@]}"} -p "$pkg" --bin "$name" -o "$fresh/$name"; then
    echo "build.sh: blaze build $aot_flag -p $pkg --bin $name failed" >&2
    return 1
  fi
  if [ ! -x "$fresh/$name" ]; then
    echo "build.sh: blaze build $aot_flag produced no executable at $fresh/$name" >&2
    return 1
  fi
  t1=$(date +%s)
  echo "build.sh: built $pkg::$name in $((t1 - t0))s"
}

total_start=$(date +%s)

# Stage 1: build the first script serially so shared `$pkg` dependencies warm ~/.blaze/store once.
first_bin="${bins_arr[0]}"
build_one "$first_bin" "false" || die "blaze build $aot_flag -p $pkg --bin $first_bin failed"

# Stage 2: fan out remaining scripts with bounded parallel jobs against the warmed store.
if [ "${#bins_arr[@]}" -gt 1 ]; then
  if [ "$max_jobs" -le 1 ]; then
    for ((i = 1; i < ${#bins_arr[@]}; i++)); do
      name="${bins_arr[$i]}"
      build_one "$name" "false" || die "blaze build $aot_flag -p $pkg --bin $name failed"
    done
  else
    echo "build.sh: building remaining $(( ${#bins_arr[@]} - 1 )) script(s) with max_jobs=${max_jobs} (cores=${cores})"
    pids=()
    names=()
    failed_bin=""
    reap_batch() {
      local idx pid bname
      for ((idx = 0; idx < ${#pids[@]}; idx++)); do
        pid="${pids[$idx]}"
        bname="${names[$idx]}"
        if ! wait "$pid"; then
          failed_bin="$bname"
        fi
        cat "$log_dir/$bname.log" 2>/dev/null || true
      done
      pids=()
      names=()
      if [ -n "$failed_bin" ]; then
        die "blaze build $aot_flag -p $pkg --bin $failed_bin failed"
      fi
    }
    for ((i = 1; i < ${#bins_arr[@]}; i++)); do
      name="${bins_arr[$i]}"
      (
        build_one "$name" "true"
      ) > "$log_dir/$name.log" 2>&1 &
      pids+=("$!")
      names+=("$name")
      if [ "${#pids[@]}" -ge "$max_jobs" ]; then
        reap_batch
      fi
    done
    if [ "${#pids[@]}" -gt 0 ]; then
      reap_batch
    fi
  fi
fi
total_end=$(date +%s)
echo "$key" > "$fresh/KEY"
rm -rf "$dir"
mv "$fresh" "$dir"
echo "build.sh: $(ls "$dir" | grep -vx KEY | wc -l | tr -d ' ') scripts for job '$job' in $((total_end - total_start))s ($dir under $key)"
