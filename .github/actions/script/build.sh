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

# Build scripts as standalone AOT executables (`--aot-experimental`, zero cargo, zero rustc).
# On Linux ARM64 `0.20261203.1`, slot-JIT binaries hit `thread_locals.rs:219` (`TlsRoot` bit-63),
# whereas standalone AOT binaries run natively.
# Each parallel worker gets its own isolated `BLAZE_HOME` (`store/` private per worker; read-only
# `bin`/`toolchain`/`warm-toolchain`/`c-cache`/`native-sysroot-v1`/`sources` symlinked from the
# primary home) so concurrent `blaze build` processes never race on `checkpoint_export_roots`.
pkg=$("$here/bins.sh" --package "$job")
bins_arr=()
while IFS= read -r name; do
  [ -n "$name" ] || continue
  bins_arr+=("$name")
done <<< "$("$here/bins.sh" "$job")"

[ "${#bins_arr[@]}" -gt 0 ] || die "bins.sh $job returned no binaries"

cores=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)
default_jobs=$(( cores / 8 ))
if [ "$default_jobs" -lt 1 ]; then default_jobs=1; fi
if [ "$default_jobs" -gt 4 ]; then default_jobs=4; fi
max_jobs="${BLAZE_SCRIPT_BUILD_JOBS:-$default_jobs}"
if [ "$max_jobs" -lt 1 ]; then max_jobs=1; fi

workers_flag=()
if [ "$max_jobs" -gt 1 ] && blaze build --help 2>&1 | grep -q -- '--workers'; then
  per_job_workers=$(( cores / max_jobs ))
  if [ "$per_job_workers" -lt 1 ]; then per_job_workers=1; fi
  workers_flag=(--workers "$per_job_workers")
fi

real_home="$HOME"
base_home="${BLAZE_HOME:-$real_home/.blaze}"
export CARGO_HOME="${CARGO_HOME:-$real_home/.cargo}"
fresh="$dir.new"
log_dir="$dir.logs"
work_homes="$dir.homes"
rm -rf "$fresh" "$log_dir" "$work_homes"
mkdir -p "$fresh" "$log_dir" "$work_homes"
trap 'rm -rf "$log_dir" "$work_homes" 2>/dev/null || true' EXIT

prepare_worker_home() {
  local slot=$1
  local wh="$work_homes/slot-$slot"
  local wb="$wh/.blaze"
  mkdir -p "$wb"
  chmod 700 "$wb"
  local d
  for d in bin toolchain warm-toolchain c-cache native-sysroot-v1 sources; do
    if [ -e "$base_home/$d" ]; then
      ln -s "$base_home/$d" "$wb/$d"
    fi
  done
  for d in store proc-macro build-script sdk-answers env-secret; do
    if [ -e "$base_home/$d" ]; then
      cp -a "$base_home/$d" "$wb/$d"
    fi
  done
  printf '%s\n' "$wh"
}

build_one() {
  local name=$1
  local use_worker_cap=$2
  local worker_home=$3
  local worker_blaze="$worker_home/.blaze"
  local t0 t1
  local wargs=()
  if [ "$use_worker_cap" = "true" ] && [ "${#workers_flag[@]}" -gt 0 ]; then
    wargs=("${workers_flag[@]}")
  fi
  t0=$(date +%s)
  if ! HOME="$worker_home" BLAZE_HOME="$worker_blaze" run_bounded 1800 blaze build --aot-experimental ${wargs[@]+"${wargs[@]}"} -p "$pkg" --bin "$name" -o "$fresh/$name"; then
    echo "build.sh: blaze build --aot-experimental -p $pkg --bin $name failed" >&2
    return 1
  fi
  if [ ! -x "$fresh/$name" ]; then
    echo "build.sh: blaze build produced no executable at $fresh/$name" >&2
    return 1
  fi
  t1=$(date +%s)
  echo "build.sh: built ${pkg}::$name in $((t1 - t0))s"
}

total_start=$(date +%s)

# Stage 1: build the first script serially on the primary HOME so shared toolchain/store/C/proc-macro
# caches are warmed once before cloning isolated per-worker HOME/.blaze directories.
first_bin="${bins_arr[0]}"
build_one "$first_bin" "false" "$real_home" || die "blaze build --aot-experimental -p $pkg --bin $first_bin failed"

# Stage 2: build remaining scripts across persistent workers (no batch barriers, isolated HOME/.blaze/store per slot).
if [ "${#bins_arr[@]}" -gt 1 ]; then
  remaining=$(( ${#bins_arr[@]} - 1 ))
  if [ "$max_jobs" -le 1 ] || [ "$remaining" -eq 1 ]; then
    for ((i = 1; i < ${#bins_arr[@]}; i++)); do
      name="${bins_arr[$i]}"
      build_one "$name" "false" "$real_home" || die "blaze build --aot-experimental -p $pkg --bin $name failed"
    done
  else
    active_jobs="$max_jobs"
    if [ "$active_jobs" -gt "$remaining" ]; then active_jobs="$remaining"; fi
    echo "build.sh: building remaining ${remaining} script(s) across ${active_jobs} isolated worker(s) (cores=${cores}, ${workers_flag[*]:-all})"
    pids=()
    for ((slot = 0; slot < active_jobs; slot++)); do
      wh=$(prepare_worker_home "$slot")
      (
        set -euo pipefail
        for ((i = 1 + slot; i < ${#bins_arr[@]}; i += active_jobs)); do
          bname="${bins_arr[$i]}"
          build_one "$bname" "true" "$wh"
        done
      ) > "$log_dir/slot-$slot.log" 2>&1 &
      pids+=("$!")
    done
    failed_slot=""
    for ((slot = 0; slot < active_jobs; slot++)); do
      if ! wait "${pids[$slot]}"; then
        failed_slot="$slot"
      fi
      echo "=== worker slot-$slot ==="
      cat "$log_dir/slot-$slot.log" 2>/dev/null || true
    done
    if [ -n "$failed_slot" ]; then
      die "worker slot-$failed_slot failed building ${pkg} scripts"
    fi
  fi
fi

total_end=$(date +%s)
echo "$key" > "$fresh/KEY"
rm -rf "$dir"
mv "$fresh" "$dir"
echo "build.sh: $(ls "$dir" | grep -vx KEY | wc -l | tr -d ' ') scripts for job '$job' in $((total_end - total_start))s ($dir under $key)"
