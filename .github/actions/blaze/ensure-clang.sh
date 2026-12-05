#!/usr/bin/env bash
# ensure-clang.sh: streams, hashes, and unpacks the pinned clang-23 shelf from pins/clang.json
# for Linux ARM64, Linux X64, or macOS ARM64 into $BLAZE_HOME/toolchain/clang/<sha256>.
# Overlaps network download, SHA-256 hashing (via FIFO + tee), and xz decompression into
# $TMP_STAGE with zero 1.8 GB archive written to disk, then verifies the exact pinned SHA-256
# digest BEFORE atomically moving $TMP_STAGE into $shelf_dir (deleting $TMP_STAGE on any error
# or digest mismatch).
set -euo pipefail

die() {
  echo "::error::blaze/ensure-clang.sh: $*" >&2
  exit 1
}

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

sha256_stdin() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum | awk '{ print $1 }'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 | awk '{ print $1 }'
  else
    die "neither sha256sum nor shasum is installed"
  fi
}

here=$(cd "$(dirname "$0")" && pwd -P)
action_repo="${ACTION_REPO:-$(cd "$here/../../.." && pwd -P)}"
os="${RUNNER_OS:-$(uname -s)}"
arch="${RUNNER_ARCH:-$(uname -m)}"

clang_json=""
if [ -f pins/clang.json ]; then
  clang_json="pins/clang.json"
elif [ -f "$action_repo/pins/clang.json" ]; then
  clang_json="$action_repo/pins/clang.json"
else
  die "pins/clang.json not found in checkout or action repo ($action_repo)"
fi

triple=""
linker_member=""
libclang_member=""
extra_members=()
tar_extra_flags=()
case "$os:$arch" in
  Linux:ARM64|Linux:aarch64|Linux:arm64)
    triple="aarch64-unknown-linux-gnu"
    linker_member="bin/ld.lld"
    libclang_member="lib/libclang.so"
    extra_members=("lib/libclang.so*")
    tar_extra_flags=(--wildcards)
    ;;
  Linux:X64|Linux:x86_64|Linux:amd64)
    triple="x86_64-unknown-linux-gnu"
    linker_member="bin/ld.lld"
    libclang_member="lib/libclang.so"
    extra_members=("lib/libclang.so*")
    tar_extra_flags=(--wildcards)
    ;;
  macOS:ARM64|Darwin:arm64|Darwin:aarch64)
    triple="aarch64-apple-darwin"
    linker_member="bin/ld64.lld"
    libclang_member="lib/libclang.dylib"
    extra_members=("lib/libclang.dylib")
    ;;
  *)
    die "unsupported runner target for pinned clang shelf: $os/$arch"
    ;;
esac

# Extract version, release URL, archive name, and sha256 directly from pins/clang.json (pure awk).
parsed=$(awk -v target="$triple" '
  /"version"[ \t]*:/ && ver == "" {
    v = $0; sub(/^.*:[ \t]*"/, "", v); sub(/".*$/, "", v); ver = v
  }
  /"release"[ \t]*:/ && rel == "" {
    v = $0; sub(/^.*:[ \t]*"/, "", v); sub(/".*$/, "", v); rel = v
  }
  /"targets"[ \t]*:/ { in_targets = 1; next }
  in_targets && index($0, "\"" target "\"") { in_t = 1; next }
  in_t && /"name"[ \t]*:/ {
    v = $0; sub(/^.*:[ \t]*"/, "", v); sub(/".*$/, "", v); name = v
  }
  in_t && /"sha256"[ \t]*:/ {
    v = $0; sub(/^.*:[ \t]*"/, "", v); sub(/".*$/, "", v); sha = v
  }
  in_t && /\}/ { in_t = 0; in_targets = 0 }
  END {
    print ver "\t" rel "\t" name "\t" sha
  }
' "$clang_json")

clang_ver=$(printf '%s' "$parsed" | cut -f1)
release_url=$(printf '%s' "$parsed" | cut -f2)
archive_name=$(printf '%s' "$parsed" | cut -f3)
shelf_sha=$(printf '%s' "$parsed" | cut -f4)
clang_major="${clang_ver%%.*}"

[ -n "$clang_major" ] && [ -n "$release_url" ] && [ -n "$archive_name" ] && [ -n "$shelf_sha" ] ||
  die "failed to parse target '$triple' from $clang_json"

top_dir="${archive_name%.tar.xz}"
shelf_root="${BLAZE_HOME:-$HOME/.blaze}/toolchain/clang"
shelf_dir="$shelf_root/$shelf_sha"

if [ -x "$shelf_dir/bin/clang-$clang_major" ] && [ -d "$shelf_dir/lib/clang/$clang_major" ] && [ -r "$shelf_dir/$libclang_member" ]; then
  echo "clang shelf ($triple) already present at $shelf_dir"
  exit 0
fi

mkdir -p "$shelf_root"
download_url="$release_url/$archive_name"

TMP_STAGE="$shelf_dir.stage.$$"
pipe_tmp=$(mktemp -d "${TMPDIR:-/tmp}/blaze-clang-stream.XXXXXX")
hash_fifo="$pipe_tmp/stream.fifo"
hash_out="$pipe_tmp/sha256.txt"
hash_pid=""

cleanup() {
  if [ -n "$hash_pid" ]; then
    kill "$hash_pid" 2>/dev/null || true
    wait "$hash_pid" 2>/dev/null || true
  fi
  rm -rf "$TMP_STAGE" "$pipe_tmp"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

rm -rf "$TMP_STAGE"
mkdir -p "$TMP_STAGE"
mkfifo "$hash_fifo"

members=(
  "$top_dir/bin/clang"
  "$top_dir/bin/clang++"
  "$top_dir/bin/clang-$clang_major"
  "$top_dir/bin/lld"
  "$top_dir/$linker_member"
  "$top_dir/bin/llvm-ar"
  "$top_dir/bin/llvm-nm"
  "$top_dir/lib/clang"
)
if [ "${#extra_members[@]}" -gt 0 ]; then
  for extra in "${extra_members[@]}"; do
    members+=("$top_dir/$extra")
  done
fi

# Start the SHA-256 consumer on the FIFO before streaming so `tee` never blocks and `wait "$hash_pid"`
# guarantees race-free completion before digest verification.
sha256_stdin < "$hash_fifo" > "$hash_out" &
hash_pid=$!

stream_status=0
run_bounded 600 curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --max-time 600 "$download_url" \
  | tee "$hash_fifo" \
  | {
      tar_rc=0
      run_bounded 600 tar -xJf - -C "$TMP_STAGE" --strip-components=1 ${tar_extra_flags[@]+"${tar_extra_flags[@]}"} "${members[@]}" || tar_rc=$?
      if [ "$tar_rc" -eq 0 ]; then
        # Drain any trailing archive bytes after all requested members are extracted so `tee`
        # feeds 100% of the downloaded archive to sha256 without hitting SIGPIPE.
        run_bounded 120 cat >/dev/null || true
      fi
      exit "$tar_rc"
    } || stream_status=$?

if [ "$stream_status" -ne 0 ]; then
  kill "$hash_pid" 2>/dev/null || true
  wait "$hash_pid" 2>/dev/null || true
  hash_pid=""
  rm -rf "$TMP_STAGE"
  die "streaming download/extract failed (exit $stream_status) for $download_url"
fi

hash_rc=0
wait "$hash_pid" || hash_rc=$?
hash_pid=""
if [ "$hash_rc" -ne 0 ]; then
  rm -rf "$TMP_STAGE"
  die "streaming SHA-256 verification process failed (exit $hash_rc) for $archive_name"
fi

actual_sha=$(tr -d '[:space:]' < "$hash_out")
if [ -z "$actual_sha" ] || [ "$actual_sha" != "$shelf_sha" ]; then
  rm -rf "$TMP_STAGE"
  die "SHA-256 mismatch for $archive_name: expected $shelf_sha, got ${actual_sha:-<empty>} (staging dir deleted)"
fi

if [ ! -x "$TMP_STAGE/bin/clang-$clang_major" ] || [ ! -d "$TMP_STAGE/lib/clang/$clang_major" ] || [ ! -r "$TMP_STAGE/$libclang_member" ]; then
  rm -rf "$TMP_STAGE"
  die "verified archive $archive_name missing expected clang-$clang_major layout ($libclang_member) in staging dir"
fi

rm -rf "$shelf_dir" && mv "$TMP_STAGE" "$shelf_dir"
echo "streamed and verified clang-$clang_ver shelf ($triple, sha256=$actual_sha) at $shelf_dir"
