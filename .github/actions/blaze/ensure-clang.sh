#!/usr/bin/env bash
# Verify the complete pinned shelf before giving any archive bytes to tar.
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
archive=$(mktemp "${TMPDIR:-/tmp}/blaze-clang.XXXXXXXX")
trap 'rm -rf -- "$TMP_STAGE" "$archive"' EXIT
trap 'exit 130' INT TERM
mkdir "$TMP_STAGE"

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

run_bounded 600 curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --max-time 600 "$download_url" -o "$archive"
actual_sha=$(sha256_stdin < "$archive")
[[ "$actual_sha" == "$shelf_sha" ]] || die "SHA-256 mismatch for $archive_name"
run_bounded 600 tar -xJf "$archive" -C "$TMP_STAGE" --strip-components=1 \
  ${tar_extra_flags[@]+"${tar_extra_flags[@]}"} "${members[@]}"

if [ ! -x "$TMP_STAGE/bin/clang-$clang_major" ] || [ ! -d "$TMP_STAGE/lib/clang/$clang_major" ] || [ ! -r "$TMP_STAGE/$libclang_member" ]; then
  rm -rf "$TMP_STAGE"
  die "verified archive $archive_name missing expected clang-$clang_major layout ($libclang_member) in staging dir"
fi

rm -rf "$shelf_dir" && mv "$TMP_STAGE" "$shelf_dir"
echo "verified clang-$clang_ver shelf ($triple, sha256=$actual_sha) at $shelf_dir"
