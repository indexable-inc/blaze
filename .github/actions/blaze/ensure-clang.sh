#!/usr/bin/env bash
# ensure-clang.sh: downloads and verifies the pinned clang-23 shelf from pins/clang.json
# for Linux ARM64, Linux X64, or macOS ARM64 into $BLAZE_HOME/toolchain/clang/<sha256>.
set -euo pipefail

die() {
  echo "::error::blaze/ensure-clang.sh: $*" >&2
  exit 1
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
extra_members=()
case "$os:$arch" in
  Linux:ARM64|Linux:aarch64|Linux:arm64)
    triple="aarch64-unknown-linux-gnu"
    linker_member="bin/ld.lld"
    ;;
  Linux:X64|Linux:x86_64|Linux:amd64)
    triple="x86_64-unknown-linux-gnu"
    linker_member="bin/ld.lld"
    ;;
  macOS:ARM64|Darwin:arm64|Darwin:aarch64)
    triple="aarch64-apple-darwin"
    linker_member="bin/ld64.lld"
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

if [ -x "$shelf_dir/bin/clang-$clang_major" ] && [ -d "$shelf_dir/lib/clang/$clang_major" ]; then
  echo "clang shelf ($triple) already present at $shelf_dir"
  exit 0
fi

mkdir -p "$shelf_root"
archive="$shelf_root/$shelf_sha.tar.xz"
download_url="$release_url/$archive_name"

if command -v timeout >/dev/null 2>&1; then
  timeout -k 30 600 curl --proto '=https' --tlsv1.2 -fsSL --retry 3 "$download_url" -o "$archive.part"
elif command -v gtimeout >/dev/null 2>&1; then
  gtimeout -k 30 600 curl --proto '=https' --tlsv1.2 -fsSL --retry 3 "$download_url" -o "$archive.part"
else
  curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --max-time 600 "$download_url" -o "$archive.part"
fi

if command -v sha256sum >/dev/null 2>&1; then
  echo "$shelf_sha  $archive.part" | sha256sum -c -
else
  echo "$shelf_sha  $archive.part" | shasum -a 256 -c -
fi

mv -f "$archive.part" "$archive"
stage="$shelf_dir.stage.$$"
rm -rf "$stage" && mkdir -p "$stage"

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
for extra in "${extra_members[@]}"; do
  members+=("$top_dir/$extra")
done

if command -v timeout >/dev/null 2>&1; then
  timeout -k 30 300 tar -xJf "$archive" -C "$stage" --strip-components=1 "${members[@]}"
elif command -v gtimeout >/dev/null 2>&1; then
  gtimeout -k 30 300 tar -xJf "$archive" -C "$stage" --strip-components=1 "${members[@]}"
else
  tar -xJf "$archive" -C "$stage" --strip-components=1 "${members[@]}"
fi

rm -rf "$shelf_dir" && mv "$stage" "$shelf_dir"
rm -f "$archive"
echo "unpacked verified clang-$clang_ver shelf ($triple) at $shelf_dir"
