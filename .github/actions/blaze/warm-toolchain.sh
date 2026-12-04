#!/usr/bin/env bash
# warm-toolchain.sh: skips `blaze warm-toolchain` completely (0 ms!) when a matching
# version-keyed marker exists in ~/.blaze/warm-toolchain/ alongside a non-empty ~/.blaze/store,
# or when need-clang=false (pure-Rust repos compile stdlib on demand without downloading the
# 1.8 GB clang shelf). Otherwise runs `blaze warm-toolchain` once and stamps the marker so
# both `blaze-warm-stdlib-v1` and `blaze-store-v2` cache hits skip it forever.
set -euo pipefail

die() {
  echo "::error::blaze/warm-toolchain.sh: $*" >&2
  exit 1
}

blaze_home="${BLAZE_HOME:-$HOME/.blaze}"
version="${BLAZE_RESOLVED_VERSION:-}"
pinned_short="${BLAZE_PINNED_SHORT:-default}"
need_clang="${BLAZE_NEED_CLANG:-true}"

[ -n "$version" ] || die "BLAZE_RESOLVED_VERSION is empty"

marker_dir="$blaze_home/warm-toolchain"
marker_file="$marker_dir/.warm-v1-${version}-${pinned_short}"
actual_ver=""
if command -v blaze >/dev/null 2>&1; then
  actual_ver=$(blaze --version 2>/dev/null || true)
fi
expected_stamp="${version}|${pinned_short}|${actual_ver}"

store_ready=false
if [ -d "$blaze_home/store" ] && [ -n "$(ls -A "$blaze_home/store" 2>/dev/null || true)" ]; then
  store_ready=true
fi

if [ "$store_ready" = "true" ] && [ -f "$marker_file" ] && [ "$(cat "$marker_file" 2>/dev/null || true)" = "$expected_stamp" ]; then
  echo "warm-toolchain: cache hit (marker matched ${version}/${pinned_short}) — skipped (0 ms)"
  if [ -n "${GITHUB_OUTPUT:-}" ]; then
    echo "ran-warm=false" >> "$GITHUB_OUTPUT"
    echo "warm-hit=true" >> "$GITHUB_OUTPUT"
  fi
  exit 0
fi

# `blaze warm-toolchain` unconditionally calls `ensure_clang_shelf` (1.8 GB LLVM tarball).
# For pure-Rust repos (need-clang=false), skip it so clang is never downloaded; `blaze check`
# warms core/alloc/std directly into ~/.blaze/store on first run and caches it via save-store.
if [ "$need_clang" != "true" ]; then
  echo "warm-toolchain: skipped (pure-Rust repo, need-clang=false — avoiding 1.8 GB clang download)"
  if [ -n "${GITHUB_OUTPUT:-}" ]; then
    echo "ran-warm=false" >> "$GITHUB_OUTPUT"
    echo "warm-hit=false" >> "$GITHUB_OUTPUT"
  fi
  exit 0
fi

echo "warm-toolchain: cold miss for ${version}/${pinned_short} — running blaze warm-toolchain"
if command -v timeout >/dev/null 2>&1; then
  timeout -k 30 600 blaze warm-toolchain
elif command -v gtimeout >/dev/null 2>&1; then
  gtimeout -k 30 600 blaze warm-toolchain
else
  blaze warm-toolchain
fi

mkdir -p "$marker_dir"
printf '%s\n' "$expected_stamp" > "$marker_file"
echo "warm-toolchain: stamped marker $marker_file"
if [ -n "${GITHUB_OUTPUT:-}" ]; then
  echo "ran-warm=true" >> "$GITHUB_OUTPUT"
  echo "warm-hit=false" >> "$GITHUB_OUTPUT"
fi
