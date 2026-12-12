#!/usr/bin/env bash
set -euo pipefail
# Verify downloaded assets before updating release objects or channel pointers.
die() { echo "::error::$*" >&2; exit 1; }

targets=(aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu aarch64-apple-darwin x86_64-pc-windows-msvc)
if [[ "$ARM64_ONLY" == true ]]; then targets=(aarch64-unknown-linux-gnu); fi
pinned_toolchain="${PINNED_TOOLCHAIN:-$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)}"
[[ "$pinned_toolchain" =~ ^[0-9a-f]{64}$ ]] || die "invalid pinned toolchain digest: '$pinned_toolchain'"

verify_sha256_sidecar() {
  local file_name=$1
  if [[ "$file_name" == *.bzex01 ]]; then
    [[ "$(head -c 6 "out/$file_name")" == BZEX01 ]] || die "invalid BZEX01 header for $file_name"
  fi
  [[ -s "out/$file_name.sha256" ]] || die "missing checksum file for $file_name"
  local hash file
  read -r hash file < "out/$file_name.sha256"
  [[ "$hash" =~ ^[0-9a-f]{64}$ && "$file" == "$file_name" ]] || die "invalid checksum for $file_name"
  (cd out && printf '%s  %s\n' "$hash" "$file_name" | sha256sum -c -)
}

verify_gz_stream_sidecar() {
  local base_name=$1
  verify_sha256_sidecar "$base_name.gz"
  [[ -s "out/$base_name.sha256" ]] || die "missing uncompressed binary checksum for $base_name"
  local raw_hash raw_file actual_raw
  read -r raw_hash raw_file < "out/$base_name.sha256"
  [[ "$raw_hash" =~ ^[0-9a-f]{64}$ && "$raw_file" == "$base_name" ]] || die "invalid uncompressed checksum for $base_name"
  actual_raw=$(gzip -dc "out/$base_name.gz" | sha256sum | awk '{print $1}')
  [[ "$actual_raw" == "$raw_hash" ]] || die "decompressed SHA-256 mismatch for $base_name.gz (expected $raw_hash, got $actual_raw)"
}

all_present=true
verified=0
for target in "${targets[@]}"; do
  ext=""
  if [[ "$target" == *-pc-windows-msvc ]]; then ext=".exe"; fi
  base="blaze-$TAG-$target$ext"
  if [[ ! -s "out/$base.gz" ]]; then
    all_present=false
    continue
  fi
  verify_gz_stream_sidecar "$base"
  for companion in "blaze-launcher-$TAG-$target$ext" "blaze-fact-shim-$TAG-$target$ext"; do
    [[ -s "out/$companion.gz" ]] || die "missing companion binary stream $companion.gz"
    verify_gz_stream_sidecar "$companion"
  done
  sysroot="sysroot-$TAG-$target.bzex01"
  [[ -s "out/$sysroot" ]] || die "missing BZEX01 sysroot bundle $sysroot"
  verify_sha256_sidecar "$sysroot"
  verified=$((verified + 1))
done
(( verified > 0 )) || die "no release streaming assets match $TAG"
if [[ "$all_present" != true && ( "$MAIN_CANARY" == true || "$ARM64_ONLY" == true || -z "$PUBLISH_FROM_RUN" ) ]]; then
  die "missing required target streaming assets for $TAG"
fi
if [[ "$all_present" != true ]]; then PROMOTE_STABLE=false; fi
wasm=wasm32-unknown-unknown
if [[ "$ARM64_ONLY" != true ]]; then
  if [[ "$WASM_RESULT" == success ]] || compgen -G "out/*-$wasm.*" >/dev/null; then
    verify_gz_stream_sidecar "blaze-$TAG-$wasm"
    verify_sha256_sidecar "sysroot-$TAG-$wasm.bzex01"
  else
    echo "::warning::No verified WASM runtime and sysroot for $TAG. Publishing native assets only."
  fi
fi
compgen -G 'out/library-*.tar.xz' >/dev/null || die "missing library archive"
timeout -k 30 120 "$BLAZE_SCRIPTS/library_archive" '{"command": "sums", "dir": "out"}'
timeout -k 30 900 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"release\", \"tag\": \"$TAG\", \"dir\": \"out\", \"run\": true}"
timeout -k 30 900 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"sysroot\", \"tag\": \"$TAG\", \"pin\": \"$pinned_toolchain\", \"dir\": \"out\", \"run\": true}"

if [[ "$MAIN_CANARY" != true ]]; then
  shopt -s nullglob
  # `out/blaze-*.gz` and `out/blaze-*.sha256` already cover companion binaries and `.gz.sha256` sidecars.
  ASSETS=(
    out/blaze-*.gz out/blaze-*.sha256
    out/sysroot-*.bzex01 out/sysroot-*.bzex01.sha256
    out/SHA256SUMS out/B3SUMS out/library-*.tar.xz
  )
  [ "${#ASSETS[@]}" -gt 0 ] || { echo "::error::no release assets found in out/" >&2; exit 1; }
  if timeout -k 30 60 gh release view "$TAG" --repo "$GITHUB_REPOSITORY" >/dev/null 2>&1; then
    timeout -k 30 300 gh release upload "$TAG" --repo "$GITHUB_REPOSITORY" --clobber "${ASSETS[@]}"
    if [ "$PROMOTE_STABLE" = "true" ]; then
      timeout -k 30 60 gh release edit "$TAG" --repo "$GITHUB_REPOSITORY" --prerelease=false --latest
    fi
  else
    FLAGS=(--title "blaze $TAG" --target "$GITHUB_SHA" --generate-notes)
    if [ "$PROMOTE_STABLE" = "true" ]; then
      FLAGS+=(--latest)
    else
      FLAGS+=(--prerelease)
    fi
    timeout -k 30 300 gh release create "$TAG" --repo "$GITHUB_REPOSITORY" "${FLAGS[@]}" "${ASSETS[@]}"
  fi
fi

if [[ "$all_present" == true ]]; then
  mkdir -p channels
  printf '%s\n' "$VERSION" > channels/canary
  if [[ "$ARM64_ONLY" != true ]]; then
    if [[ "$PROMOTE_STABLE" == true ]]; then
      stable="$VERSION"
    else
      stable=$(curl --proto '=https' --tlsv1.2 -fsSL --max-time 30 --retry 3 https://blaze-releases.ix.dev/channels/stable | tr -d ' \r\n')
      [[ "$stable" =~ ^[0-9]+\.[0-9]+(\.[0-9]+)?$ ]] || die "invalid stable channel pointer"
    fi
    printf '%s\n' "$stable" > channels/stable
    if [[ "$MAIN_CANARY" != true ]]; then
      timeout -k 30 120 gh release upload channels --repo "$GITHUB_REPOSITORY" --clobber channels/{stable,canary}
    fi
  fi
  timeout -k 30 180 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"channels\", \"dir\": \"channels\", \"canary_only\": $ARM64_ONLY, \"run\": true}"
fi
