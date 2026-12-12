#!/usr/bin/env bash
set -euo pipefail
# Verify downloaded assets before updating release objects or channel pointers.
die() { echo "::error::$*" >&2; exit 1; }

pinned_toolchain="${PINNED_TOOLCHAIN:-$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)}"
[[ "$pinned_toolchain" =~ ^[0-9a-f]{64}$ ]] || die "invalid pinned toolchain digest: '$pinned_toolchain'"

timeout -k 30 900 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"release\", \"tag\": \"$TAG\", \"dir\": \"out\", \"run\": true}"
timeout -k 30 900 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"sysroot\", \"tag\": \"$TAG\", \"pin\": \"$pinned_toolchain\", \"dir\": \"out\", \"run\": true}"

if [[ "$MAIN_CANARY" != true ]]; then
  shopt -s nullglob
  # `out/blaze-*.gz` and `out/blaze-*.sha256` already cover companion binaries and `.gz.sha256` sidecars.
  ASSETS=(
    out/blaze-*.gz out/blaze-*.sha256
    out/sysroot-*.bzex01 out/sysroot-*.bzex01.sha256
    out/source-closure.tsv out/SHA256SUMS out/B3SUMS out/library-*.tar.xz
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

mkdir -p channels
printf '%s\n' "$VERSION" > channels/canary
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
timeout -k 30 180 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"channels\", \"dir\": \"channels\", \"canary_only\": false, \"run\": true}"
