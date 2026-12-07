#!/usr/bin/env bash
# Verify downloaded assets before updating release objects or channel pointers.
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }

targets=(aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu aarch64-apple-darwin)
if [[ "$ARM64_ONLY" == true ]]; then targets=(aarch64-unknown-linux-gnu); fi
all_present=true
verified=0
for target in "${targets[@]}"; do
  archive="blaze-$TAG-$target.tar.xz"
  if [[ ! -s "out/$archive" ]]; then
    all_present=false
    continue
  fi
  # Require the paired checksum to name this exact archive.
  [[ -s "out/$archive.sha256" ]] || die "missing checksum file for $archive"
  read -r hash file < "out/$archive.sha256"
  [[ "$hash" =~ ^[0-9a-f]{64}$ && "$file" == "$archive" ]] || die "invalid checksum for $archive"
  (cd out && printf '%s  %s\n' "$hash" "$archive" | sha256sum -c -)
  verified=$((verified + 1))
done
(( verified > 0 )) || die "no release archives match $TAG"
if [[ "$all_present" != true && ( "$MAIN_CANARY" == true || "$ARM64_ONLY" == true || -z "$PUBLISH_FROM_RUN" ) ]]; then
  die "missing required target archives for $TAG"
fi
if [[ "$all_present" != true ]]; then PROMOTE_STABLE=false; fi
compgen -G 'out/library-*.tar.xz' >/dev/null || die "missing library archive"
timeout -k 30 120 "$BLAZE_SCRIPTS/library_archive" '{"command": "sums", "dir": "out"}'
timeout -k 30 900 "$BLAZE_SCRIPTS/r2_put" "{\"kind\": \"release\", \"tag\": \"$TAG\", \"dir\": \"out\", \"run\": true}"

if [[ "$MAIN_CANARY" != true ]]; then
  shopt -s nullglob
  ASSETS=(out/blaze-*.tar.xz out/blaze-*.tar.xz.sha256 out/SHA256SUMS out/B3SUMS out/library-*.tar.xz)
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
