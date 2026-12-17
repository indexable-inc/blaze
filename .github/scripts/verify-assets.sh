#!/usr/bin/env bash
set -euo pipefail
# Hash the complete flat inventory, including names, across job boundaries.
export LC_ALL=C
[[ -d out && ! -L out ]]
shopt -s dotglob nullglob
files=(out/*)
for file in "${files[@]}"; do
  [[ ! -L "$file" && -f "$file" && -s "$file" && "$file" =~ ^out/[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || {
    echo "Invalid artifact member: $file" >&2
    exit 1
  }
done
case "$1" in
  release)
    case "$RELEASE_WINDOWS_ARM64" in
      false) count=50 ;;
      true) count=61 ;;
      *) exit 1 ;;
    esac
    ;;
  bootstrap) count=7 ;;
  *) exit 1 ;;
esac
case "$2" in
  attest) ;;
  publish)
    count=$((count+2))
    [[ -s out/SHA256SUMS && -s out/source-closure.tsv ]]
    ;;
  *) exit 1 ;;
esac
[[ ${#files[@]} == "$count" ]] || { echo "Unexpected $1 inventory" >&2; exit 1; }
if [[ "$2" == attest ]]; then
  # Streams and sysroots have sidecars. Bind the library or seed to the producer too.
  [[ "$BUILD_DIGEST" =~ ^[0-9a-f]{64}$ ]]
  (
    cd out
    if [[ "$1" == release ]]; then set -- library-*.tar.xz; else set -- *; fi
    actual=$(sha256sum "$@" | sha256sum)
    [[ "${actual%% *}" == "$BUILD_DIGEST" ]] || { echo "Build digest mismatch" >&2; exit 1; }
  )
else
  [[ "$SIGNED_SUMS" =~ ^[0-9a-f]{64}$ ]]
  printf '%s  out/SHA256SUMS\n' "$SIGNED_SUMS" | sha256sum -c -
  # Regenerate every entry from known names. Never interpret downloaded paths.
  (
    cd out
    for file in *; do
      if [[ "$file" != SHA256SUMS ]]; then sha256sum "$file"; fi
      if [[ "$1" == release && "$file" == blaze-*.gz ]]; then
        cat "${file%.gz}.sha256"
      fi
    done | sort -k2,2 | cmp - SHA256SUMS
  )
fi
case "$1" in
  release)
    bash .github/scripts/release-verify.sh
    ;;
  bootstrap)
    for file in out/{blaze-stage2,blaze-stage3,blaze-stage4,bootstrap_chain.bzhc01,blaze-linux-x64.tar.gz,SHA256SUMS.mblaze,compilers.tsv}; do
      [[ -s "$file" ]]
    done
    cmp out/blaze-stage2 out/blaze-stage3
    cmp out/blaze-stage3 out/blaze-stage4
    [[ "$(head -c6 out/bootstrap_chain.bzhc01)" == BZHC01 ]]
    tar --ignore-zeros -tzf out/blaze-linux-x64.tar.gz | cmp - <(printf 'stage4/blaze\n')
    tar --ignore-zeros -tvzf out/blaze-linux-x64.tar.gz |
      awk 'NR != 1 || $1 !~ /^-/ {exit 1} END {if (NR != 1) exit 1}'
    tar -xOzf out/blaze-linux-x64.tar.gz stage4/blaze | cmp - out/blaze-stage4
    ;;
esac
if [[ "$2" == attest ]]; then
  bash .github/scripts/source-closure.sh out "$1"
  sha256sum out/SHA256SUMS | awk '{print "sums=" $1}' >> "$GITHUB_OUTPUT"
fi
