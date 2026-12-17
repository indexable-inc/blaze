#!/usr/bin/env bash
set -euo pipefail
# Only accept the exact streaming layout for this release trigger, including raw installer hashes.
die() { echo "::error::$*" >&2; exit 1; }

[[ "$TAG" =~ ^v[0-9]+\.[0-9]+(\.[0-9]+)?$ ]] || die "invalid tag"
shopt -s nullglob dotglob
targets=(aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu aarch64-apple-darwin x86_64-pc-windows-msvc)
if [[ "$RELEASE_WINDOWS_ARM64" == true ]]; then targets+=(aarch64-pc-windows-msvc); fi

verify_sha256_sidecar() {
  local file_name=$1
  if [[ "$file_name" == *.bzex01 ]]; then
    [[ "$(head -c 6 "out/$file_name")" == BZEX01 ]] || die "invalid BZEX01 header for $file_name"
  fi
  [[ -s "out/$file_name.sha256" ]] || die "missing checksum file for $file_name"
  local hash file
  read -r hash file < "out/$file_name.sha256"
  [[ "$hash" =~ ^[0-9a-f]{64}$ && "$file" == "$file_name" ]] || die "invalid checksum for $file_name"
  (cd out && sha256sum "$file_name" | cmp - "$file_name.sha256")
}

verify_gz_stream_sidecar() {
  local base_name=$1
  verify_sha256_sidecar "$base_name.gz"
  [[ -s "out/$base_name.sha256" ]] || die "missing uncompressed binary checksum for $base_name"
  local raw_hash raw_file actual_raw

  read -r raw_hash raw_file < "out/$base_name.sha256"
  [[ "$raw_hash" =~ ^[0-9a-f]{64}$ && "$raw_file" == "$base_name" ]] || die "invalid uncompressed checksum for $base_name"
  actual_raw=$(gzip -dc "out/$base_name.gz" | sha256sum | awk '{print $1}')
  printf '%s  %s\n' "$actual_raw" "$base_name" | cmp - "out/$base_name.sha256"
}

for target in "${targets[@]}"; do
  ext=""
  if [[ "$target" == *-pc-windows-msvc ]]; then ext=".exe"; fi
  base="blaze-$TAG-$target$ext"
  verify_gz_stream_sidecar "$base"
  for companion in "blaze-launcher-$TAG-$target$ext" "blaze-fact-shim-$TAG-$target$ext"; do
    [[ -s "out/$companion.gz" ]] || die "missing companion binary stream $companion.gz"
    verify_gz_stream_sidecar "$companion"
  done
  sysroot="sysroot-$TAG-$target.bzex01"
  [[ -s "out/$sysroot" ]] || die "missing BZEX01 sysroot bundle $sysroot"
  verify_sha256_sidecar "$sysroot"
done
wasm=wasm32-unknown-unknown
verify_gz_stream_sidecar "blaze-$TAG-$wasm"
verify_sha256_sidecar "sysroot-$TAG-$wasm.bzex01"
libraries=(out/library-*.tar.xz)
[[ ${#libraries[@]} == 1 && "${libraries[0]}" =~ ^out/library-[a-zA-Z0-9][a-zA-Z0-9._-]*\.tar\.xz$ ]] || die "invalid library archive"
# List only. Preserve absolute paths for rejection and inspect beyond end markers.
tar --ignore-zeros -tPJf "${libraries[0]}" |
  awk '/^\// || /(^|\/)\.\.(\/|$)/ || /[\\:]/ || seen[$0]++ {exit 1}
       END {if (!NR) exit 1}'
tar --ignore-zeros -tvJf "${libraries[0]}" |
  awk '$1 !~ /^[-d]/ {exit 1} END {if (!NR) exit 1}'
