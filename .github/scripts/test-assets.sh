#!/usr/bin/env bash
set -euo pipefail
# Synthetic data only. No compiler or network needed.
export LC_ALL=C TAG=v1.0 BLAZE_VERSION=1.0 COPYFILE_DISABLE=1
GITHUB_SHA=$(git rev-parse HEAD)
export GITHUB_SHA
work=$(mktemp -d "$PWD/.github/.assets.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/.github/scripts" "$work/crates/blaze-toolchain" "$work/out"
cp .github/scripts/{verify-assets,source-closure,release-verify}.sh "$work/.github/scripts/"
cd "$work"
printf '%064d\n' 1 > crates/blaze-toolchain/PINNED
export GITHUB_OUTPUT="$work/output"
verify() { bash .github/scripts/verify-assets.sh "$@"; }
reject() {
  if verify "$@" >log 2>&1; then echo "Unexpected acceptance: $*" >&2; exit 1; fi
}
roundtrip() {
  verify "$1" attest
  SIGNED_SUMS=$(tail -1 output | cut -d= -f2)
  export SIGNED_SUMS
  verify "$1" publish
  mv out/source-closure.tsv original
  ln -s ../original out/source-closure.tsv
  reject "$1" publish
  rm out/source-closure.tsv
  mv original out/source-closure.tsv
  echo extra > out/.extra
  reject "$1" publish
  rm out/.extra
  echo changed >> out/source-closure.tsv
  reject "$1" publish
  echo '../unexpected' >> out/SHA256SUMS
  reject "$1" publish
}
mkdir stage4
echo binary > stage4/blaze
for i in 2 3 4; do cp stage4/blaze "out/blaze-stage$i"; done
echo BZHC01 > out/bootstrap_chain.bzhc01
echo metadata > out/compilers.tsv
echo sample > out/SHA256SUMS.mblaze
seed_digest() {
  BUILD_DIGEST=$(cd out && sha256sum * | sha256sum | cut -d' ' -f1)
  export BUILD_DIGEST
}
tar -czf out/blaze-linux-x64.tar.gz stage4/blaze stage4/blaze
seed_digest
reject bootstrap attest
tar -czf out/blaze-linux-x64.tar.gz stage4/blaze
seed_digest
roundtrip bootstrap
mv out seed
export RELEASE_WINDOWS_ARM64=false
add_target() {
  local target=$1 root ext name base
  root=sysroot-$TAG-$target.bzex01
  echo BZEX01 > "$root"
  sha256sum "$root" > "$root.sha256"
  ext=
  if [[ "$target" == *windows* ]]; then ext=.exe; fi
  for name in blaze blaze-launcher blaze-fact-shim; do
    base=$name-$TAG-$target$ext
    echo binary > "$base"
    sha256sum "$base" > "$base.sha256"
    gzip "$base"
    sha256sum "$base.gz" > "$base.gz.sha256"
    if [[ "$target" == wasm* ]]; then break; fi
  done
}
mkdir out
(
  cd out
  echo library > source
  tar -cJf library-test.tar.xz source
  rm source
  for target in aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu aarch64-apple-darwin x86_64-pc-windows-msvc wasm32-unknown-unknown; do
    add_target "$target"
  done
)
BUILD_DIGEST=$(cd out && sha256sum library-* | sha256sum | cut -d' ' -f1)
sidecar=out/blaze-$TAG-aarch64-apple-darwin.gz.sha256
cp "$sidecar" original
printf '%064d  ../unexpected\n' 0 >> "$sidecar"
reject release attest
mv original "$sidecar"
cp -R out canary
roundtrip release
mv out tested-canary
mv canary out

# Tagged and manual releases require Windows ARM64 and all its companions.
export RELEASE_WINDOWS_ARM64=true
reject release attest
(cd out && add_target aarch64-pc-windows-msvc)
RELEASE_WINDOWS_ARM64=false reject release attest
sidecar=out/blaze-launcher-$TAG-aarch64-pc-windows-msvc.exe.sha256
mv "$sidecar" out/unexpected.sha256
reject release attest
mv out/unexpected.sha256 "$sidecar"
roundtrip release
echo "Artifact validation passed"
