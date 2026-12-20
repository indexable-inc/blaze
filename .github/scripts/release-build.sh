#!/usr/bin/env bash
set -euo pipefail
# Cut release inputs, build with the release compiler, and package the selected targets.
export LC_ALL=C MACOSX_DEPLOYMENT_TARGET=13.0
die() { echo "::error::$*" >&2; exit 1; }
bounded() { local seconds=$1; shift; timeout -k 30 "$seconds" "$@"; }

shelf="$RUNNER_TEMP/toolchain-shelf"
library="$RUNNER_TEMP/library"
pinned=$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)

install_tools() {
  local packages=()
  command -v xz >/dev/null || packages+=(xz-utils)
  if [[ " $RELEASE_TARGETS " == *" x86_64-unknown-linux-gnu "* ]]; then
    [[ -f /usr/x86_64-linux-gnu/include/features.h ]] || packages+=(libc6-dev-amd64-cross)
    export BLAZE_SYSROOT_X86_64_UNKNOWN_LINUX_GNU=/usr/x86_64-linux-gnu
  fi
  if (("${#packages[@]}" > 0)); then
    sudo apt-get update -qq
    sudo apt-get install -y -qq --no-install-recommends "${packages[@]}"
  fi
}

prepare_inputs() {
  mkdir -p "$shelf" "$RUNNER_TEMP/crate-cache" "$HOME/.blaze/sources"
  local lib_rc=0 shelf_rc=0
  bounded 300 "$BLAZE_SCRIPTS/library_archive" "{\"command\": \"archive\", \"out\": \"$library\"}" \
    >"$RUNNER_TEMP/library_archive.log" 2>&1 &
  local lib_pid=$!
  bounded 300 "$BLAZE_SCRIPTS/toolchain_cut" "{\"tree\": \".\", \"registry\": \"$RUNNER_TEMP/crate-cache\", \"sources\": \"$HOME/.blaze/sources\", \"shelf\": \"$shelf\", \"fetch\": true}" \
    >"$RUNNER_TEMP/toolchain_cut.log" 2>&1 &
  local shelf_pid=$!
  wait "$lib_pid" || lib_rc=$?
  wait "$shelf_pid" || shelf_rc=$?
  echo "::group::library_archive [exit=$lib_rc]"
  cat "$RUNNER_TEMP/library_archive.log"
  echo "::endgroup::"
  echo "::group::toolchain_cut [exit=$shelf_rc]"
  cat "$RUNNER_TEMP/toolchain_cut.log"
  echo "::endgroup::"
  (( lib_rc == 0 && shelf_rc == 0 )) || die "release inputs failed (library_archive=$lib_rc, toolchain_cut=$shelf_rc)"
  [[ -f "$shelf/$pinned" ]] || die "toolchain_cut output does not match PINNED ($pinned)"
  mkdir -p "$HOME/.blaze/toolchain" "$HOME/.blaze/v2"
  cp -R "$shelf/." "$HOME/.blaze/toolchain/"
  if [[ ! -e "$HOME/.blaze/v2/toolchain" ]]; then
    ln -s "$HOME/.blaze/toolchain" "$HOME/.blaze/v2/toolchain"
  fi
}

verify_binary() {
  local target=$1 bin=$2 header versions imports
  case "$target" in
    aarch64-apple-darwin)
      header=$(od -An -tx1 -N8 "$bin" | tr -d ' \n')
      [[ "$header" == cffaedfe0c000001 ]] || die "$bin is not an arm64 Mach-O image"
      grep -aFq /usr/lib/libSystem.B.dylib "$bin" || die "$bin is missing libSystem.B"
      if grep -aFq /usr/lib/libiconv.2.dylib "$bin"; then die "$bin links libiconv"; fi
      ;;
    *-unknown-linux-gnu)
      header=$(readelf -h "$bin")
      [[ "$header" == *ELF64* ]] || die "$bin is not ELF64"
      if [[ "$target" == x86_64-* ]]; then
        [[ "$header" == *X86-64* ]] || die "$bin is not x86-64"
      else
        [[ "$header" == *AArch64* ]] || die "$bin is not AArch64"
      fi
      versions=$(readelf -V "$bin")
      imports=$(readelf -D -sW "$bin")
      if [[ "$versions" =~ Name:[[:space:]]GLIBC_(2\.(3[5-9]|[4-9][0-9]|[0-9]{3,})|([3-9]|[0-9]{2,})\.) ]] ||
        awk '$5 == "GLOBAL" && $7 == "UND" && $8 ~ /^__isoc23_/ { found=1 } END { exit !found }' <<< "$imports"; then
        die "$bin requires glibc newer than 2.34"
      fi
      ;;
    *-pc-windows-msvc)
      local mz pe_off pe_hdr
      mz=$(od -An -tx1 -N2 "$bin" | tr -d ' \n')
      [[ "$mz" == 4d5a ]] || die "$bin is missing PE32+ DOS MZ header"
      pe_off=$(od -An -tu4 -j60 -N4 "$bin" | tr -d ' \n')
      [[ "$pe_off" =~ ^[0-9]+$ && "$pe_off" -ge 64 ]] || die "$bin has invalid PE e_lfanew offset ($pe_off)"
      pe_hdr=$(od -An -tx1 -j"$pe_off" -N26 "$bin" | tr -d ' \n')
      [[ "${pe_hdr:0:8}" == 50450000 ]] || die "$bin is missing PE\\0\\0 signature"
      if [[ "$target" == x86_64-* ]]; then
        [[ "${pe_hdr:8:4}" == 6486 ]] || die "$bin is not AMD64 PE32+ (got ${pe_hdr:8:4})"
      else
        [[ "${pe_hdr:8:4}" == 64aa ]] || die "$bin is not ARM64 PE32+ (got ${pe_hdr:8:4})"
      fi
      [[ "${pe_hdr:48:4}" == 0b02 ]] || die "$bin is not PE32+ optional magic 0x020B (got ${pe_hdr:48:4})"
      ;;
    *) die "unknown release target $target" ;;
  esac
}

build_targets() {
  local seconds=$1 package=$2 bin=$3 target
  shift 3
  local args=()
  if (( $# == 1 )); then
    mkdir -p "target/release/$1"
    if [[ "$1" != aarch64-unknown-linux-gnu ]]; then args+=(--target "$1"); fi
    args+=(-o "target/release/$1/$bin")
  else
    for target in "$@"; do
      args+=(--target "$target")
    done
    args+=(--out-dir target/release)
  fi
  bounded "$seconds" "$compiler" build --aot-experimental -p "$package" --bin "$bin" "${args[@]}" --stats
  # Multi-target Windows outputs now include .exe. Keep the staging layout
  # shared with the older bootstrap that writes extensionless files.
  if (( $# > 1 )); then
    for target in "$@"; do
      if [[ "$target" == *-pc-windows-msvc && -f "target/release/$target/$bin.exe" ]]; then
        mv "target/release/$target/$bin.exe" "target/release/$target/$bin"
      fi
    done
  fi
}

verify_canary() {
  local target=$1 bin="target/release/$1/blaze-fact-shim" rc=0 output
  chmod 755 "$bin"
  verify_binary "$target" "$bin"
  if [[ "$target" == aarch64-unknown-linux-gnu ]]; then
    output=$(bounded 30 "$bin" 2>&1) || rc=$?
    [[ "$rc" == 127 && "$output" == *"started outside blaze's native runner"* ]] ||
      die "$bin exited $rc (expected refusal with exit 127): $output"
  fi
}

compress_gz() {
  local src=$1 dst=$2
  if command -v pigz >/dev/null 2>&1; then
    bounded 300 bash -o pipefail -c 'pigz -n -9 -c "$1" > "$2"' -- "$src" "$dst"
  else
    bounded 300 bash -o pipefail -c 'gzip -n -9 -c "$1" > "$2"' -- "$src" "$dst"
  fi
}

# Git Bash's sha256sum emits a '*' binary marker. The signed inventory
# requires the same two-space separator on every build host.
write_sidecar() {
  local src=$1 asset=$2 digest
  digest=$(sha256sum "$src" | awk '{print $1}')
  printf '%s  %s\n' "$digest" "$asset" > "dist/$asset.sha256"
}

package_single_bin() {
  local src=$1 asset_base=$2
  write_sidecar "$src" "$asset_base"
  compress_gz "$src" "dist/$asset_base.gz"
  write_sidecar "dist/$asset_base.gz" "$asset_base.gz"
}

package_windows_arm64() {
  local target=aarch64-pc-windows-msvc name
  local sysroot="sysroot-v$BLAZE_RELEASE-$target.bzex01"
  mkdir -p dist
  for name in blaze blaze-launcher blaze-fact-shim; do
    verify_binary "$target" "target/$name.exe"
    package_single_bin "target/$name.exe" "$name-v$BLAZE_RELEASE-$target.exe"
  done
  target/blaze.exe sysroot pack --target "$target" --out "dist/$sysroot"
  write_sidecar "dist/$sysroot" "$sysroot"
}

package_target() {
  local TARGET=$1 SRC="target/release/$1" ext=""
  if [[ "$TARGET" == *-pc-windows-msvc ]]; then ext=".exe"; fi
  package_single_bin "$SRC/blaze" "blaze-v$BLAZE_RELEASE-$TARGET$ext"
  package_single_bin "$SRC/blaze-launcher" "blaze-launcher-v$BLAZE_RELEASE-$TARGET$ext"
  package_single_bin "$SRC/blaze-fact-shim" "blaze-fact-shim-v$BLAZE_RELEASE-$TARGET$ext"
}

stage_target() {
  local TARGET=$1 SRC="target/release/$1"
  verify_binary "$TARGET" "$SRC/blaze"
  verify_binary "$TARGET" "$SRC/blaze-launcher"
  chmod 755 "$SRC/blaze" "$SRC/blaze-launcher" "$SRC/blaze-fact-shim"
  if [[ "$TARGET" == aarch64-unknown-linux-gnu ]]; then
    bash .github/scripts/release-smoke.sh "$PWD/$SRC/blaze"
  fi
  bounded 300 "$compiler" sysroot pack --out "dist/sysroot-v$BLAZE_RELEASE-$TARGET.bzex01" --target "$TARGET"
  (cd dist && sha256sum "sysroot-v$BLAZE_RELEASE-$TARGET.bzex01" > "sysroot-v$BLAZE_RELEASE-$TARGET.bzex01.sha256")
}

use_native_compiler() {
  local SRC=target/release/aarch64-unknown-linux-gnu
  verify_binary aarch64-unknown-linux-gnu "$SRC/blaze"
  chmod 755 "$SRC/blaze"
  compiler="$PWD/$SRC/blaze"
  export BLAZE_CORES=all
}

unpack_release() {
  local bin base got sysroot stage="$RUNNER_TEMP/smoke-bin"
  [[ "$TAG" =~ ^v[0-9]+\.[0-9]+(\.[0-9]+)?$ && "$TARGET" =~ ^(aarch64|x86_64)-unknown-linux-gnu$ ]]
  [[ -d dist && ! -L dist ]]
  shopt -s dotglob nullglob
  local members=(dist/*) member
  [[ ${#members[@]} == 11 ]]
  for member in "${members[@]}"; do
    [[ ! -L "$member" && -f "$member" && -s "$member" ]]
  done
  mkdir -p "$stage"
  for bin in blaze blaze-launcher blaze-fact-shim; do
    base="${bin}-${TAG}-${TARGET}"
    (cd dist && sha256sum "${base}.gz" | cmp - "${base}.gz.sha256")
    gzip -dc "dist/${base}.gz" > "$stage/${bin}"
    got=$(sha256sum "$stage/${bin}" | awk '{print $1}')
    printf '%s  %s\n' "$got" "$base" | cmp - "dist/${base}.sha256"
    chmod 755 "$stage/${bin}"
  done
  sysroot="sysroot-${TAG}-${TARGET}.bzex01"
  (cd dist && sha256sum "$sysroot" | cmp - "${sysroot}.sha256")
  timeout -k 10 120 "$stage/blaze" sysroot fetch --file "dist/${sysroot}" --target "$TARGET"
}

build_wasm() {
  local target=wasm32-unknown-unknown runtime="$RUNNER_TEMP/blaze-site.wasm"
  local compiler="$RUNNER_TEMP/smoke-bin/blaze" sysroot="sysroot-$TAG-$target.bzex01"
  "$compiler" build --target "$target" -p blaze-site-wasm -o "$runtime"
  bash .github/scripts/verify-site-wasm.sh "$runtime"
  package_single_bin "$runtime" "blaze-$TAG-$target"
  # The CLI verifies the BZEX01 directory, embedded BZWC01 segments, pin and target.
  "$compiler" sysroot pack --target "$target" --out "dist/$sysroot"
  (cd dist && sha256sum "$sysroot" > "$sysroot.sha256")
  "$compiler" sysroot fetch --target "$target" --file "dist/$sysroot" \
    --sha256 "$(awk '{print $1}' "dist/$sysroot.sha256")"
}

case "$1" in
  unpack) unpack_release ;;
  wasm) build_wasm ;;
  windows-arm64) package_windows_arm64 ;;
  prepare)
    install_tools
    prepare_inputs
    ;;
  build)
    compiler=blaze
    printf '%s\n' "$BLAZE_RELEASE" > crates/blaze-cli/RELEASE
    if [[ " $RELEASE_TARGETS " == *" x86_64-unknown-linux-gnu "* ]]; then
      export BLAZE_SYSROOT_X86_64_UNKNOWN_LINUX_GNU=/usr/x86_64-linux-gnu
    fi
    mkdir -p dist
    read -r -a targets_arr <<< "$RELEASE_TARGETS"
    (( ${#targets_arr[@]} > 0 )) || die "no release targets selected"
    [[ "${targets_arr[0]}" == aarch64-unknown-linux-gnu ]] || die "aarch64-unknown-linux-gnu must build first"
    bootstrap_version=$(bounded 30 "$compiler" --version)
    cli_targets=("${targets_arr[@]}")
    if [[ "$bootstrap_version" == "blaze 0.20261205.0 ("* ]]; then
      # The installed bootstrap needs a worker cap until the streaming compiler is available.
      BLAZE_CORES=$(nproc)
      if (( BLAZE_CORES > 16 )); then BLAZE_CORES=16; fi
      export BLAZE_CORES
      bounded 600 "$compiler" warm-toolchain --target aarch64-unknown-linux-gnu --stats
      build_targets 12000 blaze-cli blaze aarch64-unknown-linux-gnu
      use_native_compiler
      cli_targets=("${targets_arr[@]:1}")
    else
      export BLAZE_CORES=all
    fi
    for target in "${targets_arr[@]}"; do
      bounded 600 "$compiler" warm-toolchain --target "$target" --stats
    done
    # Give each target the same time budget it had in a dedicated invocation.
    build_targets "$((600 * ${#targets_arr[@]}))" blaze-fact-shim blaze-fact-shim "${targets_arr[@]}"
    for target in "${targets_arr[@]}"; do
      verify_canary "$target"
    done
    if (( ${#cli_targets[@]} > 0 )); then
      build_targets "$((12000 * ${#cli_targets[@]}))" blaze-cli blaze "${cli_targets[@]}"
    fi
    if [[ "$compiler" == blaze ]]; then
      use_native_compiler
    fi
    # Only the compiler built from this checkout is guaranteed to understand
    # the new target. Run its output on Windows before building the CLI there.
    if [[ "${RELEASE_WINDOWS_ARM64:-false}" == true ]]; then
      target=aarch64-pc-windows-msvc
      bootstrap=target/bootstrap/stage1/blaze-bootstrap.exe
      mkdir -p "${bootstrap%/*}"
      bounded 600 "$compiler" warm-toolchain --target "$target" --stats
      bounded 12000 "$compiler" build --aot-experimental -p blaze-bootstrap --bin blaze-bootstrap \
        --target "$target" -o "$bootstrap" --stats
      verify_binary "$target" "$bootstrap"
    fi
    build_targets "$((3600 * ${#targets_arr[@]}))" blaze-launcher blaze-launcher "${targets_arr[@]}"

    # Overlap background single-file gzip compression across targets (zero tar, zero xz).
    archive_pids=()
    archive_names=()
    for idx in "${!targets_arr[@]}"; do
      target=${targets_arr[idx]}
      echo "::group::stage & pack sysroot ${target}"
      stage_target "$target"
      echo "::endgroup::"
      if (( idx + 1 == ${#targets_arr[@]} )); then
        package_target "$target"
      else
        package_target "$target" >"$RUNNER_TEMP/archive-${target}.log" 2>&1 &
        archive_pids+=("$!")
        archive_names+=("$target")
      fi
    done
    archive_failed=0
    for idx in "${!archive_pids[@]}"; do
      rc=0
      wait "${archive_pids[idx]}" || rc=$?
      target=${archive_names[idx]}
      if (( rc != 0 )); then
        echo "::error::archive target ${target} failed (exit=${rc})" >&2
        if [[ -f "$RUNNER_TEMP/archive-${target}.log" ]]; then cat "$RUNNER_TEMP/archive-${target}.log"; fi
        archive_failed=1
      fi
    done
    (( archive_failed == 0 )) || die "release target archiving failed"
    mv "$library"/library-*.tar.xz dist/
    ;;
  *) die "expected prepare, build, unpack, wasm or windows-arm64" ;;
esac
