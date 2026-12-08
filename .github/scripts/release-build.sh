#!/usr/bin/env bash
# Cut release inputs, build on the shared store, and package the selected targets.
set -euo pipefail
export LC_ALL=C MACOSX_DEPLOYMENT_TARGET=13.0
die() { echo "::error::$*" >&2; exit 1; }
bounded() { local seconds=$1; shift; timeout -k 30 "$seconds" "$@"; }

shelf="$RUNNER_TEMP/toolchain-shelf"
library="$RUNNER_TEMP/library"
pinned=$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)
remote=(--remote-cache https://pkg.ix.dev --stats)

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
    *) die "unknown release target $target" ;;
  esac
}

target_flags() {
  target_args=()
  if [[ "$1" != aarch64-unknown-linux-gnu ]]; then target_args=(--target "$1"); fi
}

build_canary() {
  local target=$1 bin="target/release/$1/blaze-fact-shim" rc=0 output
  local target_args
  target_flags "$target"
  mkdir -p "$(dirname "$bin")"
  bounded 600 "$compiler" build --aot-experimental "${target_args[@]}" -p blaze-fact-shim --bin blaze-fact-shim -o "$bin" "${remote[@]}"
  chmod 755 "$bin"
  verify_binary "$target" "$bin"
  if [[ "$target" == aarch64-unknown-linux-gnu ]]; then
    output=$(bounded 30 "$bin" 2>&1) || rc=$?
    [[ "$rc" == 127 && "$output" == *"started outside blaze's native runner"* ]] ||
      die "$bin exited $rc (expected refusal with exit 127): $output"
  fi
}

archive_target() {
  local NAME=$1 xz_threads=$2
  bounded 600 bash -o pipefail -c 'tar cf - "$1" | xz -6 -T"$2" > "dist/$1.tar.xz"' -- "$NAME" "$xz_threads"
  (cd dist && sha256sum "$NAME.tar.xz" > "$NAME.tar.xz.sha256")
}

build_and_stage_target() {
  local TARGET=$1 SRC="target/release/$1" NAME="blaze-v$BLAZE_RELEASE-$1"
  local target_args
  target_flags "$TARGET"
  bounded 12000 "$compiler" build --aot-experimental "${target_args[@]}" -p blaze-cli --bin blaze -o "$SRC/blaze" "${remote[@]}"
  chmod 755 "$SRC/blaze"
  # Immediately self-host on the freshly built ARM64 blaze (f7s4, with all current backend/emitter
  # fixes and 3x lower RAM) for ARM64 blaze-launcher and all subsequent cross-compiled targets.
  if [[ "$TARGET" == aarch64-unknown-linux-gnu ]]; then
    compiler="$PWD/$SRC/blaze"
    export BLAZE_CORES=all
  fi
  [[ -x "$compiler" ]] || die "missing freshly built ARM64 blaze at $compiler (aarch64-unknown-linux-gnu must build first)"
  bounded 3600 "$compiler" build --aot-experimental "${target_args[@]}" -p blaze-launcher --bin blaze-launcher -o "$SRC/blaze-launcher" "${remote[@]}"
  verify_binary "$TARGET" "$SRC/blaze"
  verify_binary "$TARGET" "$SRC/blaze-launcher"

  rm -rf "$NAME"
  mkdir -p "$NAME"
  cp LICENSE-APACHE LICENSE-MIT README.md "$NAME/"
  install -m 755 "$SRC/blaze" "$NAME/blaze-$BLAZE_RELEASE"
  install -m 755 "$SRC/blaze-launcher" "$SRC/blaze-fact-shim" "$NAME/"
  ln -s "blaze-$BLAZE_RELEASE" "$NAME/blaze"
  cp -R "$shelf" "$NAME/toolchain"
  [[ -f "$NAME/toolchain/$pinned" ]] || die "bundled toolchain shelf missing pinned manifest $pinned for $TARGET"
  chmod 644 "$NAME/toolchain/"*
  if [[ "$TARGET" == aarch64-unknown-linux-gnu ]]; then
    bash .github/scripts/release-smoke.sh "$PWD/$NAME/blaze"
  fi
}

build_target_pipeline() {
  local target=$1
  if [[ "$target" != aarch64-unknown-linux-gnu ]]; then
    [[ -x "$compiler" ]] || die "missing freshly built ARM64 blaze at $compiler before cross-target $target"
    bounded 600 "$compiler" warm-toolchain --target "$target" --stats
  fi
  build_canary "$target"
  build_and_stage_target "$target"
}

case "$1" in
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
    # Cap workers only for the installed 0.20261205.0 bootstrap to limit per-worker frame RSS.
    bootstrap_version=$(bounded 30 "$compiler" --version)
    if [[ "$bootstrap_version" == "blaze 0.20261205.0 ("* ]]; then
      export BLAZE_CORES=16
    else
      export BLAZE_CORES=all
    fi
    bounded 600 "$compiler" warm-toolchain --target aarch64-unknown-linux-gnu --stats
    # Go straight into sequential target AOT builds (pre-fanout `blaze check` had 0% cross-`-p`
    # reuse under 0.20261205.0, wasted ~45m, and blew ix-cpu-32's ~26 GB RSS commit ceiling).
    # Overlap lightweight background xz/sha256 archiving across targets.
    archive_pids=()
    archive_names=()
    for idx in "${!targets_arr[@]}"; do
      target=${targets_arr[idx]}
      name="blaze-v$BLAZE_RELEASE-$target"
      echo "::group::build target ${target}"
      build_target_pipeline "$target"
      echo "::endgroup::"
      if (( idx + 1 == ${#targets_arr[@]} )); then
        archive_target "$name" 0
      else
        archive_target "$name" 4 >"$RUNNER_TEMP/archive-${target}.log" 2>&1 &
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
  *) die "expected prepare or build" ;;
esac
