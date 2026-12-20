#!/usr/bin/env bash
set -euo pipefail

# Use a pinned llvm-readobj to inspect native PE headers and unwind data.
version=20261202
archive="llvm-mingw-$version-ucrt-aarch64"
sha256=cd0f47fbc4ce22b9b584fc57e0b9a0107fca4230c462c26302415834fa880d0a
tools=$(mktemp -d "$(cygpath -u "$RUNNER_TEMP")/llvm-mingw.XXXXXXXX")
(
  cd "$tools"
  curl -fsSL --retry 3 "https://github.com/mstorsjo/llvm-mingw/releases/download/$version/$archive.zip" -o "$archive.zip"
  printf '%s  %s\n' "$sha256" "$archive.zip" | sha256sum -c -
  # Git Bash's GNU tar cannot read ZIP files. Use the Windows bsdtar.
  "$(cygpath -u "$SYSTEMROOT")/System32/tar.exe" -xf "$archive.zip"
)

bin="$tools/$archive/bin"
out=target/bootstrap
compiler="$out/stage1/blaze-bootstrap.exe"
header=$("$bin/llvm-readobj.exe" --file-headers "$compiler")
[[ "$header" == *"Machine: IMAGE_FILE_MACHINE_ARM64 (0xAA64)"* ]] || {
  echo "::error::$compiler is not a native Windows ARM64 executable" >&2
  exit 1
}

"$compiler" --help
check_closure() {
  local target=$1 closure
  shift
  closure=$("$compiler" build --manifest-path crates/blaze-bootstrap/tests/front/Cargo.toml \
    "$@" --print-closure)
  printf '%s\n' "$closure"
  [[ "$closure" == *"target=$target,"* && "$closure" == *front-smoke* && "$closure" == *helper* ]]
}
check_closure aarch64-pc-windows-msvc
check_closure aarch64-pc-windows-msvc --target aarch64-pc-windows-msvc
check_closure aarch64-unknown-linux-gnu --target aarch64-unknown-linux-gnu

# The Stage 1 lazy runner needs POSIX mappings and TLS. Reject it before
# opening the workspace. The Stage 2 job exercises the Windows JIT launcher.
if diagnostic=$("$compiler" run --manifest-path nonexistent/Cargo.toml 2>&1); then
  echo "::error::unexpected bootstrap JIT execution on Windows" >&2
  exit 1
fi
[[ "$diagnostic" == *'blaze-bootstrap run is unavailable on Windows'* ]]

# Resolve the CLI as well, including Windows-only edges in the workspace lockfile.
"$compiler" build -p blaze-cli --bin blaze --print-closure > "$out/cli-closure.txt"
grep -Eq 'target blaze-spawn .*blaze_sys=' "$out/cli-closure.txt"

# Upstream body probes must work without the installed shelf, just like linking.
fixture=crates/blaze-bootstrap/tests
"$compiler" build --manifest-path "$fixture/freestanding/Cargo.toml" --no-sysroot --check-item freestanding::answer

# Exercise the full source-to-PE path and loader-managed TLS without a toolchain shelf.
for name in freestanding windows-tls; do
  "$compiler" build --manifest-path "$fixture/$name/Cargo.toml" --no-sysroot --out-dir "$out"
  header=$("$bin/llvm-readobj.exe" --file-headers "$out/$name.exe")
  [[ "$header" == *"Machine: IMAGE_FILE_MACHINE_ARM64 (0xAA64)"* ]]
  # Stage 2 enters compiler code on the main thread before worker dispatch.
  [[ "$header" == *"SizeOfStackReserve: 16777216"* && "$header" == *"SizeOfStackCommit: 4096"* ]]
  if [[ "$name" == windows-tls ]]; then
    records=$("$bin/llvm-readobj.exe" --coff-imports --coff-tls-directory --unwind "$out/$name.exe")
    [[ "$records" == *"Name: bcryptprimitives.dll"*"Symbol: ProcessPrng"* ]]
    [[ "$records" == *"Name: user32.dll"*"Symbol: GetSystemMetrics"* ]]
    [[ "$records" == *"AddressOfIndex: 0x"* && "$records" == *"IMAGE_SCN_ALIGN_4096BYTES"* ]]
    [[ "$records" == *"stp x29, x30"* ]]
  fi
  status=0
  "$out/$name.exe" || status=$?
  [[ "$status" == 42 ]] || { echo "::error::$name.exe returned $status, expected 42" >&2; exit 1; }
done

# Check that replay preserves the PE's TLS directory, imports and unwind data.
cache=$(mktemp -d "$out/fn-cache.XXXXXXXX")
for pass in cold warm; do
  "$compiler" build --manifest-path "$fixture/windows-tls/Cargo.toml" --no-sysroot \
    --cache-dir "$cache" --out "$out/$pass.exe" 2>&1 | tee "$out/$pass.log"
  cmp "$out/windows-tls.exe" "$out/$pass.exe"
done
grep -Eq 'fn_cache hits=[0-9]+ misses=[1-9][0-9]* stores=[1-9][0-9]* corrupt=0' "$out/cold.log"
grep -Eq 'fn_cache hits=[1-9][0-9]* misses=0 stores=0 corrupt=0' "$out/warm.log"

if diagnostic=$("$compiler" build --manifest-path "$fixture/front/Cargo.toml" --no-sysroot 2>&1); then
  echo "::error::--no-sysroot accepted a crate that requires the toolchain" >&2
  exit 1
fi
[[ "$diagnostic" == *'--no-sysroot requires #![no_core]'* ]]
