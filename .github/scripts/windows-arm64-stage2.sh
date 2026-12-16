#!/usr/bin/env bash
# Run on Windows ARM64 using Git Bash with the release sysroot already staged.
set -euo pipefail

# The bootstrap compiler reads the release fallback from the source tree.
[[ "$BLAZE_RELEASE" =~ ^[0-9]+\.[0-9]+(\.[0-9]+)?$ ]]
printf '%s\n' "$BLAZE_RELEASE" > crates/blaze-cli/RELEASE
root=$PWD
compiler=target/bootstrap/stage1/blaze-bootstrap.exe
# Keep the full compiler graph and worker scratch within the runner's memory.
BLAZE_BOOTSTRAP_JOBS=1 "$compiler" build -p blaze-cli --bin blaze --sysroot target/sysroot --out target/blaze.exe
cli="$PWD/target/blaze.exe"
bash .github/scripts/windows-arm64-helpers.sh

# The runner's shared temporary directory can grant read access to other
# principals. Set the private store ACL before the CLI creates any secrets.
new_private_home() {
  home=$(mktemp -d "$(cygpath -u "$RUNNER_TEMP")/blaze.XXXXXXXX")
  BLAZE_HOME=$(cygpath -w "$home")
  export BLAZE_HOME BLAZE_CORES=1
  owner=$(whoami.exe | tr -d '\r')
  MSYS2_ARG_CONV_EXCL='*' icacls.exe "$BLAZE_HOME" /inheritance:r /grant:r "$owner:(OI)(CI)F"
}
new_private_home
cp -R target/sysroot "$home/toolchain"

version=$("$cli" --version)
[[ "$version" == "blaze $BLAZE_RELEASE ("* ]] || { echo "::error::unexpected CLI version '$version'" >&2; exit 1; }
"$cli" --help
cd crates/blaze-bootstrap/tests/windows-store
"$cli" build --offline --workers 1 --emit=standalone -o store.exe
output=$(./store.exe)
[[ "$output" == "synced 42" ]] || { echo "::error::unexpected Stage 2 output '$output'" >&2; exit 1; }

# Pack the toolchain populated by the first offline build. Exercise the
# installation from a clean home with only the published BZEX01 bundle.
cd "$root"
bash .github/scripts/release-build.sh windows-arm64
target=aarch64-pc-windows-msvc
sysroot="dist/sysroot-v$BLAZE_RELEASE-$target.bzex01"
new_private_home
"$cli" sysroot fetch --target "$target" --file "$sysroot" \
  --sha256 "$(awk '{print $1}' "$sysroot.sha256")"
test -s "$home/toolchain/$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)"

cd crates/blaze-bootstrap/tests/windows-unwind
"$cli" build --offline --workers 1 --emit=standalone -o unwind.exe
output=$(./unwind.exe)
[[ "$output" == "windows unwind ok" ]] || { echo "::error::unexpected unwind output '$output'" >&2; exit 1; }

# MSYS may map a Windows exception to a shell signal. Check that the program
# reached the intended boundary and did not return to its catch_unwind caller.
expect_abort() {
  local output status=0
  output=$(./unwind.exe "$1" 2>&1) || status=$?
  if [[ "$status" == 0 || "$output" != *"windows unwind entering $2 panic"* || "$output" == *"windows unwind failed"* ]]; then
    echo "::error::unexpected $1 result ($status) '$output'" >&2
    exit 1
  fi
}
expect_abort --abort second
expect_abort --abort-ffi nounwind

# Exercise the exact sibling binaries packaged by release-build.sh, using
# the fetched toolchain. Inherited restrictions must survive --allow-all.
test -s "$root/target/blaze-launcher.exe"
cd "$root/crates/blaze-bootstrap/tests/windows-jit"
reject_grants() {
  local output status=0
  output=$(Blaze_Launch_Grants=restricted "$@" 2>&1) || status=$?
  if [[ "$status" == 0 || "$status" == 42 || "$output" != *"cannot enforce inherited capability or grant restrictions"* ]]; then
    echo "::error::unexpected inherited grant result ($status) '${output:0:1024}'" >&2
    exit 1
  fi
}

# Plain run with no guest arguments must select the confined sibling too.
confined_run() {
  BLAZE_LAUNCHER='C:\..\invalid.exe' BLAZE_TEST_PARENT_ONLY=private "$cli" run --offline --workers 1 "$@"
}
output=$(confined_run)
if [[ "${output//$'\r'/}" != "hello windows" ]]; then
  echo "::error::unexpected default Windows run output '$output'" >&2
  exit 1
fi

cleanup=$'windows jit cleanup 1\nwindows jit cleanup 2'
check_confined() {
  local status=0 output fill bytes
  local args=("$@" -- "guest argument" confined)
  reject_grants "$cli" run --offline --workers 1 "${args[@]}"
  output=$(confined_run "${args[@]}" 2>"$home/guest.stderr") || status=$?
  # Capture both 96 KiB streams. Live CLI diagnostics can share stderr.
  printf -v fill '%*s' $((96 * 1024)) ''
  bytes=$(tr -cd '@' < "$home/guest.stderr" | wc -c)
  if [[ "$status" != 42 || "${output//$'\r'/}" != "${fill// /o}$cleanup" || "$bytes" -lt "${#fill}" ]]; then
    tr -d '@' < "$home/guest.stderr" >&2
    echo "::error::confined Windows run $* exited $status, stdout ${#output} bytes, stderr $bytes guest bytes" >&2
    exit 1
  fi
}
check_confined
check_confined --jit

jit=("$cli" run --jit --offline --allow-all --workers 1 -- "guest argument")
reject_grants "${jit[@]}"

# An explicit launcher cannot silently fall back to the sibling. An absolute
# path with a parent traversal fails Windows' local drive path validation.
status=0
output=$(BLAZE_LAUNCHER='C:\..\invalid.exe' "${jit[@]}" 2>&1) || status=$?
if [[ "$status" == 0 || "$status" == 42 || "$output" != *"fully qualified local BLAZE_LAUNCHER path"* ]]; then
  echo "::error::unexpected launcher override result ($status) '$output'" >&2
  exit 1
fi

status=0
output=$("${jit[@]}") || status=$?
if [[ "$status" != 42 || "${output//$'\r'/}" != "$cleanup" ]]; then
  echo "::error::unexpected Windows JIT result ($status) '$output'" >&2
  exit 1
fi

# Test functions have no Rust main wrapper. Check confinement, both entry
# ABIs and a real unwind. An explicit exit(101) must not pass should_panic.
suite=("$cli" test --offline --workers 1 --bin windows-jit)
status=0
# Confined tests always use the trusted sibling, ignoring run overrides.
output=$(BLAZE_LAUNCHER='C:\..\invalid.exe' BLAZE_TEST_PARENT_ONLY=private "${suite[@]}" 2>&1) || status=$?
printf '%s\n' "$output"
if [[ "$status" != 0 || "$output" != *"ran 3: 3 passed, 0 failed"* ]]; then
  echo "::error::unexpected Windows test result ($status)" >&2
  exit 1
fi
status=0
output=$("${suite[@]}" -- --ignored exits_without_panicking 2>&1) || status=$?
printf '%s\n' "$output"
if [[ "$status" == 0 || "$output" != *"exited with code 101 and wrote no report"* || "$output" != *"ran 1: 0 passed, 1 failed"* ]]; then
  echo "::error::Windows test runner did not distinguish exit(101) from panic ($status)" >&2
  exit 1
fi
