#!/usr/bin/env bash
# Build the Windows companions with the same Stage 1 and pinned shelf as the CLI.
set -euo pipefail

compiler=target/bootstrap/stage1/blaze-bootstrap.exe
for name in blaze-fact-shim blaze-launcher; do
  "$compiler" build -p "$name" --bin "$name" --sysroot target/sysroot --out "target/$name.exe"
done

# The shim only answers requests from a native build. Check the same refusal
# as the Linux release canary, including the diagnostic and status.
status=0
output=$(target/blaze-fact-shim.exe 2>&1) || status=$?
if [[ "$status" != 127 || "$output" != *"started outside blaze's native runner"* ]]; then
  echo "::error::unexpected fact shim result ($status) '$output'" >&2
  exit 1
fi

# The Windows launcher supports streaming bootstrap installs independently of JIT.
output=$(target/blaze-launcher.exe bootstrap --help)
[[ "$output" == *"usage: blaze-launcher bootstrap --bundle-stdin"* ]] || {
  echo "::error::unexpected launcher output '$output'" >&2
  exit 1
}
