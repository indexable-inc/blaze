#!/usr/bin/env bash
# Execute the packaged compiler against a real std hello-world project.
set -euo pipefail
bin=$1
version=$(timeout -k 5 15 "$bin" --version)
if [[ "$version" != "blaze $BLAZE_RELEASE "* ]]; then
  echo "::error::unexpected release version: $version" >&2
  exit 1
fi
echo "$version"
timeout -k 5 15 "$bin" toolchain
smoke=$(mktemp -d "$RUNNER_TEMP/release-smoke.XXXXXX")
trap 'rm -rf "$smoke"' EXIT
mkdir "$smoke/src"
cp harness/versus/hello/{Cargo.toml,Cargo.lock} "$smoke/"
printf 'fn main() { println!("blaze-release-smoke-ok"); }\n' > "$smoke/src/main.rs"
output=$(cd "$smoke" && timeout -k 10 150 "$bin" run -q --offline)
if [[ "$output" != blaze-release-smoke-ok ]]; then
  echo "::error::unexpected hello-world output: $output" >&2
  exit 1
fi
