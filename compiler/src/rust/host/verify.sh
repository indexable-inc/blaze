#!/bin/sh
# Run from compiler/. No inputs from the corpus.
set -eu
export PATH="$(git rev-parse --show-toplevel)/tools/bin:$HOME/.local/zig:$PATH"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
root=$(realpath "$root")
mkdir "$root/src" "$root/out"
printf declared >"$root/src/input"
zig cc -O2 src/rust/host/worker.c -o "$root/worker"
rustc +nightly-2026-11-15 --crate-type cdylib src/rust/host/hostile.rs -o "$root/script.dylib"
export BLAZE_HOST_FIXTURE=$root
zig build check
zig build test -Dfilter=rust.host
zig run -O ReleaseFast src/rust/host/bench.zig
