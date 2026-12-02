#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT_DIR="$ROOT/site/v0.2/gen"
mkdir -p "$OUT_DIR"

BLAZE="${BLAZE_BIN:-/Users/andrewgazelka/.blaze/bin/blaze}"
if [ ! -x "$BLAZE" ]; then
  BLAZE="$(command -v blaze)"
fi

# Verify Blaze's Rust GPU shader emitter tests (`gpu::emit` WGSL + MSL) via Blaze.
cd "$ROOT"
"$BLAZE" test --manifest-path apps/Cargo.toml -p blaze-v02-shaders
