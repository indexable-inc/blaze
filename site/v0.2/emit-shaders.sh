#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT_DIR="$ROOT/site/v0.2/gen"
mkdir -p "$OUT_DIR"

BLAZE="${BLAZE_BIN:-/Users/andrewgazelka/.blaze/bin/blaze}"
if [ ! -x "$BLAZE" ]; then
  BLAZE="$(command -v blaze)"
fi

# Run Blaze's Rust GPU shader emitter binary and extract WGSL + MSL outputs.
RAW="$(cd "$ROOT" && "$BLAZE" run -q --manifest-path apps/Cargo.toml -p blaze-v02-shaders 2>&1)"

python3 - "$OUT_DIR" "$RAW" <<'PY'
import sys, os, re

out_dir, raw = sys.argv[1], sys.argv[2]
pairs = [
    ("COMPUTE_WGSL", "compute.wgsl"),
    ("RENDER_WGSL", "render.wgsl"),
    ("RENDER_MSL", "render.metal"),
]
for tag, fname in pairs:
    m = re.search(rf"===BEGIN_{tag}===\n(.*?)\n===END_{tag}===", raw, re.S)
    if not m:
        print(raw, file=sys.stderr)
        sys.exit(f"Failed to extract {tag} from blaze output")
    path = os.path.join(out_dir, fname)
    with open(path, "w") as f:
        f.write(m.group(1).strip() + "\n")
    print(f"Emitted {path} ({len(m.group(1))} bytes)")
PY
