#!/bin/sh -eu
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$ROOT"

CC_BIN=${CC:-}
if [ -z "$CC_BIN" ]; then
    for cand in cc clang gcc tcc; do
        if command -v "$cand" >/dev/null 2>&1; then
            CC_BIN=$cand
            break
        fi
    done
fi
if [ -z "$CC_BIN" ]; then
    printf 'error: no C99 compiler found (tried cc, clang, gcc, tcc); set CC=/path/to/cc\n' >&2
    exit 1
fi

OUT_DIR=target/bootstrap
mkdir -p "$OUT_DIR"
SOURCE_DATE_EPOCH=0 "$CC_BIN" -std=c99 -O2 tools/mblaze/bootstrap.c -o "$OUT_DIR/driver"
exec "$OUT_DIR/driver" "$@"
