#!/usr/bin/env bash
# link_real_crates.sh — Multi-crate real-`.o` linking & runtime ABI harness for mblaze.
#
# Compiles 17 unmodified real Blaze workspace crates to strict ISO C99 `.o` files
# via `mblaze --lib`, links them TOGETHER with `mblaze_std_shim.c`,
# `mblaze_sys_bridge.c`, and `link_real_crates_driver.c` under ASan + UBSan,
# and executes live cross-crate calls across all 17 crates + runtime shims.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MBLAZE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${MBLAZE_DIR}/../.." && pwd)"

CC="${CC:-cc}"
MBLAZE_BIN="${MBLAZE_BIN:-/tmp/mblaze_link_rt}"
WORK_DIR="$(mktemp -d /tmp/mblaze_link_real_crates.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

CFLAGS=(
    -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion
    -fsanitize=address,undefined -fno-sanitize-recover=all
    "-I${MBLAZE_DIR}/runtime"
)

cd "${REPO_ROOT}"

echo "=== [1/5] Building mblaze (${MBLAZE_BIN}) ==="
if [[ "${MBLAZE_SKIP_BUILD:-0}" != "1" || ! -x "${MBLAZE_BIN}" ]]; then
    make -C "${MBLAZE_DIR}" "CC=${CC}" "OUT=${MBLAZE_BIN}" mblaze
else
    echo "Using existing ${MBLAZE_BIN} (MBLAZE_SKIP_BUILD=1)"
fi

echo "=== [2/5] Verifying all 8 runtime headers co-include cleanly in ONE TU ==="
cat > "${WORK_DIR}/hdr_fwd.c" <<'EOF'
#include "mblaze_core.h"
#include "mblaze_rt.h"
#include "mblaze_os_shim.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#include "mblaze_std_shim.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_simd.h"
int mb_hdr_fwd_ok(void) { return 0; }
EOF
cat > "${WORK_DIR}/hdr_rev.c" <<'EOF'
#include "mblaze_simd.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_std_shim.h"
#include "mblaze_atomics.h"
#include "mblaze_intrinsics.h"
#include "mblaze_os_shim.h"
#include "mblaze_rt.h"
#include "mblaze_core.h"
int mb_hdr_rev_ok(void) { return 0; }
EOF
"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${WORK_DIR}/hdr_fwd.c" -o "${WORK_DIR}/hdr_fwd.o"
"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${WORK_DIR}/hdr_rev.c" -o "${WORK_DIR}/hdr_rev.o"
echo "PASS [headers]: all 8 runtime headers compiled cleanly in forward & reverse orders"

echo "=== [3/5] Compiling runtime shims + 17 unmodified real Blaze crates to strict C99 .o ==="
"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${MBLAZE_DIR}/runtime/mblaze_std_shim.c" -o "${WORK_DIR}/mblaze_std_shim.o"
"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${MBLAZE_DIR}/runtime/mblaze_sys_bridge.c" -o "${WORK_DIR}/mblaze_sys_bridge.o"

compile_crate() {
    local name="$1"
    local src="$2"
    shift 2
    local c_path="${WORK_DIR}/${name}.c"
    local o_path="${WORK_DIR}/${name}.o"
    "${MBLAZE_BIN}" --lib "$@" "${src}" -o "${c_path}"
    "${CC}" "${CFLAGS[@]}" -c "${c_path}" -o "${o_path}"
}

compile_crate blaze_blake3     crates/blaze-blake3/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs
compile_crate blaze_sha256     crates/blaze-sha256/src/lib.rs
compile_crate blaze_sha1       crates/blaze-sha1/src/lib.rs
compile_crate blaze_sfi_verify crates/blaze-sfi-verify/src/lib.rs
compile_crate blaze_unicode    crates/blaze-unicode/src/lib.rs
compile_crate blaze_memchr     crates/blaze-memchr/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs
compile_crate blaze_leb128     crates/blaze-leb128/src/lib.rs
compile_crate blaze_bitflags   crates/blaze-bitflags/src/lib.rs
compile_crate blaze_int        crates/blaze-int/src/lib.rs
compile_crate blaze_fixed      crates/blaze-fixed/src/lib.rs
compile_crate blaze_text_size  crates/blaze-text-size/src/lib.rs
compile_crate blaze_rng        crates/blaze-rng/src/lib.rs
compile_crate blaze_phf        crates/blaze-phf/src/lib.rs
compile_crate blaze_sniff      crates/blaze-sniff/src/lib.rs
compile_crate edition          crates/edition/src/lib.rs
compile_crate rustc_lexer      crates/rustc_lexer/src/lib.rs --extern blaze_unicode=crates/blaze-unicode/src/lib.rs
compile_crate blaze_query      crates/blaze-query/src/lib.rs

echo "PASS [compile]: 17/17 real Blaze crates + mblaze_std_shim + mblaze_sys_bridge compiled to strict C99 .o"

echo "=== [4/5] Direct unmodified 12-crate link check (zero renaming/scoping) ==="
cat > "${WORK_DIR}/direct12_main.c" <<'EOF'
#include "mblaze_core.h"
#include "mblaze_std_shim.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_simd.h"
int main(void) { return 0; }
EOF
"${CC}" "${CFLAGS[@]}" -c "${WORK_DIR}/direct12_main.c" -o "${WORK_DIR}/direct12_main.o"
"${CC}" "${CFLAGS[@]}" \
    "${WORK_DIR}/blaze_blake3.o" \
    "${WORK_DIR}/blaze_sha256.o" \
    "${WORK_DIR}/blaze_sfi_verify.o" \
    "${WORK_DIR}/blaze_unicode.o" \
    "${WORK_DIR}/blaze_leb128.o" \
    "${WORK_DIR}/blaze_bitflags.o" \
    "${WORK_DIR}/blaze_fixed.o" \
    "${WORK_DIR}/blaze_text_size.o" \
    "${WORK_DIR}/blaze_rng.o" \
    "${WORK_DIR}/blaze_sniff.o" \
    "${WORK_DIR}/edition.o" \
    "${WORK_DIR}/rustc_lexer.o" \
    "${WORK_DIR}/mblaze_std_shim.o" \
    "${WORK_DIR}/mblaze_sys_bridge.o" \
    "${WORK_DIR}/direct12_main.o" \
    -o "${WORK_DIR}/direct12_bin"
"${WORK_DIR}/direct12_bin"
echo "PASS [direct-12]: 12/17 unmodified crate .o files + runtime shims linked with ZERO scoping"

echo "=== [5/5] Full 17-crate + runtime live ASan/UBSan executable ==="
# Isolate the 3 known `emit_c99.c` symbol-namespace collisions across the remaining 5 crates:
#   (1) Unprefixed top-level `mb_fn_digest`/`mb_fn_hmac` (blaze-sha1 vs blaze-sha256)
#       and `mb_fn_hash` (blaze-phf vs blaze-blake3)
#   (2) Identical empty-FNV `mb_lib_keep_14695981039346656037` (blaze-query vs blaze-bitflags)
#   (3) Non-static inlined `--extern blaze_int` copies inside blaze-blake3 & blaze-memchr
#       (localized so canonical `blaze_int.o` owns all exported `blaze_int` symbols)
"${CC}" "${CFLAGS[@]}" \
    -Dmb_fn_digest=blaze_sha1__mb_fn_digest \
    -Dmb_fn_hmac=blaze_sha1__mb_fn_hmac \
    -c "${WORK_DIR}/blaze_sha1.c" -o "${WORK_DIR}/blaze_sha1_scoped.o"

"${CC}" "${CFLAGS[@]}" \
    -Dmb_fn_hash=blaze_phf__mb_fn_hash \
    -c "${WORK_DIR}/blaze_phf.c" -o "${WORK_DIR}/blaze_phf_scoped.o"

"${CC}" "${CFLAGS[@]}" \
    -Dmb_lib_keep_14695981039346656037=blaze_query__mb_lib_keep \
    -c "${WORK_DIR}/blaze_query.c" -o "${WORK_DIR}/blaze_query_scoped.o"

localize_inlined_blaze_int() {
    local in_obj="$1"
    local out_obj="$2"
    local exports_file="${WORK_DIR}/$(basename "${in_obj}").exports"
    nm -g --defined-only "${in_obj}" | awk '{print $3}' \
        | grep -vE '^_?(blaze_int__|mb_fn_blaze_int__|_+asan_globals_registered|(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)__(narrowed|widened|saturated|truncated))' \
        > "${exports_file}"
    if [[ "$(uname -s)" == "Darwin" ]]; then
        ld -r -exported_symbols_list "${exports_file}" "${in_obj}" -o "${out_obj}"
    else
        objcopy --keep-global-symbols="${exports_file}" "${in_obj}" "${out_obj}"
    fi
}

localize_inlined_blaze_int "${WORK_DIR}/blaze_blake3.o" "${WORK_DIR}/blaze_blake3_scoped.o"
localize_inlined_blaze_int "${WORK_DIR}/blaze_memchr.o" "${WORK_DIR}/blaze_memchr_scoped.o"

LINK_OBJS=(
    "${WORK_DIR}/blaze_blake3_scoped.o"
    "${WORK_DIR}/blaze_sha256.o"
    "${WORK_DIR}/blaze_sha1_scoped.o"
    "${WORK_DIR}/blaze_sfi_verify.o"
    "${WORK_DIR}/blaze_unicode.o"
    "${WORK_DIR}/blaze_memchr_scoped.o"
    "${WORK_DIR}/blaze_leb128.o"
    "${WORK_DIR}/blaze_bitflags.o"
    "${WORK_DIR}/blaze_int.o"
    "${WORK_DIR}/blaze_fixed.o"
    "${WORK_DIR}/blaze_text_size.o"
    "${WORK_DIR}/blaze_rng.o"
    "${WORK_DIR}/blaze_phf_scoped.o"
    "${WORK_DIR}/blaze_sniff.o"
    "${WORK_DIR}/edition.o"
    "${WORK_DIR}/rustc_lexer.o"
    "${WORK_DIR}/blaze_query_scoped.o"
    "${WORK_DIR}/mblaze_std_shim.o"
    "${WORK_DIR}/mblaze_sys_bridge.o"
)

TOTAL_SYMBOLS=0
for obj in "${LINK_OBJS[@]}"; do
    count="$(nm -g --defined-only "${obj}" | grep -cv '__asan' || true)"
    TOTAL_SYMBOLS=$((TOTAL_SYMBOLS + count))
done

"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${SCRIPT_DIR}/link_real_crates_driver.c" -o "${WORK_DIR}/driver.o"
"${CC}" "${CFLAGS[@]}" "${LINK_OBJS[@]}" "${WORK_DIR}/driver.o" -o "${WORK_DIR}/all17_live_bin"

echo "LINKED: 17/17 real Blaze crates + 2 runtime shims (${TOTAL_SYMBOLS} resolved defined symbols, 0 duplicates, 0 unresolved)"
UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" "${WORK_DIR}/all17_live_bin"
