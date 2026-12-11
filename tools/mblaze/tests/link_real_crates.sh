#!/usr/bin/env bash
# link_real_crates.sh — Multi-crate real-`.o` linking & runtime ABI harness for mblaze.
#
# Compiles ALL 29 unmodified real Blaze workspace crates to strict ISO C99 `.o`
# files via `mblaze --lib`, verifies 25/29 link directly with ZERO scoping or
# object-file rewriting (proving Wave I's zero-dup `--extern` `static inline`
# linkage fix), links ALL 29 crates + `mblaze_std_shim.c` + `mblaze_sys_bridge.c`
# + `link_real_crates_driver.c` TOGETHER into ONE live ASan + UBSan executable,
# and executes live cross-crate calls across all 29 crates + runtime shims.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MBLAZE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${MBLAZE_DIR}/../.." && pwd)"

CC="${CC:-cc}"
MBLAZE_BIN="${MBLAZE_BIN:-/tmp/mblaze_link_rt}"
JOBS="${JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)}"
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

echo "=== [2/5] Verifying all 8 runtime headers (+ sys_pal) co-include cleanly in ONE TU ==="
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
#include "mblaze_sys_pal.h"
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
echo "PASS [headers]: all 8 runtime headers (+ mblaze_sys_pal.h) compiled cleanly in forward & reverse orders"

echo "=== [3/5] Compiling runtime shims + ALL 29 unmodified real Blaze crates to strict C99 .o (jobs=${JOBS}) ==="

# Tiny monomorphization unit to exercise generic `blaze_queue::ArrayQueue<u64, StackBump>` live
# inside the same 29-crate ASan/UBSan executable alongside standalone `blaze_queue.o`.
cat > "${WORK_DIR}/queue_mono.rs" <<'EOF'
use blaze_own::AllocFailure;
use blaze_queue::ArrayQueue;
use core::alloc::{AllocError, Allocator, Layout};
use core::cell::Cell;
use core::ptr::NonNull;

#[derive(Clone, Copy)]
struct StackBump<'a> {
    buf: *mut u8,
    cap: usize,
    top: &'a Cell<usize>,
}

unsafe impl<'a> Allocator for StackBump<'a> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let align = layout.align();
        let size = layout.size();
        let cur = self.top.get();
        let aligned = (cur + align - 1usize) & !(align - 1usize);
        let end = aligned + size;
        if end > self.cap {
            return Err(AllocError);
        }
        self.top.set(end);
        let p = unsafe { self.buf.add(aligned) };
        let nn = unsafe { NonNull::new_unchecked(p) };
        Ok(NonNull::slice_from_raw_parts(nn, size))
    }
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let p = self.allocate(layout)?;
        let raw = p.as_ptr() as *mut u8;
        let mut i: usize = 0;
        while i < layout.size() {
            unsafe { *raw.add(i) = 0u8; }
            i += 1;
        }
        Ok(p)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

pub fn c3_array_queue_fifo_test() -> u64 {
    let mut backing = [0u8; 8192];
    let top = Cell::new(0usize);
    let zmem = StackBump { buf: backing.as_mut_ptr(), cap: 8192usize, top: &top };
    let q_res: Result<ArrayQueue<u64, StackBump>, AllocFailure> = ArrayQueue::try_new_in(4usize, zmem);
    let q = q_res.unwrap();
    if q.push(10u64).is_err() { return 0u64; }
    if q.push(20u64).is_err() { return 0u64; }
    if q.push(30u64).is_err() { return 0u64; }
    if q.push(40u64).is_err() { return 0u64; }
    if q.push(50u64).is_ok() { return 0u64; }
    if q.len() != 4usize { return 0u64; }
    let mut sum = 0u64;
    let v0 = q.pop().unwrap();
    let v1 = q.pop().unwrap();
    let v2 = q.pop().unwrap();
    let v3 = q.pop().unwrap();
    if v0 != 10u64 || v1 != 20u64 || v2 != 30u64 || v3 != 40u64 { return 0u64; }
    if q.pop().is_some() { return 0u64; }
    sum = v0 + v1 + v2 + v3;
    sum
}
EOF

PIDS=()
wait_slot() {
    while (( ${#PIDS[@]} >= JOBS )); do
        wait "${PIDS[0]}"
        PIDS=("${PIDS[@]:1}")
    done
}

spawn_cc() {
    wait_slot
    "${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "$1" -o "$2" &
    PIDS+=($!)
}

compile_crate() {
    local name="$1"
    local src="$2"
    shift 2
    local c_path="${WORK_DIR}/${name}.c"
    local o_path="${WORK_DIR}/${name}.o"
    wait_slot
    (
        "${MBLAZE_BIN}" --lib "$@" "${src}" -o "${c_path}"
        "${CC}" "${CFLAGS[@]}" -c "${c_path}" -o "${o_path}"
    ) &
    PIDS+=($!)
}

spawn_cc "${MBLAZE_DIR}/runtime/mblaze_std_shim.c" "${WORK_DIR}/mblaze_std_shim.o"
spawn_cc "${MBLAZE_DIR}/runtime/mblaze_sys_bridge.c" "${WORK_DIR}/mblaze_sys_bridge.o"

EXT_OWN=(
    --extern blaze_fixed=crates/blaze-fixed/src/lib.rs
    --extern blaze_int=crates/blaze-int/src/lib.rs
    --extern blaze_memchr=crates/blaze-memchr/src/lib.rs
)
EXT_OVER_OWN=(
    "${EXT_OWN[@]}"
    --extern blaze_own=crates/blaze-own/src/lib.rs
)

# Original 17 real crates (Waves E-G)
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

# Wave H-J 12 additional real crates (29/29 total!)
compile_crate blaze_own        crates/blaze-own/src/lib.rs "${EXT_OWN[@]}"
compile_crate blaze_hex        crates/blaze-hex/src/lib.rs "${EXT_OVER_OWN[@]}"
compile_crate blaze_base64     crates/blaze-base64/src/lib.rs "${EXT_OVER_OWN[@]}"
compile_crate blaze_zstd       crates/blaze-zstd/src/lib.rs "${EXT_OVER_OWN[@]}"
compile_crate blaze_deflate    crates/blaze-deflate/src/lib.rs "${EXT_OVER_OWN[@]}"
compile_crate blaze_glob       crates/blaze-glob/src/lib.rs "${EXT_OVER_OWN[@]}"
compile_crate blaze_radix      crates/blaze-radix/src/lib.rs
compile_crate blaze_paths      crates/blaze-paths/src/lib.rs
compile_crate blaze_spin       crates/blaze-spin/src/lib.rs --extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs
compile_crate blaze_data       crates/blaze-data/src/lib.rs "${EXT_OVER_OWN[@]}" --extern blaze_hex=crates/blaze-hex/src/lib.rs
compile_crate blaze_semver     crates/blaze-semver/src/lib.rs "${EXT_OVER_OWN[@]}" --extern blaze_hex=crates/blaze-hex/src/lib.rs --extern blaze_data=crates/blaze-data/src/lib.rs
compile_crate blaze_queue      crates/blaze-queue/src/lib.rs "${EXT_OVER_OWN[@]}" --extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs --extern blaze_spin=crates/blaze-spin/src/lib.rs
compile_crate queue_mono       "${WORK_DIR}/queue_mono.rs" "${EXT_OVER_OWN[@]}" --extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs --extern blaze_spin=crates/blaze-spin/src/lib.rs --extern blaze_queue=crates/blaze-queue/src/lib.rs

for pid in "${PIDS[@]}"; do
    wait "${pid}"
done

echo "PASS [compile]: 29/29 real Blaze crates + queue_mono + mblaze_std_shim + mblaze_sys_bridge compiled to strict C99 .o"

echo "=== [4/5] Direct unmodified 25/29-crate link check (ZERO renaming/scoping, ZERO --extern duplicates) ==="
cat > "${WORK_DIR}/direct25_main.c" <<'EOF'
#include "mblaze_core.h"
#include "mblaze_std_shim.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_simd.h"
int main(void) { return 0; }
EOF
"${CC}" "${CFLAGS[@]}" -c "${WORK_DIR}/direct25_main.c" -o "${WORK_DIR}/direct25_main.o"
"${CC}" "${CFLAGS[@]}" \
    "${WORK_DIR}/blaze_blake3.o" \
    "${WORK_DIR}/blaze_sha256.o" \
    "${WORK_DIR}/blaze_sfi_verify.o" \
    "${WORK_DIR}/blaze_unicode.o" \
    "${WORK_DIR}/blaze_memchr.o" \
    "${WORK_DIR}/blaze_leb128.o" \
    "${WORK_DIR}/blaze_bitflags.o" \
    "${WORK_DIR}/blaze_int.o" \
    "${WORK_DIR}/blaze_fixed.o" \
    "${WORK_DIR}/blaze_text_size.o" \
    "${WORK_DIR}/blaze_rng.o" \
    "${WORK_DIR}/blaze_sniff.o" \
    "${WORK_DIR}/edition.o" \
    "${WORK_DIR}/rustc_lexer.o" \
    "${WORK_DIR}/blaze_query.o" \
    "${WORK_DIR}/blaze_own.o" \
    "${WORK_DIR}/blaze_base64.o" \
    "${WORK_DIR}/blaze_zstd.o" \
    "${WORK_DIR}/blaze_deflate.o" \
    "${WORK_DIR}/blaze_glob.o" \
    "${WORK_DIR}/blaze_radix.o" \
    "${WORK_DIR}/blaze_paths.o" \
    "${WORK_DIR}/blaze_spin.o" \
    "${WORK_DIR}/blaze_data.o" \
    "${WORK_DIR}/blaze_queue.o" \
    "${WORK_DIR}/queue_mono.o" \
    "${WORK_DIR}/mblaze_std_shim.o" \
    "${WORK_DIR}/mblaze_sys_bridge.o" \
    "${WORK_DIR}/direct25_main.o" \
    -o "${WORK_DIR}/direct25_bin"
"${WORK_DIR}/direct25_bin"
echo "PASS [direct-25]: 25/29 unmodified crate .o files + runtime shims linked with ZERO scoping & ZERO --extern dups"

echo "=== [5/5] Full 29/29-crate + runtime live ASan/UBSan executable ==="
# Remaining emit_c99.c unprefixed top-level/type-method symbol collisions (9 symbols across 4 crates;
# ZERO --extern duplicates remain thanks to Wave I's `static inline` linkage fix!):
#   (1) blaze-sha1 vs blaze-sha256 : mb_fn_digest, mb_fn_hmac
#   (2) blaze-phf  vs blaze-blake3 : mb_fn_hash
#   (3) blaze-hex  vs blaze-leb128 : mb_fn_encode_u64, mb_fn_decode_u64
#       blaze-hex  vs blaze-base64 : DecodeError__fmt, OutputTooSmall__fmt
#   (4) blaze-semver vs rustc_lexer: Cursor__new, Cursor__number
"${CC}" "${CFLAGS[@]}" \
    -Dmb_fn_digest=blaze_sha1__mb_fn_digest \
    -Dmb_fn_hmac=blaze_sha1__mb_fn_hmac \
    -c "${WORK_DIR}/blaze_sha1.c" -o "${WORK_DIR}/blaze_sha1_scoped.o"

"${CC}" "${CFLAGS[@]}" \
    -Dmb_fn_hash=blaze_phf__mb_fn_hash \
    -c "${WORK_DIR}/blaze_phf.c" -o "${WORK_DIR}/blaze_phf_scoped.o"

"${CC}" "${CFLAGS[@]}" \
    -Dmb_fn_encode_u64=blaze_hex__mb_fn_encode_u64 \
    -Dmb_fn_decode_u64=blaze_hex__mb_fn_decode_u64 \
    -DDecodeError__fmt=blaze_hex__DecodeError__fmt \
    -DOutputTooSmall__fmt=blaze_hex__OutputTooSmall__fmt \
    -c "${WORK_DIR}/blaze_hex.c" -o "${WORK_DIR}/blaze_hex_scoped.o"

"${CC}" "${CFLAGS[@]}" \
    -DCursor__new=blaze_semver__Cursor__new \
    -DCursor__number=blaze_semver__Cursor__number \
    -c "${WORK_DIR}/blaze_semver.c" -o "${WORK_DIR}/blaze_semver_scoped.o"

LINK_OBJS=(
    "${WORK_DIR}/blaze_blake3.o"
    "${WORK_DIR}/blaze_sha256.o"
    "${WORK_DIR}/blaze_sha1_scoped.o"
    "${WORK_DIR}/blaze_sfi_verify.o"
    "${WORK_DIR}/blaze_unicode.o"
    "${WORK_DIR}/blaze_memchr.o"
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
    "${WORK_DIR}/blaze_query.o"
    "${WORK_DIR}/blaze_own.o"
    "${WORK_DIR}/blaze_hex_scoped.o"
    "${WORK_DIR}/blaze_base64.o"
    "${WORK_DIR}/blaze_zstd.o"
    "${WORK_DIR}/blaze_deflate.o"
    "${WORK_DIR}/blaze_glob.o"
    "${WORK_DIR}/blaze_radix.o"
    "${WORK_DIR}/blaze_paths.o"
    "${WORK_DIR}/blaze_spin.o"
    "${WORK_DIR}/blaze_data.o"
    "${WORK_DIR}/blaze_semver_scoped.o"
    "${WORK_DIR}/blaze_queue.o"
    "${WORK_DIR}/queue_mono.o"
    "${WORK_DIR}/mblaze_std_shim.o"
    "${WORK_DIR}/mblaze_sys_bridge.o"
)

TOTAL_SYMBOLS=0
for obj in "${LINK_OBJS[@]}"; do
    count="$(nm -g --defined-only "${obj}" | grep -cv '__asan' || true)"
    TOTAL_SYMBOLS=$((TOTAL_SYMBOLS + count))
done

"${CC}" "${CFLAGS[@]}" -Wstrict-prototypes -c "${SCRIPT_DIR}/link_real_crates_driver.c" -o "${WORK_DIR}/driver.o"
"${CC}" "${CFLAGS[@]}" "${LINK_OBJS[@]}" "${WORK_DIR}/driver.o" -o "${WORK_DIR}/all29_live_bin"

echo "LINKED: 29/29 real Blaze crates + queue_mono + 2 runtime shims (${TOTAL_SYMBOLS} resolved defined symbols, 0 duplicates, 0 unresolved)"
UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" "${WORK_DIR}/all29_live_bin"
