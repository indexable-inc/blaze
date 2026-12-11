/*
 * test_runtime_simd_core_ext.c — Strict ISO C99 + ASan/UBSan test suite for
 * extended SIMD, Cluster-9 core/std, 128-bit integer, atomic, intrinsic,
 * IEEE-754 float, and OS PAL runtime helpers in tools/mblaze/runtime/.
 *
 * Build & run (HW atomics and single-thread C99 atomics):
 *   clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *     -Wsign-conversion -Wshadow -Wstrict-prototypes \
 *     -fsanitize=address,undefined -I tools/mblaze/runtime \
 *     tools/mblaze/tests/test_runtime_simd_core_ext.c -o /tmp/t_ext && /tmp/t_ext
 */

/* Co-include every runtime header in one translation unit (mblaze_os_shim.h
 * first so Linux glibc receives _POSIX_C_SOURCE=200809L before libc headers). */
#include "mblaze_os_shim.h"
#include "mblaze_rt.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#include "mblaze_sys_pal.h"
#include "mblaze_sys_bridge.h"

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t g_checks = 0u;

#define CHECK(cond)                                                               \
    do {                                                                          \
        g_checks += 1u;                                                           \
        if (!(cond)) {                                                            \
            (void)fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            abort();                                                              \
        }                                                                         \
    } while (0)

static MbStr mk_str(const char *s) {
    return mb_str_from_cstr(s);
}

static bool str_eq_cstr(MbStr s, const char *lit) {
    size_t n = strlen(lit);
    if (s.len != n) {
        return false;
    }
    return n == 0u || memcmp(s.ptr, lit, n) == 0;
}

/* -------------------------------------------------------------------------
 * 1. Extended SIMD: lane widths, f32/f64, usize/isize, mixed-width, casts,
 *    widening, resize/extract, gather/scatter, masked load/store, masks,
 *    and blaze-columns bit-unpack oracle
 * ------------------------------------------------------------------------- */

static void test_simd_extended(void) {
    /* New narrow & wide lane counts + swizzle_dyn */
    {
        const uint8_t a4[4] = { 10u, 20u, 30u, 40u };
        const uint8_t idx4[4] = { 3u, 0u, 99u, 1u };
        MbSimd_u8_4 v4 = mb_simd_u8_4_from_array(a4);
        MbSimd_u8_4 sw = mb_simd_u8_4_swizzle_dyn(v4, mb_simd_u8_4_from_array(idx4));
        CHECK(sw.lanes[0] == 40u && sw.lanes[1] == 10u && sw.lanes[2] == 0u && sw.lanes[3] == 20u);

        const int8_t si4[4] = { -10, 20, -30, 40 };
        MbSimd_i8_4 sv4 = mb_simd_i8_4_from_array(si4);
        MbSimd_i8_4 ssw = mb_simd_i8_4_swizzle_dyn(sv4, mb_simd_u8_4_from_array(idx4));
        CHECK(ssw.lanes[0] == 40 && ssw.lanes[1] == -10 && ssw.lanes[2] == 0 && ssw.lanes[3] == 20);

        MbSimd_u8_2 v2 = mb_simd_u8_2_splat(7u);
        CHECK(mb_simd_u8_2_reduce_sum(v2) == 14u);

        const uint16_t u16a[4] = { 100u, 200u, 300u, 400u };
        MbSimd_u16_4 w4 = mb_simd_u16_4_from_array(u16a);
        CHECK(mb_simd_u16_4_reduce_sum(w4) == 1000u);

        MbSimd_u64_16 big = mb_simd_u64_16_splat(UINT64_C(3));
        CHECK(mb_simd_u64_16_reduce_sum(big) == UINT64_C(48));
    }

    /* Integer div, rem, clamp, abs_diff, unsigned_abs, reduce_product, reverse, bit ops */
    {
        const uint32_t ua[4] = { 20u, 100u, 7u, 99u };
        const uint32_t ub[4] = { 3u, 10u, 2u, 10u };
        MbSimd_u32_4 va = mb_simd_u32_4_from_array(ua);
        MbSimd_u32_4 vb = mb_simd_u32_4_from_array(ub);
        MbSimd_u32_4 q = mb_simd_u32_4_div(va, vb);
        MbSimd_u32_4 r = mb_simd_u32_4_rem(va, vb);
        CHECK(q.lanes[0] == 6u && q.lanes[1] == 10u && q.lanes[2] == 3u && q.lanes[3] == 9u);
        CHECK(r.lanes[0] == 2u && r.lanes[1] == 0u && r.lanes[2] == 1u && r.lanes[3] == 9u);

        MbSimd_u32_4 cl = mb_simd_u32_4_simd_clamp(
            va, mb_simd_u32_4_splat(10u), mb_simd_u32_4_splat(50u));
        CHECK(cl.lanes[0] == 20u && cl.lanes[1] == 50u && cl.lanes[2] == 10u && cl.lanes[3] == 50u);

        MbSimd_u32_4 ad = mb_simd_u32_4_abs_diff(va, vb);
        CHECK(ad.lanes[0] == 17u && ad.lanes[1] == 90u && ad.lanes[2] == 5u && ad.lanes[3] == 89u);

        const uint32_t pf[4] = { 2u, 3u, 5u, 7u };
        CHECK(mb_simd_u32_4_reduce_product(mb_simd_u32_4_from_array(pf)) == 210u);

        MbSimd_u32_4 rev = mb_simd_u32_4_reverse(va);
        CHECK(rev.lanes[0] == 99u && rev.lanes[3] == 20u);

        const int32_t sa[4] = { INT32_MIN, -15, 0, INT32_MAX };
        const int32_t sb[4] = { INT32_MAX, 5, -1, INT32_MIN };
        MbSimd_i32_4 sva = mb_simd_i32_4_from_array(sa);
        MbSimd_i32_4 svb = mb_simd_i32_4_from_array(sb);
        MbSimd_u32_4 sad = mb_simd_i32_4_abs_diff(sva, svb);
        CHECK(sad.lanes[0] == UINT32_MAX);
        CHECK(sad.lanes[1] == 20u);
        CHECK(sad.lanes[2] == 1u);
        CHECK(sad.lanes[3] == UINT32_MAX);

        MbSimd_u32_4 uabs = mb_simd_i32_4_unsigned_abs(sva);
        CHECK(uabs.lanes[0] == 0x80000000u && uabs.lanes[1] == 15u && uabs.lanes[2] == 0u);

        const uint32_t bv[4] = { 0u, 1u, 0x80000000u, 0x12345678u };
        MbSimd_u32_4 vbv = mb_simd_u32_4_from_array(bv);
        MbSimd_u32_4 lz = mb_simd_u32_4_leading_zeros(vbv);
        MbSimd_u32_4 tz = mb_simd_u32_4_trailing_zeros(vbv);
        MbSimd_u32_4 co = mb_simd_u32_4_count_ones(vbv);
        MbSimd_u32_4 swb = mb_simd_u32_4_swap_bytes(vbv);
        MbSimd_u32_4 rvb = mb_simd_u32_4_reverse_bits(vbv);
        CHECK(lz.lanes[0] == 32u && lz.lanes[1] == 31u && lz.lanes[2] == 0u);
        CHECK(tz.lanes[0] == 32u && tz.lanes[1] == 0u && tz.lanes[2] == 31u);
        CHECK(co.lanes[0] == 0u && co.lanes[1] == 1u && co.lanes[2] == 1u);
        CHECK(swb.lanes[3] == 0x78563412u);
        CHECK(rvb.lanes[1] == 0x80000000u && rvb.lanes[2] == 1u);
    }

    /* Masked load/store & gather/scatter */
    {
        uint16_t mem[4] = { 10u, 20u, 30u, 40u };
        const size_t idxs[4] = { 3u, 99u, 0u, 2u };
        MbMask_i16_4 m = mb_mask_i16_4_from_bitmask(UINT64_C(0xD)); /* lanes 0,2,3 */
        MbSimd_u16_4 def = mb_simd_u16_4_splat(777u);
        MbSimd_u16_4 g = mb_simd_u16_4_gather_select(mem, 4u, m, idxs, def);
        CHECK(g.lanes[0] == 40u && g.lanes[1] == 777u && g.lanes[2] == 10u && g.lanes[3] == 30u);

        MbSimd_u16_4 g2 = mb_simd_u16_4_gather_or_default(mem, 4u, idxs);
        CHECK(g2.lanes[0] == 40u && g2.lanes[1] == 0u && g2.lanes[2] == 10u && g2.lanes[3] == 30u);

        MbSimd_u16_4 ld = mb_simd_u16_4_load_select(mem, 2u, m, def);
        CHECK(ld.lanes[0] == 10u && ld.lanes[1] == 777u && ld.lanes[2] == 777u && ld.lanes[3] == 777u);

        MbSimd_u16_4 ld_null = mb_simd_u16_4_load_select(NULL, 0u, m, def);
        CHECK(ld_null.lanes[0] == 777u);

        mb_simd_u16_4_store_select(mb_simd_u16_4_splat(555u), mem, 4u, m);
        CHECK(mem[0] == 555u && mem[1] == 20u && mem[2] == 555u && mem[3] == 555u);
    }

    /* Mask extensions & Mask::cast */
    {
        MbMask_i8_8 m1 = mb_mask_i8_8_from_bitmask(UINT64_C(0xA5));
        MbMask_i8_8 m2 = mb_mask_i8_8_from_bitmask(UINT64_C(0x5A));
        CHECK(mb_mask_i8_8_ne(m1, m2));
        CHECK(mb_mask_i8_8_count_ones(m1) == 4u);
        MbMask_i32_8 mc = mb_mask_cast_i8_i32_8(m1);
        CHECK(mb_mask_i32_8_to_bitmask(mc) == UINT64_C(0xA5));
        MbMask_i8_8 mrev = mb_mask_i8_8_reverse(m1);
        CHECK(mb_mask_i8_8_to_bitmask(mrev) == UINT64_C(0xA5)); /* 10100101 reversed = 10100101 */
        MbSimd_i8_8 as_int = mb_mask_i8_8_to_int(m1);
        CHECK(mb_mask_i8_8_eq(mb_mask_i8_8_from_int(as_int), m1));
        MbMask_i8_8 sel = mb_mask_i8_8_select_mask(m1, m1, m2);
        CHECK(mb_mask_i8_8_all(sel));
    }

    /* Mixed-width shifts, widening arithmetic, resize/extract, complete cast matrix, signed ToBytes */
    {
        const uint64_t u64a[4] = { UINT64_C(1), UINT64_C(0x100), UINT64_C(0xFF00), UINT64_C(0x8000000000000000) };
        const uint32_t sh[4] = { 4u, 8u, 8u, 63u };
        MbSimd_u64_4 sl = mb_simd_u64_4_shl_u32(mb_simd_u64_4_from_array(u64a), mb_simd_u32_4_from_array(sh));
        MbSimd_u64_4 sr = mb_simd_u64_4_shr_u32(mb_simd_u64_4_from_array(u64a), mb_simd_u32_4_from_array(sh));
        CHECK(sl.lanes[0] == UINT64_C(16) && sl.lanes[1] == UINT64_C(0x10000));
        CHECK(sr.lanes[2] == UINT64_C(0xFF) && sr.lanes[3] == UINT64_C(1));

        const uint8_t wa[8] = { 200u, 250u, 10u, 20u, 30u, 40u, 50u, 255u };
        const uint8_t wb[8] = { 100u, 10u, 5u, 20u, 10u, 5u, 10u, 255u };
        MbSimd_u16_8 sumw = mb_simd_u8_8_add_widen(mb_simd_u8_8_from_array(wa), mb_simd_u8_8_from_array(wb));
        MbSimd_u16_8 mulw = mb_simd_u8_8_mul_widen(mb_simd_u8_8_from_array(wa), mb_simd_u8_8_from_array(wb));
        CHECK(sumw.lanes[0] == 300u && sumw.lanes[7] == 510u);
        CHECK(mulw.lanes[0] == 20000u && mulw.lanes[7] == 65025u);

        MbSimd_u32_4 r4 = mb_simd_u32_2_resize_4(mb_simd_u32_2_splat(9u), 42u);
        CHECK(r4.lanes[0] == 9u && r4.lanes[1] == 9u && r4.lanes[2] == 42u && r4.lanes[3] == 42u);
        MbSimd_u32_2 ex = mb_simd_u32_4_extract_2(r4, 1u);
        CHECK(ex.lanes[0] == 9u && ex.lanes[1] == 42u);

        MbSimd_i64_8 ci = mb_simd_cast_u8_i64_8(mb_simd_u8_8_from_array(wa));
        CHECK(ci.lanes[0] == 200 && ci.lanes[7] == 255);
        MbSimd_u32_16 cu = mb_simd_cast_i8_u32_16(mb_simd_i8_16_splat(-1));
        CHECK(cu.lanes[0] == UINT32_MAX && cu.lanes[15] == UINT32_MAX);

        const int32_t s32[4] = { -1, 0x01020304, INT32_MIN, 42 };
        MbSimd_i32_4 s32v = mb_simd_i32_4_from_array(s32);
        MbSimd_u8_16 le = mb_simd_i32_4_to_le_bytes(s32v);
        MbSimd_i32_4 rt_le = mb_simd_i32_4_from_le_bytes(le);
        CHECK(mb_simd_i32_4_eq(s32v, rt_le));
        MbSimd_u8_16 be = mb_simd_i32_4_to_be_bytes(s32v);
        CHECK(mb_simd_i32_4_eq(s32v, mb_simd_i32_4_from_be_bytes(be)));
    }

    /* Floating-point SIMD + saturating float->int casts + pointer-sized SIMD */
    {
        float nan32 = mb_f32_from_bits(0x7FC00000u);
        float inf32 = mb_f32_from_bits(0x7F800000u);
        const float fa[4] = { -3.5f, 0.0f, nan32, inf32 };
        const float fb[4] = { 2.0f, -0.0f, 5.0f, -10.0f };
        MbSimd_f32_4 vfa = mb_simd_f32_4_from_array(fa);
        MbSimd_f32_4 vfb = mb_simd_f32_4_from_array(fb);
        MbSimd_f32_4 fmin = mb_simd_f32_4_simd_min(vfa, vfb);
        MbSimd_f32_4 fmax = mb_simd_f32_4_simd_max(vfa, vfb);
        CHECK(fmin.lanes[0] == -3.5f);
        CHECK(mb_f32_is_sign_negative(fmin.lanes[1])); /* min(+0, -0) == -0 */
        CHECK(fmin.lanes[2] == 5.0f);                  /* min(NaN, 5) == 5 */
        CHECK(fmax.lanes[2] == 5.0f);                  /* max(NaN, 5) == 5 */
        CHECK(mb_mask_i32_4_to_bitmask(mb_simd_f32_4_is_nan(vfa)) == UINT64_C(4));
        CHECK(mb_mask_i32_4_to_bitmask(mb_simd_f32_4_is_finite(vfa)) == UINT64_C(3));
        CHECK(mb_mask_i32_4_to_bitmask(mb_simd_f32_4_is_sign_negative(vfa)) == UINT64_C(1));

        MbSimd_u32_4 sat_u = mb_simd_cast_f32_u32_4(vfa);
        CHECK(sat_u.lanes[0] == 0u && sat_u.lanes[1] == 0u && sat_u.lanes[2] == 0u && sat_u.lanes[3] == UINT32_MAX);
        MbSimd_i32_4 sat_i = mb_simd_cast_f32_i32_4(vfa);
        CHECK(sat_i.lanes[0] == -3 && sat_i.lanes[2] == 0 && sat_i.lanes[3] == INT32_MAX);

        MbSimd_f64_4 fd = mb_simd_cast_f32_f64_4(mb_simd_f32_4_splat(1.5f));
        CHECK(mb_simd_f64_4_reduce_sum(fd) == 6.0);
        CHECK(mb_simd_f64_4_reduce_product(fd) == 5.0625);

        MbSimd_usize_4 uz = mb_simd_usize_4_splat(10u);
        MbSimd_usize_4 uz2 = mb_simd_usize_4_add(uz, mb_simd_usize_4_splat(5u));
        CHECK(uz2.lanes[0] == 15u && uz2.lanes[3] == 15u);
    }

    /* End-to-end blaze-columns bit-unpack pattern (w = 11 bits, 4 lanes in u32x4 -> u64x4) */
    {
        uint64_t expected[4] = { 0x5A5u, 0x3FFu, 0x001u, 0x7FEu };
        uint8_t packed[16];
        memset(packed, 0, sizeof(packed));
        {
            uint64_t acc = 0u;
            unsigned int bit = 0u;
            size_t j;
            for (j = 0u; j < 4u; ++j) {
                acc |= (expected[j] << bit);
                bit += 11u;
            }
            for (j = 0u; j < 8u; ++j) {
                packed[j] = (uint8_t)((acc >> (j * 8u)) & UINT64_C(0xFF));
            }
        }
        /* Shuffle byte offsets for 4 values of width 11 bits:
         * bit offsets: 0 (byte 0, sh 0), 11 (byte 1, sh 3), 22 (byte 2, sh 6), 33 (byte 4, sh 1) */
        {
            const uint8_t shuf[16] = {
                0u, 1u, 2u, 3u,
                1u, 2u, 3u, 4u,
                2u, 3u, 4u, 5u,
                4u, 5u, 6u, 7u
            };
            const uint32_t shifts[4] = { 0u, 3u, 6u, 1u };
            MbSimd_u8_16 raw = mb_simd_u8_16_from_array(packed);
            MbSimd_u8_16 shuffled = mb_simd_u8_16_swizzle_dyn(raw, mb_simd_u8_16_from_array(shuf));
            MbSimd_u32_4 lanes = mb_simd_u32_4_from_le_bytes(shuffled);
            MbSimd_u32_4 masked = mb_simd_u32_4_and(
                mb_simd_u32_4_shr(lanes, mb_simd_u32_4_from_array(shifts)),
                mb_simd_u32_4_splat(0x7FFu));
            MbSimd_u64_4 widened = mb_simd_cast_u32_u64_4(masked);
            uint64_t got[4] = { 0u, 0u, 0u, 0u };
            mb_simd_u64_4_copy_to_slice(widened, got, 4u);
            CHECK(got[0] == expected[0] && got[1] == expected[1] &&
                  got[2] == expected[2] && got[3] == expected[3]);
        }
    }
}

/* -------------------------------------------------------------------------
 * 2. Cluster-9 Core Helpers, 128-bit arithmetic, MbSimdMask, AtomicIsize UB
 * ------------------------------------------------------------------------- */

static int g_once_inits = 0;
static int g_once_slot = 1234;
static void *test_once_init_cb(void *ctx) {
    int *p = (int *)ctx;
    g_once_inits += 1;
    return p;
}

static bool test_once_try_cb(void *ctx, void **out_val) {
    int *flag = (int *)ctx;
    if (*flag == 0) {
        *flag = 1;
        return false;
    }
    *out_val = &g_once_slot;
    return true;
}

static int g_lk_inits = 0;
static int g_lk_drops = 0;
static int g_lk_val = 42;
static void *test_lk_init(void *ctx) {
    (void)ctx;
    g_lk_inits += 1;
    return &g_lk_val;
}
static void test_lk_drop(void *val) {
    CHECK(val == &g_lk_val);
    g_lk_drops += 1;
}
static void test_lk_use(void *val, void *cb_ctx) {
    int *acc = (int *)cb_ctx;
    *acc += *(int *)val;
}
static void *test_opt_fallback(void *ctx) {
    return ctx;
}

static void test_core_cluster9_and_128(void) {
    /* SplitAsciiWhitespace */
    {
        MbSplitAsciiWhitespace it = mb_str_split_ascii_whitespace_str(
            mk_str(" \t\r\nhello\x0c  world \n rust\t"));
        MbStr tok;
        CHECK(mb_str_split_ascii_whitespace_next(&it, &tok) && str_eq_cstr(tok, "hello"));
        CHECK(mb_str_split_ascii_whitespace_next_back(&it, &tok) && str_eq_cstr(tok, "rust"));
        CHECK(str_eq_cstr(mb_str_split_ascii_whitespace_as_str(&it), "  world \n"));
        CHECK(mb_str_split_ascii_whitespace_next(&it, &tok) && str_eq_cstr(tok, "world"));
        CHECK(!mb_str_split_ascii_whitespace_next(&it, &tok));
        CHECK(!mb_str_split_ascii_whitespace_next_back(&it, &tok));
    }

    /* Split (string-slice pattern, including empty pattern over UTF-8) */
    {
        MbStrSplitStrIter it = mb_str_split_str_iter(mk_str("a::b::"), mk_str("::"));
        MbStr tok;
        CHECK(mb_str_split_str_iter_next(&it, &tok) && str_eq_cstr(tok, "a"));
        CHECK(mb_str_split_str_iter_next(&it, &tok) && str_eq_cstr(tok, "b"));
        CHECK(mb_str_split_str_iter_next(&it, &tok) && str_eq_cstr(tok, ""));
        CHECK(!mb_str_split_str_iter_next(&it, &tok));

        MbStrSplitStrIter it_empty = mb_str_split_str_iter(mk_str("a\xC3\xA9"), mk_str(""));
        CHECK(mb_str_split_str_iter_next(&it_empty, &tok) && str_eq_cstr(tok, ""));
        CHECK(mb_str_split_str_iter_next(&it_empty, &tok) && str_eq_cstr(tok, "a"));
        CHECK(mb_str_split_str_iter_next(&it_empty, &tok) && str_eq_cstr(tok, "\xC3\xA9"));
        CHECK(mb_str_split_str_iter_next(&it_empty, &tok) && str_eq_cstr(tok, ""));
        CHECK(!mb_str_split_str_iter_next(&it_empty, &tok));
    }

    /* OnceCell */
    {
        int other = 99;
        MbOnceCell c = MbOnceCell__new();
        CHECK(!mb_once_cell_is_init(&c));
        CHECK(MbOnceCell__get(&c) == NULL);
        CHECK(MbOnceCell__set(&c, &g_once_slot));
        CHECK(!MbOnceCell__set(&c, &other));
        CHECK(MbOnceCell__get(&c) == &g_once_slot);
        CHECK(MbOnceCell__take(&c) == &g_once_slot);
        CHECK(MbOnceCell__get(&c) == NULL);

        g_once_inits = 0;
        CHECK(mb_once_cell_get_or_init(&c, test_once_init_cb, &g_once_slot) == &g_once_slot);
        CHECK(mb_once_cell_get_or_init(&c, test_once_init_cb, &other) == &g_once_slot);
        CHECK(g_once_inits == 1);
        CHECK(MbOnceCell__into_inner(c) == &g_once_slot);

        MbOnceCell c2 = MbOnceCell__new();
        int step = 0;
        void *got = NULL;
        CHECK(!mb_once_cell_get_or_try_init(&c2, test_once_try_cb, &step, &got));
        CHECK(mb_once_cell_get_or_try_init(&c2, test_once_try_cb, &step, &got));
        CHECK(got == &g_once_slot);
    }

    /* Ipv4Addr */
    {
        MbIpv4Addr ip;
        uint8_t octs[4];
        CHECK(MbIpv4Addr__parse(mk_str("127.0.0.1"), &ip));
        CHECK(MbIpv4Addr__is_loopback(ip));
        CHECK(MbIpv4Addr__eq(ip, MbIpv4Addr__localhost()));
        CHECK(MbIpv4Addr__to_bits(ip) == 0x7F000001u);
        MbIpv4Addr__octets(ip, octs);
        CHECK(octs[0] == 127u && octs[3] == 1u);

        CHECK(MbIpv4Addr__parse(mk_str("192.168.1.42"), &ip));
        CHECK(MbIpv4Addr__is_private(ip));
        CHECK(MbIpv4Addr__cmp(MbIpv4Addr__localhost(), ip) == MB_ORD_LESS);

        CHECK(MbIpv4Addr__is_unspecified(MbIpv4Addr__unspecified()));
        CHECK(MbIpv4Addr__is_broadcast(MbIpv4Addr__broadcast()));
        CHECK(MbIpv4Addr__is_link_local(MbIpv4Addr__new(169u, 254u, 1u, 1u)));
        CHECK(MbIpv4Addr__is_multicast(MbIpv4Addr__new(224u, 0u, 0u, 1u)));
        CHECK(MbIpv4Addr__is_documentation(MbIpv4Addr__new(203u, 0u, 113u, 5u)));

        CHECK(!MbIpv4Addr__parse(mk_str("01.2.3.4"), &ip));
        CHECK(!MbIpv4Addr__parse(mk_str("256.0.0.1"), &ip));
        CHECK(!MbIpv4Addr__parse(mk_str("1.2.3"), &ip));
        CHECK(!MbIpv4Addr__parse(mk_str("1.2.3.4.5"), &ip));
        CHECK(!MbIpv4Addr__parse(mk_str(" 1.2.3.4"), &ip));
    }

    /* LocalKey::try_with */
    {
        MbLocalKey lk = mb_local_key_new(test_lk_init, test_lk_drop, NULL);
        int sum = 0;
        g_lk_inits = 0;
        g_lk_drops = 0;
        CHECK(MbLocalKey__try_with(&lk, test_lk_use, &sum));
        CHECK(MbLocalKey__try_with(&lk, test_lk_use, &sum));
        CHECK(g_lk_inits == 1 && sum == 84);
        mb_local_key_destroy(&lk);
        CHECK(g_lk_drops == 1);
        CHECK(!MbLocalKey__try_with(&lk, test_lk_use, &sum));
        mb_local_key_destroy(&lk);
        CHECK(g_lk_drops == 1);
    }

    /* Location::caller, NonNull::without_provenance, char::to_digit, Option, slice::try_into */
    {
        const MbLocation *loc = MbLocation__caller();
        CHECK(loc != NULL && MbLocation__file(loc).len > 0u && MbLocation__file_slice(loc).len > 0u);
        MbLocation custom = mb_location_caller("foo.rs", 12u, 4u);
        CHECK(MbLocation__line(&custom) == 12u && MbLocation__column(&custom) == 4u);
        CHECK(str_eq_cstr(MbLocation__file(&custom), "foo.rs"));

        void *nn = MbNonNull__without_provenance(4096u);
        CHECK((uintptr_t)nn == (uintptr_t)4096u);
        CHECK((uintptr_t)mb_nonnull_dangling(16u) == (uintptr_t)16u);
        CHECK(mb_nonnull_new(NULL) == NULL);

        uint32_t d = 0u;
        CHECK(mb_char_to_digit((uint32_t)'f', 16u, &d) && d == 15u);
        CHECK(mb_char_to_digit((uint32_t)'Z', 36u, &d) && d == 35u);
        CHECK(!mb_char_to_digit((uint32_t)'2', 2u, &d));
        CHECK(mb_char_to_digit_opt((uint32_t)'9', 10u).is_some);
        CHECK(!mb_char_to_digit_opt((uint32_t)'a', 10u).is_some);

        int x = 7;
        int fb = 9;
        CHECK(mb_opt_as_deref_ptr(true, &x) == &x);
        CHECK(mb_opt_as_deref_ptr(false, &x) == NULL);
        CHECK(mb_opt_unwrap_or_else_ptr(false, NULL, test_opt_fallback, &fb) == &fb);
        CHECK(mb_opt_unwrap_or_else_ptr(true, &x, test_opt_fallback, &fb) == &x);

        const uint32_t src[3] = { 1u, 2u, 3u };
        uint32_t dst[3] = { 0u, 0u, 0u };
        CHECK(mb_slice_try_into(src, 3u, 3u, sizeof(uint32_t), dst));
        CHECK(dst[0] == 1u && dst[2] == 3u);
        CHECK(!mb_slice_try_into(src, 3u, 4u, sizeof(uint32_t), dst));
        CHECK(mb_slice_try_into(NULL, 0u, 0u, sizeof(uint32_t), NULL));
    }

    /* 128-bit arithmetic */
    {
        MbU128 big = { UINT64_C(0x1122334455667788), UINT64_C(0x0102030405060708) };
        MbU128 ten = mb_u128_from_u64(UINT64_C(10));
        MbU128 q = mb_u128_div(big, ten);
        MbU128 r = mb_u128_rem(big, ten);
        MbU128 recon = mb_u128_add(mb_u128_mul(q, ten), r);
        CHECK(mb_u128_cmp(recon, big) == 0);
        CHECK(mb_u128_cmp(mb_u128_div_ceil(mb_u128_from_u64(11u), mb_u128_from_u64(5u)), mb_u128_from_u64(3u)) == 0);
        CHECK(!mb_u128_checked_div(big, mb_u128_from_u64(0u), &q));
        CHECK(mb_u128_cmp(mb_u128_saturating_add(mb_u128_max(), mb_u128_from_u64(1u)), mb_u128_max()) == 0);
        CHECK(mb_u128_cmp(mb_u128_saturating_sub(mb_u128_from_u64(1u), mb_u128_from_u64(5u)), mb_u128_from_u64(0u)) == 0);
        CHECK(mb_u128_cmp(mb_u128_saturating_mul(mb_u128_max(), mb_u128_from_u64(2u)), mb_u128_max()) == 0);

        uint8_t le16[16];
        uint8_t be16[16];
        mb_u128_to_le_bytes(big, le16);
        CHECK(mb_u128_cmp(mb_u128_from_le_bytes(le16), big) == 0);
        mb_u128_to_be_bytes(big, be16);
        CHECK(mb_u128_cmp(mb_u128_from_be_bytes(be16), big) == 0);
        CHECK(mb_u128_cmp(mb_u128_swap_bytes(mb_u128_swap_bytes(big)), big) == 0);
        CHECK(mb_u128_cmp(mb_u128_rotate_right(mb_u128_rotate_left(big, 37u), 37u), big) == 0);
        CHECK(mb_u128_is_power_of_two(mb_u128_shl(mb_u128_from_u64(1u), 80u)));
        CHECK(mb_u128_leading_zeros(mb_u128_shl(mb_u128_from_u64(1u), 80u)) == 47u);
        CHECK(mb_u128_trailing_zeros(mb_u128_shl(mb_u128_from_u64(1u), 80u)) == 80u);

        MbI128 neg = mb_i128_from_i64(-100);
        MbI128 div7 = mb_i128_div(neg, mb_i128_from_i64(7));
        MbI128 rem7 = mb_i128_rem(neg, mb_i128_from_i64(7));
        CHECK(mb_i128_to_i64(div7) == -14 && mb_i128_to_i64(rem7) == -2);
        MbI128 dummy;
        CHECK(!mb_i128_checked_div(mb_i128_min(), mb_i128_from_i64(-1), &dummy));
        CHECK(mb_i128_to_i64(mb_i128_shr(mb_i128_from_i64(-16), 2u)) == -4);
        CHECK(!mb_i128_checked_abs(mb_i128_min(), &dummy));
    }

    /* MbSimdMask + MbAtomicIsize wrapping (zero signed overflow UB) */
    {
        MbSimdMask m = MbSimdMask__from_bitmask(UINT64_C(0x14));
        size_t first = 0u;
        CHECK(MbSimdMask__any(m) && !MbSimdMask__all(m));
        CHECK(MbSimdMask__first_set(m, &first) && first == 2u);
        CHECK(MbSimdMask__test(m, 2u) && !MbSimdMask__test(m, 0u));
        MbSimdMask__set(&m, 0u, true);
        CHECK(MbSimdMask__to_bitmask(m) == UINT64_C(0x15));

        MbAtomicIsize ai = MbAtomicIsize__new(PTRDIFF_MAX);
        ptrdiff_t old = MbAtomicIsize__fetch_add(&ai, 1);
        CHECK(old == PTRDIFF_MAX && MbAtomicIsize__load(&ai) == PTRDIFF_MIN);
        old = MbAtomicIsize__fetch_sub(&ai, 1);
        CHECK(old == PTRDIFF_MIN && MbAtomicIsize__load(&ai) == PTRDIFF_MAX);
    }
}

/* -------------------------------------------------------------------------
 * 3. Extended Atomics: I8, I16, Isize, as_ptr, from_ptr, fetch_nand, ptr byte ops
 * ------------------------------------------------------------------------- */

static void test_atomics_extended(void) {
    MbAtomicI8 a8 = MbAtomicI8__new(INT8_MAX);
    CHECK(MbAtomicI8__fetch_add(&a8, 1, MB_ORD_SEQCST) == INT8_MAX);
    CHECK(MbAtomicI8__load(&a8, MB_ORD_ACQUIRE) == INT8_MIN);
    CHECK(MbAtomicI8__fetch_sub(&a8, 1, MB_ORD_RELEASE) == INT8_MIN);
    CHECK(MbAtomicI8__load(&a8, MB_ORD_RELAXED) == INT8_MAX);
    CHECK(MbAtomicI8__fetch_min(&a8, -5, MB_ORD_SEQCST) == INT8_MAX);
    CHECK(MbAtomicI8__fetch_max(&a8, 10, MB_ORD_SEQCST) == -5);
    CHECK(MbAtomicI8__as_ptr(&a8) == &a8.val);
    CHECK(MbAtomicI8__from_ptr(&a8.val) == &a8);

    MbAtomicI16 a16 = MbAtomicI16__new(INT16_MAX);
    CHECK(MbAtomicI16__fetch_add(&a16, 1, MB_ORD_SEQCST) == INT16_MAX);
    CHECK(MbAtomicI16__load(&a16, MB_ORD_SEQCST) == INT16_MIN);
    CHECK(MbAtomicI16__fetch_nand(&a16, -1, MB_ORD_SEQCST) == INT16_MIN);
    CHECK(MbAtomicI16__load(&a16, MB_ORD_SEQCST) == INT16_MAX);

    MbAtomicIsize ais = mb_atomic_isize_new(PTRDIFF_MAX);
    CHECK(mb_atomic_isize_fetch_add(&ais, 1, MB_ORD_SEQCST) == PTRDIFF_MAX);
    CHECK(mb_atomic_isize_load(&ais, MB_ORD_SEQCST) == PTRDIFF_MIN);
    MbAtomicCasIsize cas = MbAtomicIsize__compare_exchange(
        &ais, PTRDIFF_MIN, 123, MB_ORD_ACQREL, MB_ORD_ACQUIRE);
    CHECK(cas.ok && cas.value == PTRDIFF_MIN && mb_atomic_isize_load(&ais, MB_ORD_RELAXED) == 123);

    uint8_t buf[32];
    MbAtomicPtr ap = MbAtomicPtr__new(&buf[8]);
    void *prev = MbAtomicPtr__fetch_byte_add(&ap, 4u, MB_ORD_SEQCST);
    CHECK(prev == &buf[8] && MbAtomicPtr__load(&ap, MB_ORD_SEQCST) == &buf[12]);
    prev = MbAtomicPtr__fetch_byte_sub(&ap, 6u, MB_ORD_SEQCST);
    CHECK(prev == &buf[12] && MbAtomicPtr__load(&ap, MB_ORD_SEQCST) == &buf[6]);
}

/* -------------------------------------------------------------------------
 * 4. Extended Intrinsics: hint, integer bit/math/euclid, IEEE-754 f32/f64
 * ------------------------------------------------------------------------- */

static void test_intrinsics_extended(void) {
    uint64_t dummy = 42u;
    mb_prefetch_read(&dummy, 3u);
    mb_prefetch_write(&dummy, 1u);
    mb_spin_loop();
    mb_cold_path();

    CHECK(mb_abs_diff_i8(INT8_MIN, INT8_MAX) == UINT8_MAX);
    CHECK(mb_abs_diff_i64(INT64_MIN, INT64_MAX) == UINT64_MAX);
    CHECK(mb_ord_cmp_u64(1u, 2u) == -1 && mb_ord_cmp_u64(2u, 2u) == 0 && mb_ord_cmp_u64(3u, 2u) == 1);
    CHECK(mb_clamp_i32(-50, -10, 10) == -10 && mb_clamp_i32(50, -10, 10) == 10);

    CHECK(mb_is_multiple_of_u32(0u, 0u));
    CHECK(!mb_is_multiple_of_u32(5u, 0u));
    CHECK(mb_next_multiple_of_u32(13u, 8u) == 16u);
    CHECK(!mb_checked_next_multiple_of_u8(250u, 16u).is_some);

    CHECK(mb_leading_ones_u8(0xF0u) == 4u && mb_trailing_ones_u8(0x07u) == 3u);
    CHECK(mb_count_zeros_u16(0x00FFu) == 8u);
    CHECK(mb_reverse_bits_u8(0xB4u) == 0x2Du);
    CHECK(mb_ilog2_u64(UINT64_C(1) << 40u) == 40u);
    CHECK(!mb_checked_ilog2_u32(0u).is_some);
    CHECK(mb_midpoint_u64(UINT64_MAX, UINT64_MAX) == UINT64_MAX);
    CHECK(mb_midpoint_i64(INT64_MIN, INT64_MAX) == 0);
    CHECK(mb_midpoint_i64(-7, 0) == -3);
    CHECK(mb_midpoint_i64(INT64_MIN, INT64_MIN) == INT64_MIN);

    {
        MbWideU64 w = mb_widening_mul_u64(UINT64_MAX, UINT64_MAX);
        CHECK(w.lo == UINT64_C(1) && w.hi == (UINT64_MAX - UINT64_C(1)));
        MbCarryU64 ca = mb_carrying_add_u64(UINT64_MAX, UINT64_C(0), true);
        CHECK(ca.val == UINT64_C(0) && ca.carry);
        MbCarryU64 bs = mb_borrowing_sub_u64(UINT64_C(0), UINT64_C(0), true);
        CHECK(bs.val == UINT64_MAX && bs.carry);
    }

    CHECK(mb_div_euclid_i32(-7, 4) == -2 && mb_rem_euclid_i32(-7, 4) == 1);
    CHECK(mb_div_euclid_i32(-7, -4) == 2 && mb_rem_euclid_i32(-7, -4) == 1);
    CHECK(!mb_checked_div_euclid_i32(INT32_MIN, -1).is_some);
    CHECK(mb_saturating_neg_i32(INT32_MIN) == INT32_MAX);
    CHECK(mb_saturating_abs_i32(INT32_MIN) == INT32_MAX);
    CHECK(mb_overflowing_shl_u32(1u, 32u).overflowed && mb_overflowing_shl_u32(1u, 32u).val == 1u);

    /* IEEE-754 pure bitwise f32/f64 helpers */
    {
        float neg_nan = mb_f32_from_bits(0xFFC00000u);
        float neg_inf = mb_f32_from_bits(0xFF800000u);
        float neg_zero = mb_f32_from_bits(0x80000000u);
        float pos_zero = mb_f32_from_bits(0x00000000u);
        float subnorm = mb_f32_from_bits(0x00000001u);
        float pos_inf = mb_f32_from_bits(0x7F800000u);
        float pos_nan = mb_f32_from_bits(0x7FC00000u);
        CHECK(mb_f32_is_nan(pos_nan) && mb_f32_is_infinite(pos_inf) && mb_f32_is_finite(1.0f));
        CHECK(mb_f32_is_subnormal(subnorm) && mb_f32_is_normal(1.0f));
        CHECK(mb_f32_is_sign_negative(neg_zero) && mb_f32_is_sign_positive(pos_zero));
        CHECK(mb_f32_to_bits(mb_f32_abs(neg_zero)) == 0u);
        CHECK(mb_f32_to_bits(mb_f32_copysign(1.0f, neg_zero)) == mb_f32_to_bits(-1.0f));
        CHECK(mb_f32_total_cmp(neg_nan, neg_inf) == -1);
        CHECK(mb_f32_total_cmp(neg_inf, -1.0f) == -1);
        CHECK(mb_f32_total_cmp(-1.0f, neg_zero) == -1);
        CHECK(mb_f32_total_cmp(neg_zero, pos_zero) == -1);
        CHECK(mb_f32_total_cmp(pos_zero, 1.0f) == -1);
        CHECK(mb_f32_total_cmp(1.0f, pos_inf) == -1);
        CHECK(mb_f32_total_cmp(pos_inf, pos_nan) == -1);

        uint8_t fb4[4];
        mb_f32_to_le_bytes(-12.5f, fb4);
        CHECK(mb_f32_to_bits(mb_f32_from_le_bytes(fb4)) == mb_f32_to_bits(-12.5f));
        mb_f32_to_be_bytes(-12.5f, fb4);
        CHECK(mb_f32_to_bits(mb_f32_from_be_bytes(fb4)) == mb_f32_to_bits(-12.5f));

        double d = -3.25;
        uint8_t db8[8];
        mb_f64_to_le_bytes(d, db8);
        CHECK(mb_f64_to_bits(mb_f64_from_le_bytes(db8)) == mb_f64_to_bits(d));
        CHECK(mb_f64_total_cmp(mb_f64_from_bits(UINT64_C(0x8000000000000000)), 0.0) == -1);
    }
}

/* -------------------------------------------------------------------------
 * 5. OS PAL extensions (strict ISO C99)
 * ------------------------------------------------------------------------- */

static void test_sys_pal_extended(void) {
    size_t ps = mb_sys_page_size();
    int32_t err = 0;
    uint8_t *p = mb_sys_mmap_at(NULL, ps, 3u, 3u, -1, 0, &err);
    CHECK(ps >= 4096u && (ps & (ps - 1u)) == 0u);
    CHECK(p != NULL && err == 0);
    p[0] = 0xABu;
    CHECK(p[0] == 0xABu);
    CHECK(mb_sys_madvise(p, ps, 0u) == 0);
    CHECK(mb_sys_mprotect(p, ps, 1u) == 0);
    CHECK(p[0] == 0xABu);
    CHECK(mb_sys_munmap(p, ps) == 0);

    {
        int64_t sec = -1;
        int64_t nsec = -1;
        uint64_t t1;
        uint64_t t2;
        CHECK(mb_sys_clock_gettime(0u, &sec, &nsec) == 0);
        t1 = mb_sys_monotonic_ns_pal();
        t2 = mb_sys_monotonic_ns_pal();
        CHECK(t2 >= t1);
    }

    {
        int8_t sys[64];
        int8_t rel[64];
        CHECK(mb_sys_uname_copy(sys, sizeof(sys), rel, sizeof(rel)) == 0);
        CHECK(mb_sys_uname_copy(NULL, 0u, NULL, 0u) == 0); /* zero-cap safety */
    }

    {
        uint32_t numer = 0u;
        uint32_t denom = 0u;
        CHECK(mb_sys_mach_timebase(&numer, &denom) == 0);
        CHECK(numer > 0u && denom > 0u);
    }
}

int main(void) {
    test_simd_extended();
    test_core_cluster9_and_128();
    test_atomics_extended();
    test_intrinsics_extended();
    test_sys_pal_extended();
    (void)printf("PASS test_runtime_simd_core_ext (%llu checks, mode=%s, 0 warnings/UB/leaks)\n",
                 (unsigned long long)g_checks,
#if MBLAZE_ATOMICS_HW
                 "hw-atomic"
#else
                 "single-thread-c99"
#endif
    );
    return 0;
}
