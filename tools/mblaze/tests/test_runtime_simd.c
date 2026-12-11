/*
 * test_runtime_simd.c — Exhaustive ISO C99 + ASan/UBSan test suite for
 * tools/mblaze/runtime/mblaze_simd.h.
 *
 * Verified at both -O2 and -O0 under:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *      -Wsign-conversion -Wshadow -Wstrict-prototypes \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/tests/test_runtime_simd.c -o /tmp/test_runtime_simd \
 *      && /tmp/test_runtime_simd
 */

#ifdef TEST_COINCLUDE_ALL
#include "mblaze_os_shim.h"
#include "mblaze_rt.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#endif

#include "mblaze_simd.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_checks = UINT64_C(0);

static void check_fail(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "FAIL: %s at %s:%d\n", expr, file, line);
    abort();
}

#define CHECK(cond)                                             \
    do {                                                        \
        g_checks += UINT64_C(1);                                \
        if (!(cond)) {                                          \
            check_fail(#cond, __FILE__, __LINE__);              \
        }                                                       \
    } while (0)

/* -------------------------------------------------------------------------
 * 1. Construction, load/store, slice, load_or_default, as_array, get/set
 * ------------------------------------------------------------------------- */

static void test_construction_and_memory(void) {
    /* u8_16 */
    {
        uint8_t src[20];
        uint8_t dst[20];
        size_t i;
        MbSimd_u8_16 v;
        MbSimd_u8_16 s = mb_simd_u8_16_splat(0xA5u);

        for (i = 0u; i < 16u; ++i) {
            CHECK(mb_simd_u8_16_get(s, i) == 0xA5u);
        }
        for (i = 0u; i < 20u; ++i) {
            src[i] = (uint8_t)(i * 3u + 1u);
            dst[i] = 0xEEu;
        }
        v = mb_simd_u8_16_from_slice(src + 2u, 18u);
        for (i = 0u; i < 16u; ++i) {
            CHECK(mb_simd_u8_16_as_array(&v)[i] == src[i + 2u]);
        }
        mb_simd_u8_16_set(&v, 7u, 0xFEu);
        CHECK(mb_simd_u8_16_get(v, 7u) == 0xFEu);
        mb_simd_u8_16_as_mut_array(&v)[8u] = 0x77u;
        CHECK(mb_simd_u8_16_get(v, 8u) == 0x77u);

        mb_simd_u8_16_copy_to_slice(v, dst + 1u, 19u);
        CHECK(dst[0] == 0xEEu);
        CHECK(dst[17] == 0xEEu);
        for (i = 0u; i < 16u; ++i) {
            CHECK(dst[1u + i] == v.lanes[i]);
        }

        /* load_or_default: NULL + 0, partial, full, overlong */
        {
            MbSimd_u8_16 z = mb_simd_u8_16_load_or_default(NULL, 0u);
            MbSimd_u8_16 p = mb_simd_u8_16_load_or_default(src, 5u);
            MbSimd_u8_16 d = mb_simd_u8_16_load_or(src, 5u, s);
            MbSimd_u8_16 full = mb_simd_u8_16_load_or_default(src, 20u);
            uint8_t arr[16];

            for (i = 0u; i < 16u; ++i) {
                CHECK(z.lanes[i] == 0u);
                CHECK(p.lanes[i] == (i < 5u ? src[i] : 0u));
                CHECK(d.lanes[i] == (i < 5u ? src[i] : 0xA5u));
                CHECK(full.lanes[i] == src[i]);
            }
            mb_simd_u8_16_to_array(p, arr);
            for (i = 0u; i < 16u; ++i) {
                CHECK(arr[i] == p.lanes[i]);
            }
        }
    }

    /* u8_32 and u8_64 */
    {
        uint8_t buf64[64];
        size_t i;
        MbSimd_u8_32 v32;
        MbSimd_u8_64 v64;

        for (i = 0u; i < 64u; ++i) {
            buf64[i] = (uint8_t)(i ^ 0x5Au);
        }
        v32 = mb_simd_u8_32_from_array(buf64);
        v64 = mb_simd_u8_64_from_array(buf64);
        CHECK(mb_simd_u8_32_get(v32, 31u) == buf64[31]);
        CHECK(mb_simd_u8_64_get(v64, 63u) == buf64[63]);
        CHECK(mb_simd_u8_64_load_or_default(NULL, 0u).lanes[63] == 0u);
    }

    /* u16_8, u16_16, u32_4, u32_8, u32_16, u64_2, u64_4, u64_8 */
    {
        const uint16_t a16_8[8] = { 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u };
        const uint32_t a32_4[4] = { UINT32_C(10), UINT32_C(20), UINT32_C(30), UINT32_C(40) };
        const uint64_t a64_2[2] = { UINT64_C(0x1122334455667788), UINT64_C(0x99AABBCCDDEEFF00) };
        uint64_t out64_2[2] = { UINT64_C(0), UINT64_C(0) };

        MbSimd_u16_8 v16 = mb_simd_u16_8_from_array(a16_8);
        MbSimd_u16_16 v16_16 = mb_simd_u16_16_load_or_default(a16_8, 8u);
        MbSimd_u32_4 v32_4 = mb_simd_u32_4_from_array(a32_4);
        MbSimd_u32_8 v32_8 = mb_simd_u32_8_load_or_default(a32_4, 4u);
        MbSimd_u32_16 v32_16 = mb_simd_u32_16_splat(UINT32_C(0xDEADBEEF));
        MbSimd_u64_2 v64_2 = mb_simd_u64_2_from_array(a64_2);
        MbSimd_u64_4 v64_4 = mb_simd_u64_4_load_or_default(a64_2, 2u);
        MbSimd_u64_8 v64_8 = mb_simd_u64_8_splat(UINT64_C(0xCAFEBABE12345678));

        CHECK(v16.lanes[7] == 8u);
        CHECK(v16_16.lanes[7] == 8u && v16_16.lanes[8] == 0u);
        CHECK(v32_4.lanes[3] == UINT32_C(40));
        CHECK(v32_8.lanes[3] == UINT32_C(40) && v32_8.lanes[4] == UINT32_C(0));
        CHECK(v32_16.lanes[15] == UINT32_C(0xDEADBEEF));
        mb_simd_u64_2_copy_to_slice(v64_2, out64_2, 2u);
        CHECK(out64_2[0] == a64_2[0] && out64_2[1] == a64_2[1]);
        CHECK(v64_4.lanes[1] == a64_2[1] && v64_4.lanes[2] == UINT64_C(0));
        CHECK(v64_8.lanes[7] == UINT64_C(0xCAFEBABE12345678));
    }
}

/* -------------------------------------------------------------------------
 * 2. Lane-wise arithmetic, wrapping, bitwise, shifts, saturating, min/max
 * ------------------------------------------------------------------------- */

static void test_lane_arithmetic_and_bitwise(void) {
    /* u8_16 wrapping add/sub/mul, saturating add/sub, bitwise, min/max, shifts */
    {
        const uint8_t arr_a[16] = {
            0u, 1u, 127u, 128u, 200u, 255u, 10u, 0xF0u,
            0x0Fu, 0x80u, 0x01u, 0xAAu, 0x55u, 0xE5u, 0xF2u, 0x33u
        };
        const uint8_t arr_b[16] = {
            1u, 255u, 129u, 128u, 100u, 255u, 20u, 0x0Fu,
            0xF0u, 0x80u, 7u, 0x55u, 0xAAu, 0x60u, 0x70u, 0x33u
        };
        MbSimd_u8_16 a = mb_simd_u8_16_from_array(arr_a);
        MbSimd_u8_16 b = mb_simd_u8_16_from_array(arr_b);
        MbSimd_u8_16 add = mb_simd_u8_16_add(a, b);
        MbSimd_u8_16 sub = mb_simd_u8_16_sub(a, b);
        MbSimd_u8_16 mul = mb_simd_u8_16_mul(a, b);
        MbSimd_u8_16 sadd = mb_simd_u8_16_saturating_add(a, b);
        MbSimd_u8_16 ssub = mb_simd_u8_16_saturating_sub(a, b);
        MbSimd_u8_16 vmin = mb_simd_u8_16_simd_min(a, b);
        MbSimd_u8_16 vmax = mb_simd_u8_16_simd_max(a, b);
        MbSimd_u8_16 vand = mb_simd_u8_16_and(a, b);
        MbSimd_u8_16 vor = mb_simd_u8_16_or(a, b);
        MbSimd_u8_16 vxor = mb_simd_u8_16_xor(a, b);
        MbSimd_u8_16 vnot = mb_simd_u8_16_not(a);
        MbSimd_u8_16 shl = mb_simd_u8_16_shl(a, b);
        MbSimd_u8_16 shr = mb_simd_u8_16_shr(a, b);

        /* Wrapping boundaries */
        CHECK(add.lanes[1] == 0u);          /* 1 + 255 == 0 mod 256 */
        CHECK(add.lanes[3] == 0u);          /* 128 + 128 == 0 mod 256 */
        CHECK(add.lanes[5] == 254u);        /* 255 + 255 == 254 mod 256 */
        CHECK(sub.lanes[0] == 255u);        /* 0 - 1 == 255 mod 256 */
        CHECK(sub.lanes[6] == 246u);        /* 10 - 20 == 246 mod 256 */
        CHECK(mul.lanes[5] == 1u);          /* 255 * 255 == 65025 == 1 mod 256 */

        /* Saturating boundaries */
        CHECK(sadd.lanes[1] == 255u);
        CHECK(sadd.lanes[4] == 255u);       /* 200 + 100 -> 255 */
        CHECK(sadd.lanes[6] == 30u);        /* 10 + 20 -> 30 */
        CHECK(ssub.lanes[0] == 0u);         /* 0 - 1 -> 0 */
        CHECK(ssub.lanes[6] == 0u);         /* 10 - 20 -> 0 */
        CHECK(ssub.lanes[13] == 0x85u);     /* 0xE5 - 0x60 == 0x85 (UTF-8 3-byte lead!) */
        CHECK(ssub.lanes[14] == 0x82u);     /* 0xF2 - 0x70 == 0x82 (UTF-8 4-byte lead!) */

        /* Min/max & bitwise */
        CHECK(vmin.lanes[4] == 100u && vmax.lanes[4] == 200u);
        CHECK(vand.lanes[7] == 0u && vor.lanes[7] == 0xFFu);
        CHECK(vxor.lanes[11] == 0xFFu && vxor.lanes[15] == 0u);
        CHECK(vnot.lanes[0] == 0xFFu && vnot.lanes[5] == 0u);

        /* Shifts wrap modulo 8 */
        CHECK(shl.lanes[10] == 0x80u);      /* 0x01 << 7 */
        CHECK(shl.lanes[9] == 0x80u);       /* 0x80 << (0x80 & 7 == 0) == 0x80 */
        CHECK(shr.lanes[9] == 0x80u);       /* 0x80 >> 0 == 0x80 */
        CHECK(mb_simd_u8_16_shr_scalar(a, 4u).lanes[7] == 0x0Fu);
        CHECK(mb_simd_u8_16_shl_scalar(a, 8u).lanes[10] == 0x01u); /* mod 8 */
    }

    /* u16_8: explicitly verify 65535 * 65535 has ZERO signed-promotion UB */
    {
        MbSimd_u16_8 maxv = mb_simd_u16_8_splat(UINT16_MAX);
        MbSimd_u16_8 prod = mb_simd_u16_8_mul(maxv, maxv);
        MbSimd_u16_8 shl = mb_simd_u16_8_shl_scalar(mb_simd_u16_8_splat(1u), 15u);
        MbSimd_u16_8 sadd = mb_simd_u16_8_saturating_add(maxv, mb_simd_u16_8_splat(1u));
        MbSimd_u16_8 ssub = mb_simd_u16_8_saturating_sub(mb_simd_u16_8_splat(5u), maxv);

        CHECK(prod.lanes[0] == 1u);
        CHECK(shl.lanes[0] == 0x8000u);
        CHECK(sadd.lanes[0] == UINT16_MAX);
        CHECK(ssub.lanes[0] == 0u);
    }

    /* u64_4 wrapping, saturating, shifts */
    {
        const uint64_t aa[4] = {
            UINT64_C(0), UINT64_MAX, UINT64_C(0x8000000000000000), UINT64_C(100)
        };
        const uint64_t bb[4] = {
            UINT64_C(1), UINT64_C(1), UINT64_C(63), UINT64_C(200)
        };
        MbSimd_u64_4 a = mb_simd_u64_4_from_array(aa);
        MbSimd_u64_4 b = mb_simd_u64_4_from_array(bb);
        MbSimd_u64_4 sadd = mb_simd_u64_4_saturating_add(a, b);
        MbSimd_u64_4 ssub = mb_simd_u64_4_saturating_sub(a, b);
        MbSimd_u64_4 shr = mb_simd_u64_4_shr(a, b);

        CHECK(mb_simd_u64_4_add(a, b).lanes[1] == UINT64_C(0));
        CHECK(sadd.lanes[1] == UINT64_MAX);
        CHECK(ssub.lanes[0] == UINT64_C(0));
        CHECK(ssub.lanes[3] == UINT64_C(0));
        CHECK(shr.lanes[2] == UINT64_C(1));
    }

    /* Signed i8/i32/i64 wrapping & saturating corner cases (INT_MIN / INT_MAX) */
    {
        const int64_t sa[4] = { INT64_MIN, INT64_MAX, INT64_C(0), INT64_C(-16) };
        const int64_t sb[4] = { INT64_C(1), INT64_C(1), INT64_MIN, INT64_C(2) };
        MbSimd_i64_4 a = mb_simd_i64_4_from_array(sa);
        MbSimd_i64_4 b = mb_simd_i64_4_from_array(sb);
        MbSimd_i64_4 wsub = mb_simd_i64_4_sub(a, b);
        MbSimd_i64_4 wadd = mb_simd_i64_4_add(a, b);
        MbSimd_i64_4 sadd = mb_simd_i64_4_saturating_add(a, b);
        MbSimd_i64_4 ssub = mb_simd_i64_4_saturating_sub(a, b);
        MbSimd_i64_4 ashr = mb_simd_i64_4_shr(a, b);
        MbSimd_i64_4 vneg = mb_simd_i64_4_neg(a);
        MbSimd_i64_4 vabs = mb_simd_i64_4_abs(a);

        CHECK(wsub.lanes[0] == INT64_MAX);
        CHECK(wadd.lanes[1] == INT64_MIN);
        CHECK(sadd.lanes[1] == INT64_MAX);
        CHECK(ssub.lanes[0] == INT64_MIN);
        CHECK(ssub.lanes[2] == INT64_MAX);  /* 0 - INT64_MIN saturates to INT64_MAX */
        CHECK(ashr.lanes[3] == INT64_C(-4)); /* arithmetic right shift -16 >> 2 == -4 */
        CHECK(vneg.lanes[0] == INT64_MIN);   /* wrapping neg(INT64_MIN) == INT64_MIN */
        CHECK(vabs.lanes[0] == INT64_MIN);   /* wrapping abs(INT64_MIN) == INT64_MIN */
        CHECK(vabs.lanes[3] == INT64_C(16));
    }
}

/* -------------------------------------------------------------------------
 * 3. Rotate left & right (including BLAKE3 u32x8 and u32x16 rotations)
 * ------------------------------------------------------------------------- */

static void test_rotates(void) {
    /* BLAKE3 u32x8 rotate_right by 16, 12, 8, 7 and edge shifts 0, 32, 39 */
    {
        const uint32_t in[8] = {
            UINT32_C(0x12345678), UINT32_C(0x80000001), UINT32_C(0xDEADBEEF), UINT32_C(0x00000000),
            UINT32_C(0xFFFFFFFF), UINT32_C(0x01020304), UINT32_C(0xA5A55A5A), UINT32_C(0x76543210)
        };
        MbSimd_u32_8 v = mb_simd_u32_8_from_array(in);
        MbSimd_u32_8 r16 = mb_simd_u32_8_rotate_right(v, 16u);
        MbSimd_u32_8 r12 = mb_simd_u32_8_rotate_right(v, 12u);
        MbSimd_u32_8 r8 = mb_simd_u32_8_rotate_right(v, 8u);
        MbSimd_u32_8 r7 = mb_simd_u32_8_rotate_right(v, 7u);
        MbSimd_u32_8 r0 = mb_simd_u32_8_rotate_right(v, 0u);
        MbSimd_u32_8 r32 = mb_simd_u32_8_rotate_right(v, 32u);
        MbSimd_u32_8 r39 = mb_simd_u32_8_rotate_right(v, 39u);
        MbSimd_u32_8 back = mb_simd_u32_8_rotate_left(r12, 12u);

        CHECK(r16.lanes[0] == UINT32_C(0x56781234));
        CHECK(r8.lanes[0] == UINT32_C(0x78123456));
        CHECK(r12.lanes[0] == UINT32_C(0x67812345));
        CHECK(r7.lanes[1] == UINT32_C(0x03000000)); /* 0x80000001 ror 7 */
        CHECK(mb_simd_u32_8_eq(r0, v));
        CHECK(mb_simd_u32_8_eq(r32, v));
        CHECK(mb_simd_u32_8_eq(r39, r7));
        CHECK(mb_simd_u32_8_eq(back, v));

        /* Verify byte-shuffle ror16 and ror8 match rotate_right on u32x8 */
        {
            MbSimd_u8_32 bytes = mb_simd_u32_8_to_le_bytes(v);
            size_t idx16[32];
            size_t idx8[32];
            size_t i;
            MbSimd_u32_8 shuf16;
            MbSimd_u32_8 shuf8;

            for (i = 0u; i < 32u; ++i) {
                idx16[i] = (i / 4u) * 4u + ((i % 4u) + 2u) % 4u;
                idx8[i] = (i / 4u) * 4u + ((i % 4u) + 1u) % 4u;
            }
            shuf16 = mb_simd_u32_8_from_le_bytes(mb_simd_u8_32_swizzle(bytes, idx16));
            shuf8 = mb_simd_u32_8_from_le_bytes(mb_simd_u8_32_swizzle(bytes, idx8));
            CHECK(mb_simd_u32_8_eq(shuf16, r16));
            CHECK(mb_simd_u32_8_eq(shuf8, r8));
        }
    }

    /* BLAKE3 u32x16 rotate_right & byte-shuffle equivalence */
    {
        uint32_t in16[16];
        size_t i;
        MbSimd_u32_16 v16;
        MbSimd_u32_16 r16;
        MbSimd_u32_16 r8;
        MbSimd_u32_16 r12;
        MbSimd_u32_16 r7;
        MbSimd_u8_64 b64;
        size_t idx16[64];

        for (i = 0u; i < 16u; ++i) {
            in16[i] = UINT32_C(0x11002200) + (uint32_t)i * UINT32_C(0x01030507);
        }
        v16 = mb_simd_u32_16_from_array(in16);
        r16 = mb_simd_u32_16_rotate_right(v16, 16u);
        r8 = mb_simd_u32_16_rotate_right(v16, 8u);
        r12 = mb_simd_u32_16_rotate_right(v16, 12u);
        r7 = mb_simd_u32_16_rotate_right(v16, 7u);

        CHECK(mb_simd_u32_16_eq(mb_simd_u32_16_rotate_left(r16, 16u), v16));
        CHECK(mb_simd_u32_16_eq(mb_simd_u32_16_rotate_left(r8, 8u), v16));
        CHECK(mb_simd_u32_16_eq(mb_simd_u32_16_rotate_left(r12, 12u), v16));
        CHECK(mb_simd_u32_16_eq(mb_simd_u32_16_rotate_left(r7, 7u), v16));

        b64 = mb_simd_u32_16_to_le_bytes(v16);
        for (i = 0u; i < 64u; ++i) {
            idx16[i] = (i / 4u) * 4u + ((i % 4u) + 2u) % 4u;
        }
        CHECK(mb_simd_u32_16_eq(
            mb_simd_u32_16_from_le_bytes(mb_simd_u8_64_swizzle(b64, idx16)),
            r16
        ));
    }

    /* u8_16, u16_8, u64_2 rotates */
    {
        MbSimd_u8_16 v8 = mb_simd_u8_16_splat(0x81u);
        MbSimd_u16_8 v16 = mb_simd_u16_8_splat(0x8001u);
        MbSimd_u64_2 v64 = mb_simd_u64_2_splat(UINT64_C(0x0123456789ABCDEF));

        CHECK(mb_simd_u8_16_rotate_left(v8, 1u).lanes[0] == 0x03u);
        CHECK(mb_simd_u8_16_rotate_right(v8, 1u).lanes[0] == 0xC0u);
        CHECK(mb_simd_u16_8_rotate_left(v16, 1u).lanes[0] == 0x0003u);
        CHECK(mb_simd_u16_8_rotate_right(v16, 1u).lanes[0] == 0xC000u);
        CHECK(mb_simd_u64_2_rotate_right(v64, 16u).lanes[0] == UINT64_C(0xCDEF0123456789AB));
        CHECK(mb_simd_u64_2_rotate_left(v64, 16u).lanes[0] == UINT64_C(0x456789ABCDEF0123));
    }
}

/* -------------------------------------------------------------------------
 * 4. Masks, bitmask LSB=lane 0 ordering, any/all/first_set/select/to_simd
 * ------------------------------------------------------------------------- */

static void test_masks_and_bitmask_ordering(void) {
    /* 16-lane u8 compare + to_bitmask LSB=lane 0 */
    {
        uint8_t buf[16];
        size_t i;
        MbSimd_u8_16 v;
        MbMask_i8_16 eq;
        MbMask_i8_16 lt;
        MbMask_i8_16 ge;
        MbSimdOptUsize fs;

        for (i = 0u; i < 16u; ++i) {
            buf[i] = (uint8_t)i;
        }
        v = mb_simd_u8_16_from_array(buf);

        /* Lane 0 == 0 -> bit 0 (0x0001) */
        eq = mb_simd_u8_16_simd_eq(v, mb_simd_u8_16_splat(0u));
        CHECK(mb_mask_i8_16_to_bitmask(eq) == UINT64_C(0x0001));
        CHECK(eq.lanes[0] == (int8_t)-1 && eq.lanes[1] == (int8_t)0);
        CHECK(mb_mask_i8_16_any(eq));
        CHECK(!mb_mask_i8_16_all(eq));
        fs = mb_mask_i8_16_first_set(eq);
        CHECK(fs.is_some && fs.val == 0u);

        /* Lane 15 == 15 -> bit 15 (0x8000) */
        eq = mb_simd_u8_16_simd_eq(v, mb_simd_u8_16_splat(15u));
        CHECK(mb_mask_i8_16_to_bitmask(eq) == UINT64_C(0x8000));
        fs = mb_mask_i8_16_first_set(eq);
        CHECK(fs.is_some && fs.val == 15u);

        /* Lanes 0, 1, 2 (< 3) -> bits 0, 1, 2 (0x0007) */
        lt = mb_simd_u8_16_simd_lt(v, mb_simd_u8_16_splat(3u));
        CHECK(mb_mask_i8_16_to_bitmask(lt) == UINT64_C(0x0007));

        /* Lanes 12..15 (>= 12) -> bits 12..15 (0xF000) */
        ge = mb_simd_u8_16_simd_ge(v, mb_simd_u8_16_splat(12u));
        CHECK(mb_mask_i8_16_to_bitmask(ge) == UINT64_C(0xF000));

        /* OR, AND, XOR, NOT */
        CHECK(mb_mask_i8_16_to_bitmask(mb_mask_i8_16_or(lt, ge)) == UINT64_C(0xF007));
        CHECK(mb_mask_i8_16_to_bitmask(mb_mask_i8_16_and(lt, ge)) == UINT64_C(0x0000));
        CHECK(mb_mask_i8_16_to_bitmask(mb_mask_i8_16_not(lt)) == UINT64_C(0xFFF8));
        CHECK(!mb_mask_i8_16_any(mb_mask_i8_16_and(lt, ge)));
        CHECK(!mb_mask_i8_16_first_set(mb_mask_i8_16_and(lt, ge)).is_some);
        CHECK(mb_mask_i8_16_all(mb_mask_i8_16_or(lt, mb_mask_i8_16_not(lt))));

        /* Round-trip from_bitmask -> to_bitmask */
        {
            uint64_t pat = UINT64_C(0xA53C);
            MbMask_i8_16 m = mb_mask_i8_16_from_bitmask(pat);
            CHECK(mb_mask_i8_16_to_bitmask(m) == pat);
            CHECK(mb_mask_i8_16_test(m, 2u) && !mb_mask_i8_16_test(m, 0u));
            mb_mask_i8_16_set(&m, 0u, true);
            CHECK(mb_mask_i8_16_to_bitmask(m) == (pat | UINT64_C(1)));
        }

        /* Mask::select */
        {
            MbSimd_u8_16 sel = mb_mask_i8_16_select_u8(
                lt, mb_simd_u8_16_splat(0x80u), mb_simd_u8_16_splat(0x00u)
            );
            CHECK(sel.lanes[0] == 0x80u && sel.lanes[2] == 0x80u && sel.lanes[3] == 0x00u);
        }

        /* Mask::to_simd -> cast<u8> -> from_simd */
        {
            MbSimd_i8_16 as_i8 = mb_mask_i8_16_to_simd(lt);
            MbSimd_u8_16 as_u8 = mb_simd_cast_i8_u8_16(as_i8);
            CHECK(as_i8.lanes[0] == (int8_t)-1 && as_i8.lanes[3] == (int8_t)0);
            CHECK(as_u8.lanes[0] == 0xFFu && as_u8.lanes[3] == 0x00u);
            CHECK(mb_mask_i8_16_eq(mb_mask_i8_16_from_simd(as_i8), lt));
        }
    }

    /* 64-lane u8 bitmask: test lane 0 (bit 0) AND lane 63 (bit 63 = 1<<63) */
    {
        uint8_t buf[64];
        size_t i;
        MbSimd_u8_64 v;
        MbMask_i8_64 m;

        for (i = 0u; i < 64u; ++i) {
            buf[i] = 0u;
        }
        buf[0] = 42u;
        buf[31] = 42u;
        buf[32] = 42u;
        buf[63] = 42u;

        v = mb_simd_u8_64_from_array(buf);
        m = mb_simd_u8_64_simd_eq(v, mb_simd_u8_64_splat(42u));
        CHECK(mb_mask_i8_64_to_bitmask(m) == (
            (UINT64_C(1) << 0u)
            | (UINT64_C(1) << 31u)
            | (UINT64_C(1) << 32u)
            | (UINT64_C(1) << 63u)
        ));
        CHECK(mb_mask_i8_64_all(mb_mask_i8_64_splat(true)));
        CHECK(mb_mask_i8_64_to_bitmask(mb_mask_i8_64_splat(true)) == UINT64_MAX);
        CHECK(mb_mask_i8_64_to_bitmask(mb_mask_i8_64_splat(false)) == UINT64_C(0));
    }

    /* u16_8, u32_4, u64_2, u64_8 masks */
    {
        const uint64_t a[8] = {
            UINT64_C(1), UINT64_C(2), UINT64_C(3), UINT64_C(4),
            UINT64_C(5), UINT64_C(6), UINT64_C(7), UINT64_C(8)
        };
        MbSimd_u64_8 v = mb_simd_u64_8_from_array(a);
        MbMask_i64_8 gt = mb_simd_u64_8_simd_gt(v, mb_simd_u64_8_splat(UINT64_C(4)));
        MbMask_i64_8 le = mb_simd_u64_8_simd_le(v, mb_simd_u64_8_splat(UINT64_C(4)));

        CHECK(mb_mask_i64_8_to_bitmask(gt) == UINT64_C(0xF0));
        CHECK(mb_mask_i64_8_to_bitmask(le) == UINT64_C(0x0F));
        CHECK(mb_mask_i64_8_first_set(gt).is_some && mb_mask_i64_8_first_set(gt).val == 4u);
    }
}

/* -------------------------------------------------------------------------
 * 5. Horizontal reductions (sum, or, and, xor, min, max)
 * ------------------------------------------------------------------------- */

static void test_reductions(void) {
    /* u8_16 */
    {
        const uint8_t arr[16] = {
            0x01u, 0x02u, 0x04u, 0x08u, 0x10u, 0x20u, 0x40u, 0x80u,
            0x01u, 0x01u, 0x01u, 0x01u, 0x01u, 0x01u, 0x01u, 0xFFu
        };
        MbSimd_u8_16 v = mb_simd_u8_16_from_array(arr);
        CHECK(mb_simd_u8_16_reduce_or(v) == 0xFFu);
        CHECK(mb_simd_u8_16_reduce_and(v) == 0x00u);
        CHECK(mb_simd_u8_16_reduce_min(v) == 0x01u);
        CHECK(mb_simd_u8_16_reduce_max(v) == 0xFFu);
        /* 255 + 7 + 255 = 517 = 5 mod 256 */
        CHECK(mb_simd_u8_16_reduce_sum(v) == 5u);
    }

    /* u32_32 Adler-32 weighted sum (blaze-deflate pattern!) */
    {
        uint8_t step[32];
        uint16_t weights[32];
        uint32_t scalar_sum = UINT32_C(0);
        uint32_t scalar_weighted = UINT32_C(0);
        size_t i;
        MbSimd_u8_32 v8;
        MbSimd_u16_32 v16;
        MbSimd_u16_32 w16;
        MbSimd_u32_32 v32;
        MbSimd_u32_32 w32;

        for (i = 0u; i < 32u; ++i) {
            step[i] = (uint8_t)(i * 7u + 13u);
            weights[i] = (uint16_t)(32u - i);
            scalar_sum += (uint32_t)step[i];
            scalar_weighted += (uint32_t)step[i] * (uint32_t)weights[i];
        }
        v8 = mb_simd_u8_32_from_array(step);
        v16 = mb_simd_cast_u8_u16_32(v8);
        w16 = mb_simd_u16_32_from_array(weights);
        v32 = mb_simd_cast_u16_u32_32(v16);
        w32 = mb_simd_cast_u16_u32_32(w16);

        CHECK(mb_simd_u32_32_reduce_sum(v32) == scalar_sum);
        CHECK(mb_simd_u32_32_reduce_sum(mb_simd_u32_32_mul(v32, w32)) == scalar_weighted);
    }

    /* u64_4 reductions */
    {
        const uint64_t arr[4] = {
            UINT64_C(0xF00000000000000F),
            UINT64_C(0xFF000000000000FF),
            UINT64_C(0xF0F000000000F0F0),
            UINT64_C(0xF00F000000000FF0)
        };
        MbSimd_u64_4 v = mb_simd_u64_4_from_array(arr);
        CHECK(mb_simd_u64_4_reduce_and(v) == UINT64_C(0xF000000000000000));
        CHECK(mb_simd_u64_4_reduce_or(v) == UINT64_C(0xFFFF00000000FFFF));
        CHECK(mb_simd_u64_4_reduce_min(v) == UINT64_C(0xF00000000000000F));
        CHECK(mb_simd_u64_4_reduce_max(v) == UINT64_C(0xFF000000000000FF));
    }
}

/* -------------------------------------------------------------------------
 * 6. swizzle, concat_swizzle, MB_SIMD_SWIZZLE, and swizzle_dyn OOB zeroing
 * ------------------------------------------------------------------------- */

static void test_swizzles_and_swizzle_dyn(void) {
    /* swizzle_dyn OOB zeroing on u8_16, u8_32, u8_64 */
    {
        const uint8_t tbl16[16] = {
            '0', '1', '2', '3', '4', '5', '6', '7',
            '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
        };
        const uint8_t idxs16[16] = {
            0u, 15u, 16u, 17u, 127u, 128u, 255u, 10u,
            5u, 200u, 32u, 64u, 9u, 16u, 0x80u, 1u
        };
        MbSimd_u8_16 tbl = mb_simd_u8_16_from_array(tbl16);
        MbSimd_u8_16 idx = mb_simd_u8_16_from_array(idxs16);
        MbSimd_u8_16 res = mb_simd_u8_16_swizzle_dyn(tbl, idx);

        CHECK(res.lanes[0] == (uint8_t)'0');
        CHECK(res.lanes[1] == (uint8_t)'f');
        CHECK(res.lanes[2] == 0u);  /* idx 16 -> OOB -> 0 */
        CHECK(res.lanes[3] == 0u);  /* idx 17 -> OOB -> 0 */
        CHECK(res.lanes[4] == 0u);  /* idx 127 -> OOB -> 0 */
        CHECK(res.lanes[5] == 0u);  /* idx 128 -> OOB -> 0 */
        CHECK(res.lanes[6] == 0u);  /* idx 255 -> OOB -> 0 */
        CHECK(res.lanes[7] == (uint8_t)'a');
        CHECK(res.lanes[8] == (uint8_t)'5');
        CHECK(res.lanes[9] == 0u);
        CHECK(res.lanes[10] == 0u);
        CHECK(res.lanes[11] == 0u);
        CHECK(res.lanes[12] == (uint8_t)'9');
        CHECK(res.lanes[13] == 0u);
        CHECK(res.lanes[14] == 0u);
        CHECK(res.lanes[15] == (uint8_t)'1');
    }

    /* swizzle_dyn OOB zeroing on u8_32 and u8_64 */
    {
        uint8_t tbl32[32];
        uint8_t idx32[32];
        uint8_t tbl64[64];
        uint8_t idx64[64];
        size_t i;
        MbSimd_u8_32 r32;
        MbSimd_u8_64 r64;

        for (i = 0u; i < 32u; ++i) {
            tbl32[i] = (uint8_t)(100u + i);
            idx32[i] = (i < 16u) ? (uint8_t)(31u - i) : (uint8_t)(32u + i);
        }
        r32 = mb_simd_u8_32_swizzle_dyn(
            mb_simd_u8_32_from_array(tbl32), mb_simd_u8_32_from_array(idx32)
        );
        for (i = 0u; i < 16u; ++i) {
            CHECK(r32.lanes[i] == tbl32[31u - i]);
        }
        for (i = 16u; i < 32u; ++i) {
            CHECK(r32.lanes[i] == 0u);
        }

        for (i = 0u; i < 64u; ++i) {
            tbl64[i] = (uint8_t)(1u + i);
            idx64[i] = (i % 2u == 0u) ? (uint8_t)i : (uint8_t)(64u + i);
        }
        r64 = mb_simd_u8_64_swizzle_dyn(
            mb_simd_u8_64_from_array(tbl64), mb_simd_u8_64_from_array(idx64)
        );
        for (i = 0u; i < 64u; ++i) {
            CHECK(r64.lanes[i] == ((i % 2u == 0u) ? tbl64[i] : 0u));
        }
    }

    /* MB_SIMD_SWIZZLE & MB_SIMD_CONCAT_SWIZZLE (blaze-lex Back<K>!) */
    {
        const uint32_t a4[4] = { UINT32_C(10), UINT32_C(20), UINT32_C(30), UINT32_C(40) };
        const uint32_t b4[4] = { UINT32_C(50), UINT32_C(60), UINT32_C(70), UINT32_C(80) };
        MbSimd_u32_4 va = mb_simd_u32_4_from_array(a4);
        MbSimd_u32_4 vb = mb_simd_u32_4_from_array(b4);
        MbSimd_u32_4 rev = MB_SIMD_SWIZZLE(u32, 4, va, 3u, 2u, 1u, 0u);
        MbSimd_u32_4 back1 = MB_SIMD_CONCAT_SWIZZLE(u32, 4, va, vb, 3u, 4u, 5u, 6u);

        CHECK(rev.lanes[0] == UINT32_C(40) && rev.lanes[3] == UINT32_C(10));
        CHECK(back1.lanes[0] == UINT32_C(40));
        CHECK(back1.lanes[1] == UINT32_C(50));
        CHECK(back1.lanes[2] == UINT32_C(60));
        CHECK(back1.lanes[3] == UINT32_C(70));
    }
}

/* -------------------------------------------------------------------------
 * 7. interleave, deinterleave, rotate_elements, cast, ToBytes
 * ------------------------------------------------------------------------- */

static void test_interleave_cast_and_bytes(void) {
    /* Interleave / deinterleave round-trip on u8_16 and u32_4 */
    {
        uint8_t a_arr[16];
        uint8_t b_arr[16];
        size_t i;
        MbSimd_u8_16 a;
        MbSimd_u8_16 b;
        MbSimdPair_u8_16 inter;
        MbSimdPair_u8_16 deinter;

        for (i = 0u; i < 16u; ++i) {
            a_arr[i] = (uint8_t)(0x10u + i);
            b_arr[i] = (uint8_t)(0xA0u + i);
        }
        a = mb_simd_u8_16_from_array(a_arr);
        b = mb_simd_u8_16_from_array(b_arr);
        inter = mb_simd_u8_16_interleave(a, b);
        for (i = 0u; i < 8u; ++i) {
            CHECK(inter.first.lanes[2u * i] == a_arr[i]);
            CHECK(inter.first.lanes[2u * i + 1u] == b_arr[i]);
            CHECK(inter.second.lanes[2u * i] == a_arr[8u + i]);
            CHECK(inter.second.lanes[2u * i + 1u] == b_arr[8u + i]);
        }
        deinter = mb_simd_u8_16_deinterleave(inter.first, inter.second);
        CHECK(mb_simd_u8_16_eq(deinter.first, a));
        CHECK(mb_simd_u8_16_eq(deinter.second, b));
    }

    /* 4x4 matrix transpose via interleave (exact blaze-blake3/src/lanes.rs algorithm!) */
    {
        MbSimd_u32_4 v[4];
        size_t r;
        size_t c;
        size_t round;

        for (r = 0u; r < 4u; ++r) {
            for (c = 0u; c < 4u; ++c) {
                v[r].lanes[c] = (uint32_t)(r * 10u + c);
            }
        }
        for (round = 0u; round < 2u; ++round) {
            MbSimd_u32_4 next[4];
            MbSimdPair_u32_4 p0 = mb_simd_u32_4_interleave(v[0], v[2]);
            MbSimdPair_u32_4 p1 = mb_simd_u32_4_interleave(v[1], v[3]);
            next[0] = p0.first;
            next[1] = p0.second;
            next[2] = p1.first;
            next[3] = p1.second;
            memcpy(v, next, sizeof(v));
        }
        for (r = 0u; r < 4u; ++r) {
            for (c = 0u; c < 4u; ++c) {
                CHECK(v[r].lanes[c] == (uint32_t)(c * 10u + r));
            }
        }
    }

    /* rotate_elements_left / rotate_elements_right (blaze-blake3/src/rows.rs!) */
    {
        const uint32_t row_in[4] = { UINT32_C(4), UINT32_C(5), UINT32_C(6), UINT32_C(7) };
        MbSimd_u32_4 row = mb_simd_u32_4_from_array(row_in);
        MbSimd_u32_4 l1 = mb_simd_u32_4_rotate_elements_left(row, 1u);
        MbSimd_u32_4 l2 = mb_simd_u32_4_rotate_elements_left(row, 2u);
        MbSimd_u32_4 l3 = mb_simd_u32_4_rotate_elements_left(row, 3u);

        CHECK(l1.lanes[0] == UINT32_C(5) && l1.lanes[3] == UINT32_C(4));
        CHECK(l2.lanes[0] == UINT32_C(6) && l2.lanes[2] == UINT32_C(4));
        CHECK(l3.lanes[0] == UINT32_C(7) && l3.lanes[1] == UINT32_C(4));
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_rotate_elements_right(l1, 1u), row));
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_rotate_elements_right(l2, 2u), row));
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_rotate_elements_right(l3, 3u), row));
    }

    /* Casts (widening, narrowing, signed <-> unsigned) */
    {
        const uint32_t u32_vals[4] = {
            UINT32_C(0), UINT32_C(1), UINT32_C(0x7FFFFFFF), UINT32_C(0xFFFFFFFF)
        };
        MbSimd_u32_4 v32 = mb_simd_u32_4_from_array(u32_vals);
        MbSimd_u64_4 v64 = mb_simd_cast_u32_u64_4(v32);
        MbSimd_i32_4 vi32 = mb_simd_cast_u32_i32_4(v32);
        MbSimd_u64_4 sign_ext = mb_simd_cast_i32_u64_4(vi32);

        CHECK(v64.lanes[3] == UINT64_C(0x00000000FFFFFFFF));
        CHECK(vi32.lanes[3] == INT32_C(-1));
        CHECK(sign_ext.lanes[3] == UINT64_MAX);
        CHECK(mb_simd_u32_4_eq(mb_simd_cast_u64_u32_4(v64), v32));
    }

    /* ToBytes (LE, BE, NE round-trips) */
    {
        const uint32_t w[4] = {
            UINT32_C(0x04030201), UINT32_C(0x08070605),
            UINT32_C(0x0C0B0A09), UINT32_C(0x100F0E0D)
        };
        MbSimd_u32_4 v = mb_simd_u32_4_from_array(w);
        MbSimd_u8_16 le = mb_simd_u32_4_to_le_bytes(v);
        MbSimd_u8_16 be = mb_simd_u32_4_to_be_bytes(v);
        MbSimd_u8_16 ne = mb_simd_u32_4_to_ne_bytes(v);

        CHECK(le.lanes[0] == 0x01u && le.lanes[3] == 0x04u);
        CHECK(be.lanes[0] == 0x04u && be.lanes[3] == 0x01u);
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_from_le_bytes(le), v));
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_from_be_bytes(be), v));
        CHECK(mb_simd_u32_4_eq(mb_simd_u32_4_from_ne_bytes(ne), v));
    }
}

/* -------------------------------------------------------------------------
 * 8. End-to-end kernels mirroring the 9 portable_simd crates
 * ------------------------------------------------------------------------- */

static void test_crate_kernels(void) {
    /* (a) blaze-hex: 16 bytes -> 32 lowercase hex digits via swizzle_dyn + interleave */
    {
        static const uint8_t LOWER[16] = {
            '0', '1', '2', '3', '4', '5', '6', '7',
            '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
        };
        const uint8_t input[16] = {
            0x00u, 0x01u, 0x0Fu, 0x10u, 0x2Au, 0x7Fu, 0x80u, 0xABu,
            0xCDu, 0xEFu, 0x12u, 0x34u, 0x56u, 0x78u, 0x9Au, 0xFFu
        };
        const char expected[33] = "00010f102a7f80abcdef123456789aff";
        MbSimd_u8_16 tbl = mb_simd_u8_16_from_array(LOWER);
        MbSimd_u8_16 v = mb_simd_u8_16_from_array(input);
        MbSimd_u8_16 hi = mb_simd_u8_16_swizzle_dyn(tbl, mb_simd_u8_16_shr_scalar(v, 4u));
        MbSimd_u8_16 lo = mb_simd_u8_16_swizzle_dyn(
            tbl, mb_simd_u8_16_and(v, mb_simd_u8_16_splat(0x0Fu))
        );
        MbSimdPair_u8_16 pair = mb_simd_u8_16_interleave(hi, lo);
        uint8_t out[32];

        memcpy(out, mb_simd_u8_16_as_array(&pair.first), 16u);
        memcpy(out + 16u, mb_simd_u8_16_as_array(&pair.second), 16u);
        CHECK(memcmp(out, expected, 32u) == 0);
    }

    /* (b) blaze-text: escape byte scanner (simd_lt(0x20) | simd_eq('"','\\',0x7F)) */
    {
        const uint8_t text[16] = {
            'h', 'e', 'l', '"', 'o', '\n', 'w', '\\',
            'r', 'l', 'd', 0x7Fu, '!', ' ', 'x', 'y'
        };
        MbSimd_u8_16 v = mb_simd_u8_16_from_array(text);
        MbMask_i8_16 m = mb_mask_i8_16_or(
            mb_mask_i8_16_or(
                mb_simd_u8_16_simd_lt(v, mb_simd_u8_16_splat(0x20u)),
                mb_simd_u8_16_simd_eq(v, mb_simd_u8_16_splat((uint8_t)'"'))
            ),
            mb_mask_i8_16_or(
                mb_simd_u8_16_simd_eq(v, mb_simd_u8_16_splat((uint8_t)'\\')),
                mb_simd_u8_16_simd_eq(v, mb_simd_u8_16_splat(0x7Fu))
            )
        );
        uint64_t expected_bits =
            (UINT64_C(1) << 3u) | (UINT64_C(1) << 5u) | (UINT64_C(1) << 7u) | (UINT64_C(1) << 11u);
        CHECK(mb_mask_i8_16_to_bitmask(m) == expected_bits);
    }

    /* (c) blaze-lex classify bitmask64 (deinterleave tree) == 4x to_bitmask */
    {
        const uint8_t BITS_ARR[16] = {
            1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u,
            1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u
        };
        MbSimd_u8_16 bits_vec = mb_simd_u8_16_from_array(BITS_ARR);
        MbMask_i8_16 m0 = mb_mask_i8_16_from_bitmask(UINT64_C(0x1357));
        MbMask_i8_16 m1 = mb_mask_i8_16_from_bitmask(UINT64_C(0x2468));
        MbMask_i8_16 m2 = mb_mask_i8_16_from_bitmask(UINT64_C(0x9BDF));
        MbMask_i8_16 m3 = mb_mask_i8_16_from_bitmask(UINT64_C(0xACE0));

        MbSimd_u8_16 t0 = mb_simd_u8_16_and(mb_simd_cast_i8_u8_16(mb_mask_i8_16_to_simd(m0)), bits_vec);
        MbSimd_u8_16 t1 = mb_simd_u8_16_and(mb_simd_cast_i8_u8_16(mb_mask_i8_16_to_simd(m1)), bits_vec);
        MbSimd_u8_16 t2 = mb_simd_u8_16_and(mb_simd_cast_i8_u8_16(mb_mask_i8_16_to_simd(m2)), bits_vec);
        MbSimd_u8_16 t3 = mb_simd_u8_16_and(mb_simd_cast_i8_u8_16(mb_mask_i8_16_to_simd(m3)), bits_vec);

        MbSimdPair_u8_16 d0 = mb_simd_u8_16_deinterleave(t0, t1);
        MbSimd_u8_16 p0 = mb_simd_u8_16_add(d0.first, d0.second);
        MbSimdPair_u8_16 d1 = mb_simd_u8_16_deinterleave(t2, t3);
        MbSimd_u8_16 p1 = mb_simd_u8_16_add(d1.first, d1.second);
        MbSimdPair_u8_16 d2 = mb_simd_u8_16_deinterleave(p0, p1);
        MbSimd_u8_16 p2 = mb_simd_u8_16_add(d2.first, d2.second);
        MbSimdPair_u8_16 d3 = mb_simd_u8_16_deinterleave(p2, p2);
        MbSimd_u8_16 p3 = mb_simd_u8_16_add(d3.first, d3.second);

        uint64_t got =
            ((uint64_t)p3.lanes[0])
            | ((uint64_t)p3.lanes[1] << 8u)
            | ((uint64_t)p3.lanes[2] << 16u)
            | ((uint64_t)p3.lanes[3] << 24u)
            | ((uint64_t)p3.lanes[4] << 32u)
            | ((uint64_t)p3.lanes[5] << 40u)
            | ((uint64_t)p3.lanes[6] << 48u)
            | ((uint64_t)p3.lanes[7] << 56u);
        uint64_t want =
            mb_mask_i8_16_to_bitmask(m0)
            | (mb_mask_i8_16_to_bitmask(m1) << 16u)
            | (mb_mask_i8_16_to_bitmask(m2) << 32u)
            | (mb_mask_i8_16_to_bitmask(m3) << 48u);
        CHECK(got == want);
        CHECK(got == UINT64_C(0xACE09BDF24681357));
    }

    /* (d) blaze-ty SwissTable 32-lane probe (simd_eq + select(0x80, 0)) */
    {
        uint8_t ctrl[32];
        size_t i;
        MbSimd_u8_32 tags;
        MbMask_i8_32 eq;
        MbSimd_u8_32 hits;

        for (i = 0u; i < 32u; ++i) {
            ctrl[i] = (i < 24u) ? (uint8_t)(0x80u + i) : 0x7Fu;
        }
        ctrl[5] = 0x99u;
        ctrl[19] = 0x99u;
        tags = mb_simd_u8_32_from_array(ctrl);
        eq = mb_simd_u8_32_simd_eq(tags, mb_simd_u8_32_splat(0x99u));
        hits = mb_mask_i8_32_select_u8(
            eq, mb_simd_u8_32_splat(0x80u), mb_simd_u8_32_splat(0x00u)
        );
        for (i = 0u; i < 32u; ++i) {
            CHECK(hits.lanes[i] == ((i == 5u || i == 19u) ? 0x80u : 0x00u));
        }
    }

    /* (e) blaze-solve 64-lane fingerprint prefilter (eq(gb) | eq(0)) */
    {
        uint8_t col[64];
        size_t i;
        MbSimd_u8_64 v;
        MbMask_i8_64 survive;
        uint64_t expected = UINT64_C(0);

        for (i = 0u; i < 64u; ++i) {
            col[i] = (uint8_t)(i % 5u);
            if (col[i] == 0u || col[i] == 3u) {
                expected |= (UINT64_C(1) << (unsigned int)i);
            }
        }
        v = mb_simd_u8_64_from_array(col);
        survive = mb_mask_i8_64_or(
            mb_simd_u8_64_simd_eq(v, mb_simd_u8_64_splat(3u)),
            mb_simd_u8_64_simd_eq(v, mb_simd_u8_64_splat(0u))
        );
        CHECK(mb_mask_i8_64_to_bitmask(survive) == expected);
    }

    /* (f) blaze-columns 10-bit packed unpack kernel (swizzle_dyn -> u32x4 -> shr -> and -> cast u64x4) */
    {
        /* Four 10-bit values packed little-endian: [0x123, 0x2AB, 0x3FF, 0x045] */
        uint64_t packed =
            (UINT64_C(0x123))
            | (UINT64_C(0x2AB) << 10u)
            | (UINT64_C(0x3FF) << 20u)
            | (UINT64_C(0x045) << 30u);
        uint8_t bytes[16];
        size_t i;
        /* Byte offsets for 4 lanes at bit positions 0, 10, 20, 30: bytes 0..3, 1..4, 2..5, 3..6 */
        const uint8_t shuf_arr[16] = {
            0u, 1u, 2u, 3u,
            1u, 2u, 3u, 4u,
            2u, 3u, 4u, 5u,
            3u, 4u, 5u, 6u
        };
        const uint32_t shift_arr[4] = { UINT32_C(0), UINT32_C(2), UINT32_C(4), UINT32_C(6) };
        uint64_t out[4] = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) };
        MbSimd_u8_16 raw;
        MbSimd_u8_16 shuf;
        MbSimd_u32_4 lanes;
        MbSimd_u32_4 unpacked32;

        memset(bytes, 0, sizeof(bytes));
        for (i = 0u; i < 8u; ++i) {
            bytes[i] = (uint8_t)((packed >> (unsigned int)(i * 8u)) & UINT64_C(0xFF));
        }
        raw = mb_simd_u8_16_from_array(bytes);
        shuf = mb_simd_u8_16_swizzle_dyn(raw, mb_simd_u8_16_from_array(shuf_arr));
        lanes = mb_simd_u32_4_from_le_bytes(shuf);
        unpacked32 = mb_simd_u32_4_and(
            mb_simd_u32_4_shr(lanes, mb_simd_u32_4_from_array(shift_arr)),
            mb_simd_u32_4_splat(UINT32_C(0x3FF))
        );
        mb_simd_u64_4_copy_to_slice(mb_simd_cast_u32_u64_4(unpacked32), out, 4u);

        CHECK(out[0] == UINT64_C(0x123));
        CHECK(out[1] == UINT64_C(0x2AB));
        CHECK(out[2] == UINT64_C(0x3FF));
        CHECK(out[3] == UINT64_C(0x045));
    }

    /* (g) blaze-deflate match_len (simd_ne + to_bitmask) & blaze-sort find_u16/u32/u64 */
    {
        const uint8_t a[16] = {
            'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h',
            'X', 'i', 'j', 'k', 'l', 'm', 'n', 'o'
        };
        const uint8_t b[16] = {
            'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h',
            'Y', 'i', 'j', 'k', 'l', 'm', 'n', 'o'
        };
        MbMask_i8_16 diff = mb_simd_u8_16_simd_ne(
            mb_simd_u8_16_from_array(a), mb_simd_u8_16_from_array(b)
        );
        CHECK(mb_mask_i8_16_to_bitmask(diff) == (UINT64_C(1) << 8u));
        CHECK(mb_mask_i8_16_first_set(diff).is_some && mb_mask_i8_16_first_set(diff).val == 8u);

        {
            const uint16_t hay[8] = { 10u, 20u, 30u, 40u, 50u, 60u, 70u, 80u };
            MbMask_i16_8 hit = mb_simd_u16_8_simd_eq(
                mb_simd_u16_8_from_array(hay), mb_simd_u16_8_splat(60u)
            );
            CHECK(mb_mask_i16_8_any(hit));
            CHECK(mb_mask_i16_8_first_set(hit).is_some && mb_mask_i16_8_first_set(hit).val == 5u);
        }
    }

    /* (h) Mask from_array/to_array/xor, select_i64, rotate_*_vec, reduce_xor, u32_2/u64_8 ToBytes */
    {
        const bool ba[8] = { true, false, true, false, false, true, false, true };
        const bool bb[8] = { true, true, false, false, true, true, false, false };
        bool out_b[8];
        MbMask_i16_8 ma = mb_mask_i16_8_from_array(ba);
        MbMask_i16_8 mb = mb_mask_i16_8_from_array(bb);
        MbMask_i16_8 mx = mb_mask_i16_8_xor(ma, mb);
        size_t i;

        mb_mask_i16_8_to_array(mx, out_b);
        for (i = 0u; i < 8u; ++i) {
            CHECK(out_b[i] == (ba[i] != bb[i]));
        }

        {
            const uint32_t vals[4] = {
                UINT32_C(0x12345678), UINT32_C(0x9ABCDEF0),
                UINT32_C(0x0F0E0D0C), UINT32_C(0x80000001)
            };
            const uint32_t sh[4] = { UINT32_C(0), UINT32_C(4), UINT32_C(8), UINT32_C(16) };
            MbSimd_u32_4 v = mb_simd_u32_4_from_array(vals);
            MbSimd_u32_4 s = mb_simd_u32_4_from_array(sh);
            MbSimd_u32_4 r = mb_simd_u32_4_rotate_right_vec(v, s);
            MbSimd_u32_4 back = mb_simd_u32_4_rotate_left_vec(r, s);
            CHECK(mb_simd_u32_4_eq(back, v));
            CHECK(mb_simd_u32_4_reduce_xor(mb_simd_u32_4_xor(v, v)) == UINT32_C(0));
        }

        {
            const uint32_t pair2[2] = { UINT32_C(0xAABBCCDD), UINT32_C(0x11223344) };
            MbSimd_u32_2 v2 = mb_simd_u32_2_from_array(pair2);
            MbSimd_u8_8 b8 = mb_simd_u32_2_to_le_bytes(v2);
            CHECK(b8.lanes[0] == 0xDDu && b8.lanes[4] == 0x44u);
            CHECK(mb_simd_u32_2_eq(mb_simd_u32_2_from_le_bytes(b8), v2));
        }

        {
            const uint64_t a64[8] = {
                UINT64_C(0x0102030405060708), UINT64_C(0x1112131415161718),
                UINT64_C(0x2122232425262728), UINT64_C(0x3132333435363738),
                UINT64_C(0x4142434445464748), UINT64_C(0x5152535455565758),
                UINT64_C(0x6162636465666768), UINT64_C(0x7172737475767778)
            };
            MbSimd_u64_8 v64 = mb_simd_u64_8_from_array(a64);
            MbSimd_u8_64 le64 = mb_simd_u64_8_to_le_bytes(v64);
            MbSimd_u8_64 be64 = mb_simd_u64_8_to_be_bytes(v64);
            CHECK(le64.lanes[0] == 0x08u && be64.lanes[0] == 0x01u);
            CHECK(mb_simd_u64_8_eq(mb_simd_u64_8_from_le_bytes(le64), v64));
            CHECK(mb_simd_u64_8_eq(mb_simd_u64_8_from_be_bytes(be64), v64));
        }

        {
            const int64_t t64[2] = { INT64_C(-10), INT64_C(20) };
            const int64_t f64[2] = { INT64_C(30), INT64_C(-40) };
            MbMask_i64_2 m2 = mb_mask_i64_2_from_bitmask(UINT64_C(1));
            MbSimd_i64_2 sel = mb_mask_i64_2_select_i64(
                m2, mb_simd_i64_2_from_array(t64), mb_simd_i64_2_from_array(f64)
            );
            CHECK(sel.lanes[0] == INT64_C(-10) && sel.lanes[1] == INT64_C(-40));
            CHECK(mb_simd_i64_2_reduce_min(sel) == INT64_C(-40));
            CHECK(mb_simd_i64_2_reduce_max(sel) == INT64_C(-10));
        }
    }
}

int main(void) {
    test_construction_and_memory();
    test_lane_arithmetic_and_bitwise();
    test_rotates();
    test_masks_and_bitmask_ordering();
    test_reductions();
    test_swizzles_and_swizzle_dyn();
    test_interleave_cast_and_bytes();
    test_crate_kernels();

    (void)printf("test_runtime_simd: all %" PRIu64 " checks passed.\n", g_checks);
    return 0;
}
