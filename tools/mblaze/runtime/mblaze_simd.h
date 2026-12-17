#ifndef MBLAZE_SIMD_H
#define MBLAZE_SIMD_H

/*
 * mblaze_simd.h — Pure scalar ISO C99 runtime shim for Rust `core::simd::Simd<T, N>`
 * and `core::simd::Mask<T, N>`.
 *
 * Lane counts for the bootstrap runtime:
 *   u8/i8:     2, 4, 8, 16, 32, 64
 *   u16/i16:   2, 4, 8, 16, 32
 *   u32/i32:   2, 4, 8, 16, 32
 *   u64/i64:   2, 4, 8, 16
 *   f32:       2, 4, 8, 16
 *   f64:       2, 4, 8
 *   usize/isize: 2, 4, 8
 *
 * Masks use -1 for true and 0 for false, with lane 0 in the low bit of
 * to_bitmask. Floating-point vectors use masks of the same lane width.
 *
 * Design guarantees:
 *   - Pure ISO C99 (-std=c99 -Wall -Wextra -Werror -Wpedantic -Wconversion
 *     -Wsign-conversion -Wshadow -Wstrict-prototypes) with ASan and UBSan clean
 *     at both -O0 and -O2.
 *   - Zero ULL/LL integer suffixes (UINT64_C / INT64_C for LP64 portability).
 *   - Zero signed integer overflow UB, zero shift-width UB, zero strict-aliasing UB,
 *     zero NULL+0 memcpy UB, zero out-of-bounds lane reads.
 *   - Co-includable standalone or alongside mblaze_rt.h / mblaze_core.h /
 *     mblaze_intrinsics.h / mblaze_atomics.h / mblaze_os_shim.h with zero collisions.
 */

#include "mblaze_sys_state.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Internal trap, option, and UB-free scalar arithmetic helpers
 * ------------------------------------------------------------------------- */

typedef struct MbSimdOptUsize {
    size_t val;
    bool is_some;
} MbSimdOptUsize;

static inline void mb_simd_trap(const char *msg) {
    (void)fprintf(stderr, "mblaze simd trap: %s\n", msg != NULL ? msg : "unknown");
    abort();
}

static inline int8_t mb_simd_bits_u8_to_i8(uint8_t u) {
    int8_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int16_t mb_simd_bits_u16_to_i16(uint16_t u) {
    int16_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int32_t mb_simd_bits_u32_to_i32(uint32_t u) {
    int32_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int64_t mb_simd_bits_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint8_t mb_simd_bits_i8_to_u8(int8_t s) {
    uint8_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint16_t mb_simd_bits_i16_to_u16(int16_t s) {
    uint16_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint32_t mb_simd_bits_i32_to_u32(int32_t s) {
    uint32_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint64_t mb_simd_bits_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

/* Wrapping unsigned lane arithmetic (avoids C99 int-promotion UB on u16*u16 and shifts) */

static inline uint8_t mb_simd_add_u8(uint8_t a, uint8_t b) {
    return (uint8_t)((uint32_t)a + (uint32_t)b);
}
static inline uint16_t mb_simd_add_u16(uint16_t a, uint16_t b) {
    return (uint16_t)((uint32_t)a + (uint32_t)b);
}
static inline uint32_t mb_simd_add_u32(uint32_t a, uint32_t b) {
    return a + b;
}
static inline uint64_t mb_simd_add_u64(uint64_t a, uint64_t b) {
    return a + b;
}

static inline uint8_t mb_simd_sub_u8(uint8_t a, uint8_t b) {
    return (uint8_t)((uint32_t)a - (uint32_t)b);
}
static inline uint16_t mb_simd_sub_u16(uint16_t a, uint16_t b) {
    return (uint16_t)((uint32_t)a - (uint32_t)b);
}
static inline uint32_t mb_simd_sub_u32(uint32_t a, uint32_t b) {
    return a - b;
}
static inline uint64_t mb_simd_sub_u64(uint64_t a, uint64_t b) {
    return a - b;
}

static inline uint8_t mb_simd_mul_u8(uint8_t a, uint8_t b) {
    return (uint8_t)((uint32_t)a * (uint32_t)b);
}
static inline uint16_t mb_simd_mul_u16(uint16_t a, uint16_t b) {
    return (uint16_t)((uint32_t)a * (uint32_t)b);
}
static inline uint32_t mb_simd_mul_u32(uint32_t a, uint32_t b) {
    return a * b;
}
static inline uint64_t mb_simd_mul_u64(uint64_t a, uint64_t b) {
    return a * b;
}

static inline uint8_t mb_simd_shl_u8(uint8_t a, uint8_t b) {
    unsigned int s = (unsigned int)(b & 7u);
    return (uint8_t)(((uint32_t)a << s) & 0xFFu);
}
static inline uint16_t mb_simd_shl_u16(uint16_t a, uint16_t b) {
    unsigned int s = (unsigned int)(b & 15u);
    return (uint16_t)(((uint32_t)a << s) & 0xFFFFu);
}
static inline uint32_t mb_simd_shl_u32(uint32_t a, uint32_t b) {
    unsigned int s = (unsigned int)(b & 31u);
    return a << s;
}
static inline uint64_t mb_simd_shl_u64(uint64_t a, uint64_t b) {
    unsigned int s = (unsigned int)(b & UINT64_C(63));
    return a << s;
}

static inline uint8_t mb_simd_shr_u8(uint8_t a, uint8_t b) {
    unsigned int s = (unsigned int)(b & 7u);
    return (uint8_t)((uint32_t)a >> s);
}
static inline uint16_t mb_simd_shr_u16(uint16_t a, uint16_t b) {
    unsigned int s = (unsigned int)(b & 15u);
    return (uint16_t)((uint32_t)a >> s);
}
static inline uint32_t mb_simd_shr_u32(uint32_t a, uint32_t b) {
    unsigned int s = (unsigned int)(b & 31u);
    return a >> s;
}
static inline uint64_t mb_simd_shr_u64(uint64_t a, uint64_t b) {
    unsigned int s = (unsigned int)(b & UINT64_C(63));
    return a >> s;
}

static inline uint8_t mb_simd_rotl_u8(uint8_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 7u);
    if (r == 0u) { return x; }
    return (uint8_t)((((uint32_t)x << r) | ((uint32_t)x >> (8u - r))) & 0xFFu);
}
static inline uint16_t mb_simd_rotl_u16(uint16_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 15u);
    if (r == 0u) { return x; }
    return (uint16_t)((((uint32_t)x << r) | ((uint32_t)x >> (16u - r))) & 0xFFFFu);
}
static inline uint32_t mb_simd_rotl_u32(uint32_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 31u);
    if (r == 0u) { return x; }
    return (x << r) | (x >> (32u - r));
}
static inline uint64_t mb_simd_rotl_u64(uint64_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 63u);
    if (r == 0u) { return x; }
    return (x << r) | (x >> (64u - r));
}

static inline uint8_t mb_simd_rotr_u8(uint8_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 7u);
    if (r == 0u) { return x; }
    return (uint8_t)((((uint32_t)x >> r) | ((uint32_t)x << (8u - r))) & 0xFFu);
}
static inline uint16_t mb_simd_rotr_u16(uint16_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 15u);
    if (r == 0u) { return x; }
    return (uint16_t)((((uint32_t)x >> r) | ((uint32_t)x << (16u - r))) & 0xFFFFu);
}
static inline uint32_t mb_simd_rotr_u32(uint32_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 31u);
    if (r == 0u) { return x; }
    return (x >> r) | (x << (32u - r));
}
static inline uint64_t mb_simd_rotr_u64(uint64_t x, uint32_t shift) {
    unsigned int r = (unsigned int)(shift & 63u);
    if (r == 0u) { return x; }
    return (x >> r) | (x << (64u - r));
}

static inline uint8_t mb_simd_not_u8(uint8_t a) {
    return (uint8_t)(~(uint32_t)a);
}
static inline uint16_t mb_simd_not_u16(uint16_t a) {
    return (uint16_t)(~(uint32_t)a);
}
static inline uint32_t mb_simd_not_u32(uint32_t a) {
    return ~a;
}
static inline uint64_t mb_simd_not_u64(uint64_t a) {
    return ~a;
}

static inline uint8_t mb_simd_sadd_u8(uint8_t a, uint8_t b) {
    if (a > (uint8_t)(UINT8_MAX - b)) { return (uint8_t)UINT8_MAX; }
    return mb_simd_add_u8(a, b);
}
static inline uint16_t mb_simd_sadd_u16(uint16_t a, uint16_t b) {
    if (a > (uint16_t)(UINT16_MAX - b)) { return (uint16_t)UINT16_MAX; }
    return mb_simd_add_u16(a, b);
}
static inline uint32_t mb_simd_sadd_u32(uint32_t a, uint32_t b) {
    if (a > UINT32_MAX - b) { return UINT32_MAX; }
    return a + b;
}
static inline uint64_t mb_simd_sadd_u64(uint64_t a, uint64_t b) {
    if (a > UINT64_MAX - b) { return UINT64_MAX; }
    return a + b;
}

static inline uint8_t mb_simd_ssub_u8(uint8_t a, uint8_t b) {
    if (a < b) { return (uint8_t)0u; }
    return mb_simd_sub_u8(a, b);
}
static inline uint16_t mb_simd_ssub_u16(uint16_t a, uint16_t b) {
    if (a < b) { return (uint16_t)0u; }
    return mb_simd_sub_u16(a, b);
}
static inline uint32_t mb_simd_ssub_u32(uint32_t a, uint32_t b) {
    if (a < b) { return UINT32_C(0); }
    return a - b;
}
static inline uint64_t mb_simd_ssub_u64(uint64_t a, uint64_t b) {
    if (a < b) { return UINT64_C(0); }
    return a - b;
}

/* Wrapping & saturating signed lane arithmetic (zero signed overflow or shift UB) */

static inline int8_t mb_simd_add_i8(int8_t a, int8_t b) {
    return mb_simd_bits_u8_to_i8(mb_simd_add_u8(mb_simd_bits_i8_to_u8(a), mb_simd_bits_i8_to_u8(b)));
}
static inline int16_t mb_simd_add_i16(int16_t a, int16_t b) {
    return mb_simd_bits_u16_to_i16(mb_simd_add_u16(mb_simd_bits_i16_to_u16(a), mb_simd_bits_i16_to_u16(b)));
}
static inline int32_t mb_simd_add_i32(int32_t a, int32_t b) {
    return mb_simd_bits_u32_to_i32(mb_simd_bits_i32_to_u32(a) + mb_simd_bits_i32_to_u32(b));
}
static inline int64_t mb_simd_add_i64(int64_t a, int64_t b) {
    return mb_simd_bits_u64_to_i64(mb_simd_bits_i64_to_u64(a) + mb_simd_bits_i64_to_u64(b));
}

static inline int8_t mb_simd_sub_i8(int8_t a, int8_t b) {
    return mb_simd_bits_u8_to_i8(mb_simd_sub_u8(mb_simd_bits_i8_to_u8(a), mb_simd_bits_i8_to_u8(b)));
}
static inline int16_t mb_simd_sub_i16(int16_t a, int16_t b) {
    return mb_simd_bits_u16_to_i16(mb_simd_sub_u16(mb_simd_bits_i16_to_u16(a), mb_simd_bits_i16_to_u16(b)));
}
static inline int32_t mb_simd_sub_i32(int32_t a, int32_t b) {
    return mb_simd_bits_u32_to_i32(mb_simd_bits_i32_to_u32(a) - mb_simd_bits_i32_to_u32(b));
}
static inline int64_t mb_simd_sub_i64(int64_t a, int64_t b) {
    return mb_simd_bits_u64_to_i64(mb_simd_bits_i64_to_u64(a) - mb_simd_bits_i64_to_u64(b));
}

static inline int8_t mb_simd_mul_i8(int8_t a, int8_t b) {
    return mb_simd_bits_u8_to_i8(mb_simd_mul_u8(mb_simd_bits_i8_to_u8(a), mb_simd_bits_i8_to_u8(b)));
}
static inline int16_t mb_simd_mul_i16(int16_t a, int16_t b) {
    return mb_simd_bits_u16_to_i16(mb_simd_mul_u16(mb_simd_bits_i16_to_u16(a), mb_simd_bits_i16_to_u16(b)));
}
static inline int32_t mb_simd_mul_i32(int32_t a, int32_t b) {
    return mb_simd_bits_u32_to_i32(mb_simd_bits_i32_to_u32(a) * mb_simd_bits_i32_to_u32(b));
}
static inline int64_t mb_simd_mul_i64(int64_t a, int64_t b) {
    return mb_simd_bits_u64_to_i64(mb_simd_bits_i64_to_u64(a) * mb_simd_bits_i64_to_u64(b));
}

static inline int8_t mb_simd_neg_i8(int8_t a) {
    return mb_simd_bits_u8_to_i8(mb_simd_sub_u8(0u, mb_simd_bits_i8_to_u8(a)));
}
static inline int16_t mb_simd_neg_i16(int16_t a) {
    return mb_simd_bits_u16_to_i16(mb_simd_sub_u16(0u, mb_simd_bits_i16_to_u16(a)));
}
static inline int32_t mb_simd_neg_i32(int32_t a) {
    return mb_simd_bits_u32_to_i32(UINT32_C(0) - mb_simd_bits_i32_to_u32(a));
}
static inline int64_t mb_simd_neg_i64(int64_t a) {
    return mb_simd_bits_u64_to_i64(UINT64_C(0) - mb_simd_bits_i64_to_u64(a));
}

static inline int8_t mb_simd_abs_i8(int8_t a) {
    if (a < 0) { return mb_simd_neg_i8(a); }
    return a;
}
static inline int16_t mb_simd_abs_i16(int16_t a) {
    if (a < 0) { return mb_simd_neg_i16(a); }
    return a;
}
static inline int32_t mb_simd_abs_i32(int32_t a) {
    if (a < 0) { return mb_simd_neg_i32(a); }
    return a;
}
static inline int64_t mb_simd_abs_i64(int64_t a) {
    if (a < 0) { return mb_simd_neg_i64(a); }
    return a;
}

static inline int8_t mb_simd_shl_i8(int8_t a, int8_t b) {
    return mb_simd_bits_u8_to_i8(mb_simd_shl_u8(mb_simd_bits_i8_to_u8(a), mb_simd_bits_i8_to_u8(b)));
}
static inline int16_t mb_simd_shl_i16(int16_t a, int16_t b) {
    return mb_simd_bits_u16_to_i16(mb_simd_shl_u16(mb_simd_bits_i16_to_u16(a), mb_simd_bits_i16_to_u16(b)));
}
static inline int32_t mb_simd_shl_i32(int32_t a, int32_t b) {
    return mb_simd_bits_u32_to_i32(mb_simd_shl_u32(mb_simd_bits_i32_to_u32(a), mb_simd_bits_i32_to_u32(b)));
}
static inline int64_t mb_simd_shl_i64(int64_t a, int64_t b) {
    return mb_simd_bits_u64_to_i64(mb_simd_shl_u64(mb_simd_bits_i64_to_u64(a), mb_simd_bits_i64_to_u64(b)));
}

static inline int8_t mb_simd_shr_i8(int8_t a, int8_t b) {
    unsigned int s = (unsigned int)(mb_simd_bits_i8_to_u8(b) & 7u);
    uint8_t ua = mb_simd_bits_i8_to_u8(a);
    if (s == 0u) { return a; }
    if (a >= 0) { return mb_simd_bits_u8_to_i8((uint8_t)((uint32_t)ua >> s)); }
    return mb_simd_bits_u8_to_i8((uint8_t)(~(((uint32_t)mb_simd_not_u8(ua)) >> s) & 0xFFu));
}
static inline int16_t mb_simd_shr_i16(int16_t a, int16_t b) {
    unsigned int s = (unsigned int)(mb_simd_bits_i16_to_u16(b) & 15u);
    uint16_t ua = mb_simd_bits_i16_to_u16(a);
    if (s == 0u) { return a; }
    if (a >= 0) { return mb_simd_bits_u16_to_i16((uint16_t)((uint32_t)ua >> s)); }
    return mb_simd_bits_u16_to_i16((uint16_t)(~(((uint32_t)mb_simd_not_u16(ua)) >> s) & 0xFFFFu));
}
static inline int32_t mb_simd_shr_i32(int32_t a, int32_t b) {
    unsigned int s = (unsigned int)(mb_simd_bits_i32_to_u32(b) & 31u);
    uint32_t ua = mb_simd_bits_i32_to_u32(a);
    if (s == 0u) { return a; }
    if (a >= 0) { return mb_simd_bits_u32_to_i32(ua >> s); }
    return mb_simd_bits_u32_to_i32(~((~ua) >> s));
}
static inline int64_t mb_simd_shr_i64(int64_t a, int64_t b) {
    unsigned int s = (unsigned int)(mb_simd_bits_i64_to_u64(b) & UINT64_C(63));
    uint64_t ua = mb_simd_bits_i64_to_u64(a);
    if (s == 0u) { return a; }
    if (a >= 0) { return mb_simd_bits_u64_to_i64(ua >> s); }
    return mb_simd_bits_u64_to_i64(~((~ua) >> s));
}

static inline int8_t mb_simd_rotl_i8(int8_t a, uint32_t shift) {
    return mb_simd_bits_u8_to_i8(mb_simd_rotl_u8(mb_simd_bits_i8_to_u8(a), shift));
}
static inline int16_t mb_simd_rotl_i16(int16_t a, uint32_t shift) {
    return mb_simd_bits_u16_to_i16(mb_simd_rotl_u16(mb_simd_bits_i16_to_u16(a), shift));
}
static inline int32_t mb_simd_rotl_i32(int32_t a, uint32_t shift) {
    return mb_simd_bits_u32_to_i32(mb_simd_rotl_u32(mb_simd_bits_i32_to_u32(a), shift));
}
static inline int64_t mb_simd_rotl_i64(int64_t a, uint32_t shift) {
    return mb_simd_bits_u64_to_i64(mb_simd_rotl_u64(mb_simd_bits_i64_to_u64(a), shift));
}

static inline int8_t mb_simd_rotr_i8(int8_t a, uint32_t shift) {
    return mb_simd_bits_u8_to_i8(mb_simd_rotr_u8(mb_simd_bits_i8_to_u8(a), shift));
}
static inline int16_t mb_simd_rotr_i16(int16_t a, uint32_t shift) {
    return mb_simd_bits_u16_to_i16(mb_simd_rotr_u16(mb_simd_bits_i16_to_u16(a), shift));
}
static inline int32_t mb_simd_rotr_i32(int32_t a, uint32_t shift) {
    return mb_simd_bits_u32_to_i32(mb_simd_rotr_u32(mb_simd_bits_i32_to_u32(a), shift));
}
static inline int64_t mb_simd_rotr_i64(int64_t a, uint32_t shift) {
    return mb_simd_bits_u64_to_i64(mb_simd_rotr_u64(mb_simd_bits_i64_to_u64(a), shift));
}

static inline int8_t mb_simd_sadd_i8(int8_t a, int8_t b) {
    if (b > 0 && a > (int8_t)(INT8_MAX - b)) { return (int8_t)INT8_MAX; }
    if (b < 0 && a < (int8_t)(INT8_MIN - b)) { return (int8_t)INT8_MIN; }
    return (int8_t)(a + b);
}
static inline int16_t mb_simd_sadd_i16(int16_t a, int16_t b) {
    if (b > 0 && a > (int16_t)(INT16_MAX - b)) { return (int16_t)INT16_MAX; }
    if (b < 0 && a < (int16_t)(INT16_MIN - b)) { return (int16_t)INT16_MIN; }
    return (int16_t)(a + b);
}
static inline int32_t mb_simd_sadd_i32(int32_t a, int32_t b) {
    if (b > 0 && a > INT32_MAX - b) { return INT32_MAX; }
    if (b < 0 && a < INT32_MIN - b) { return INT32_MIN; }
    return a + b;
}
static inline int64_t mb_simd_sadd_i64(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) { return INT64_MAX; }
    if (b < 0 && a < INT64_MIN - b) { return INT64_MIN; }
    return a + b;
}

static inline int8_t mb_simd_ssub_i8(int8_t a, int8_t b) {
    if (b < 0 && a > (int8_t)(INT8_MAX + b)) { return (int8_t)INT8_MAX; }
    if (b > 0 && a < (int8_t)(INT8_MIN + b)) { return (int8_t)INT8_MIN; }
    return (int8_t)(a - b);
}
static inline int16_t mb_simd_ssub_i16(int16_t a, int16_t b) {
    if (b < 0 && a > (int16_t)(INT16_MAX + b)) { return (int16_t)INT16_MAX; }
    if (b > 0 && a < (int16_t)(INT16_MIN + b)) { return (int16_t)INT16_MIN; }
    return (int16_t)(a - b);
}
static inline int32_t mb_simd_ssub_i32(int32_t a, int32_t b) {
    if (b < 0 && a > INT32_MAX + b) { return INT32_MAX; }
    if (b > 0 && a < INT32_MIN + b) { return INT32_MIN; }
    return a - b;
}
static inline int64_t mb_simd_ssub_i64(int64_t a, int64_t b) {
    if (b < 0 && a > INT64_MAX + b) { return INT64_MAX; }
    if (b > 0 && a < INT64_MIN + b) { return INT64_MIN; }
    return a - b;
}

/* -------------------------------------------------------------------------
 * Core type declarations (vectors, pairs, and masks)
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DECLARE_FAMILY(W, N)                                            \
    typedef struct MbSimd_u##W##_##N {                                          \
        uint##W##_t lanes[N];                                                   \
    } MbSimd_u##W##_##N;                                                        \
    typedef struct MbSimdPair_u##W##_##N {                                      \
        MbSimd_u##W##_##N first;                                                \
        MbSimd_u##W##_##N second;                                               \
    } MbSimdPair_u##W##_##N;                                                    \
    typedef struct MbSimd_i##W##_##N {                                          \
        int##W##_t lanes[N];                                                    \
    } MbSimd_i##W##_##N;                                                        \
    typedef struct MbSimdPair_i##W##_##N {                                      \
        MbSimd_i##W##_##N first;                                                \
        MbSimd_i##W##_##N second;                                               \
    } MbSimdPair_i##W##_##N;                                                    \
    typedef struct MbMask_i##W##_##N {                                          \
        int##W##_t lanes[N];                                                    \
    } MbMask_i##W##_##N

MB_SIMD_DECLARE_FAMILY(8, 2);
MB_SIMD_DECLARE_FAMILY(8, 4);
MB_SIMD_DECLARE_FAMILY(8, 8);
MB_SIMD_DECLARE_FAMILY(8, 16);
MB_SIMD_DECLARE_FAMILY(8, 32);
MB_SIMD_DECLARE_FAMILY(8, 64);

MB_SIMD_DECLARE_FAMILY(16, 2);
MB_SIMD_DECLARE_FAMILY(16, 4);
MB_SIMD_DECLARE_FAMILY(16, 8);
MB_SIMD_DECLARE_FAMILY(16, 16);
MB_SIMD_DECLARE_FAMILY(16, 32);

MB_SIMD_DECLARE_FAMILY(32, 2);
MB_SIMD_DECLARE_FAMILY(32, 4);
MB_SIMD_DECLARE_FAMILY(32, 8);
MB_SIMD_DECLARE_FAMILY(32, 16);
MB_SIMD_DECLARE_FAMILY(32, 32);

MB_SIMD_DECLARE_FAMILY(64, 2);
MB_SIMD_DECLARE_FAMILY(64, 4);
MB_SIMD_DECLARE_FAMILY(64, 8);
MB_SIMD_DECLARE_FAMILY(64, 16);

#undef MB_SIMD_DECLARE_FAMILY

/* -------------------------------------------------------------------------
 * Mask operations: splat, from_array, to_array, test, set, to_bitmask,
 * from_bitmask, any, all, first_set, and, or, xor, not, eq, to_simd,
 * from_simd, select_u{W}, select_i{W}
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DEFINE_MASK(W, N)                                               \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_splat(bool val) {      \
        MbMask_i##W##_##N out;                                                  \
        int##W##_t lane = (int##W##_t)(val ? -1 : 0);                           \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = lane;                                                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_from_array(            \
        const bool arr[N]                                                       \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        if (arr == NULL) { mb_simd_trap("mask from_array: null pointer"); }     \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)(arr[i] ? -1 : 0);                       \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline void mb_mask_i##W##_##N##_to_array(                           \
        MbMask_i##W##_##N m, bool out[N]                                        \
    ) {                                                                         \
        size_t i;                                                               \
        if (out == NULL) { mb_simd_trap("mask to_array: null pointer"); }       \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out[i] = (m.lanes[i] != 0);                                         \
        }                                                                       \
    }                                                                           \
    static inline bool mb_mask_i##W##_##N##_test(                               \
        MbMask_i##W##_##N m, size_t idx                                         \
    ) {                                                                         \
        if (idx >= (size_t)(N)) { mb_simd_trap("mask test: index out of bounds"); } \
        return m.lanes[idx] != 0;                                               \
    }                                                                           \
    static inline void mb_mask_i##W##_##N##_set(                                \
        MbMask_i##W##_##N *m, size_t idx, bool val                              \
    ) {                                                                         \
        if (m == NULL) { mb_simd_trap("mask set: null pointer"); }              \
        if (idx >= (size_t)(N)) { mb_simd_trap("mask set: index out of bounds"); } \
        m->lanes[idx] = (int##W##_t)(val ? -1 : 0);                             \
    }                                                                           \
    static inline uint64_t mb_mask_i##W##_##N##_to_bitmask(                     \
        MbMask_i##W##_##N m                                                     \
    ) {                                                                         \
        uint64_t bits = UINT64_C(0);                                            \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) {                                              \
                bits |= (UINT64_C(1) << (unsigned int)i);                       \
            }                                                                   \
        }                                                                       \
        return bits;                                                            \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_from_bitmask(          \
        uint64_t bitmask                                                        \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            bool set = ((bitmask >> (unsigned int)i) & UINT64_C(1)) != UINT64_C(0); \
            out.lanes[i] = (int##W##_t)(set ? -1 : 0);                          \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_mask_i##W##_##N##_any(MbMask_i##W##_##N m) {          \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) { return true; }                               \
        }                                                                       \
        return false;                                                           \
    }                                                                           \
    static inline bool mb_mask_i##W##_##N##_all(MbMask_i##W##_##N m) {          \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] == 0) { return false; }                              \
        }                                                                       \
        return true;                                                            \
    }                                                                           \
    static inline MbSimdOptUsize mb_mask_i##W##_##N##_first_set(                \
        MbMask_i##W##_##N m                                                     \
    ) {                                                                         \
        MbSimdOptUsize res = { 0u, false };                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) {                                              \
                res.val = i;                                                    \
                res.is_some = true;                                             \
                return res;                                                     \
            }                                                                   \
        }                                                                       \
        return res;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_and(                   \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] != 0 && b.lanes[i] != 0) ? -1 : 0); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_or(                    \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] != 0 || b.lanes[i] != 0) ? -1 : 0); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_xor(                   \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            bool ta = (a.lanes[i] != 0);                                        \
            bool tb = (b.lanes[i] != 0);                                        \
            out.lanes[i] = (int##W##_t)((ta != tb) ? -1 : 0);                   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_not(                   \
        MbMask_i##W##_##N a                                                     \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] != 0) ? 0 : -1);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_mask_i##W##_##N##_eq(                                 \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                                \
    ) {                                                                         \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if ((a.lanes[i] != 0) != (b.lanes[i] != 0)) { return false; }       \
        }                                                                       \
        return true;                                                            \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_mask_i##W##_##N##_to_simd(               \
        MbMask_i##W##_##N m                                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((m.lanes[i] != 0) ? -1 : 0);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_from_simd(             \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((v.lanes[i] != 0) ? -1 : 0);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_mask_i##W##_##N##_select_u##W(           \
        MbMask_i##W##_##N m,                                                    \
        MbSimd_u##W##_##N true_vals,                                            \
        MbSimd_u##W##_##N false_vals                                            \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)((m.lanes[i] != 0)                      \
                ? true_vals.lanes[i] : false_vals.lanes[i]);                    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_mask_i##W##_##N##_select_i##W(           \
        MbMask_i##W##_##N m,                                                    \
        MbSimd_i##W##_##N true_vals,                                            \
        MbSimd_i##W##_##N false_vals                                            \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((m.lanes[i] != 0)                       \
                ? true_vals.lanes[i] : false_vals.lanes[i]);                    \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_MASK(8, 2)
MB_SIMD_DEFINE_MASK(8, 4)
MB_SIMD_DEFINE_MASK(8, 8)
MB_SIMD_DEFINE_MASK(8, 16)
MB_SIMD_DEFINE_MASK(8, 32)
MB_SIMD_DEFINE_MASK(8, 64)

MB_SIMD_DEFINE_MASK(16, 2)
MB_SIMD_DEFINE_MASK(16, 4)
MB_SIMD_DEFINE_MASK(16, 8)
MB_SIMD_DEFINE_MASK(16, 16)
MB_SIMD_DEFINE_MASK(16, 32)

MB_SIMD_DEFINE_MASK(32, 2)
MB_SIMD_DEFINE_MASK(32, 4)
MB_SIMD_DEFINE_MASK(32, 8)
MB_SIMD_DEFINE_MASK(32, 16)
MB_SIMD_DEFINE_MASK(32, 32)

MB_SIMD_DEFINE_MASK(64, 2)
MB_SIMD_DEFINE_MASK(64, 4)
MB_SIMD_DEFINE_MASK(64, 8)
MB_SIMD_DEFINE_MASK(64, 16)

#undef MB_SIMD_DEFINE_MASK

/* -------------------------------------------------------------------------
 * Unsigned SIMD vector operations
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DEFINE_UINT(W, N)                                               \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_splat(uint##W##_t v) { \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) { out.lanes[i] = v; }                \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_from_array(            \
        const uint##W##_t arr[N]                                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        if (arr == NULL) { mb_simd_trap("from_array: null pointer"); }          \
        memcpy(out.lanes, arr, sizeof(out.lanes));                              \
        return out;                                                             \
    }                                                                           \
    static inline void mb_simd_u##W##_##N##_to_array(                           \
        MbSimd_u##W##_##N v, uint##W##_t out[N]                                 \
    ) {                                                                         \
        if (out == NULL) { mb_simd_trap("to_array: null pointer"); }            \
        memcpy(out, v.lanes, sizeof(v.lanes));                                  \
    }                                                                           \
    static inline const uint##W##_t *mb_simd_u##W##_##N##_as_array(             \
        const MbSimd_u##W##_##N *v                                              \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("as_array: null pointer"); }              \
        return v->lanes;                                                        \
    }                                                                           \
    static inline uint##W##_t *mb_simd_u##W##_##N##_as_mut_array(               \
        MbSimd_u##W##_##N *v                                                    \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("as_mut_array: null pointer"); }          \
        return v->lanes;                                                        \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_from_slice(            \
        const uint##W##_t *ptr, size_t len                                      \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        if (len < (size_t)(N) || ptr == NULL) {                                 \
            mb_simd_trap("from_slice: slice shorter than lane count");          \
        }                                                                       \
        memcpy(out.lanes, ptr, sizeof(out.lanes));                              \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_load_or_default(       \
        const uint##W##_t *ptr, size_t len                                      \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t count = (len < (size_t)(N)) ? len : (size_t)(N);                 \
        memset(out.lanes, 0, sizeof(out.lanes));                                \
        if (count > 0u) {                                                       \
            if (ptr == NULL) { mb_simd_trap("load_or_default: null pointer"); } \
            memcpy(out.lanes, ptr, count * sizeof(uint##W##_t));                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_load_or(               \
        const uint##W##_t *ptr, size_t len, MbSimd_u##W##_##N def               \
    ) {                                                                         \
        MbSimd_u##W##_##N out = def;                                            \
        size_t count = (len < (size_t)(N)) ? len : (size_t)(N);                 \
        if (count > 0u) {                                                       \
            if (ptr == NULL) { mb_simd_trap("load_or: null pointer"); }         \
            memcpy(out.lanes, ptr, count * sizeof(uint##W##_t));                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline void mb_simd_u##W##_##N##_copy_to_slice(                      \
        MbSimd_u##W##_##N v, uint##W##_t *ptr, size_t len                       \
    ) {                                                                         \
        if (len < (size_t)(N) || ptr == NULL) {                                 \
            mb_simd_trap("copy_to_slice: slice shorter than lane count");       \
        }                                                                       \
        memcpy(ptr, v.lanes, sizeof(v.lanes));                                  \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_get(                         \
        MbSimd_u##W##_##N v, size_t idx                                         \
    ) {                                                                         \
        if (idx >= (size_t)(N)) { mb_simd_trap("get: lane index out of bounds"); } \
        return v.lanes[idx];                                                    \
    }                                                                           \
    static inline void mb_simd_u##W##_##N##_set(                                \
        MbSimd_u##W##_##N *v, size_t idx, uint##W##_t val                       \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("set: null pointer"); }                   \
        if (idx >= (size_t)(N)) { mb_simd_trap("set: lane index out of bounds"); } \
        v->lanes[idx] = val;                                                    \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_add(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_add_u##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_sub(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_sub_u##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_mul(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_mul_u##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_and(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)(a.lanes[i] & b.lanes[i]);              \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_or(                    \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)(a.lanes[i] | b.lanes[i]);              \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_xor(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)(a.lanes[i] ^ b.lanes[i]);              \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_not(                   \
        MbSimd_u##W##_##N a                                                     \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_not_u##W(a.lanes[i]);                        \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_shl(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shl_u##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_shr(                   \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shr_u##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_shl_scalar(            \
        MbSimd_u##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        uint##W##_t s = (uint##W##_t)shift;                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shl_u##W(a.lanes[i], s);                     \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_shr_scalar(            \
        MbSimd_u##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        uint##W##_t s = (uint##W##_t)shift;                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shr_u##W(a.lanes[i], s);                     \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_left(           \
        MbSimd_u##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotl_u##W(a.lanes[i], shift);                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_right(          \
        MbSimd_u##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotr_u##W(a.lanes[i], shift);                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_left_vec(       \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N shifts                           \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotl_u##W(a.lanes[i], (uint32_t)shifts.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_right_vec(      \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N shifts                           \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotr_u##W(a.lanes[i], (uint32_t)shifts.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_saturating_add(        \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_sadd_u##W(a.lanes[i], b.lanes[i]);           \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_saturating_sub(        \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_ssub_u##W(a.lanes[i], b.lanes[i]);           \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_simd_min(              \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)((a.lanes[i] < b.lanes[i]) ? a.lanes[i] : b.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_simd_max(              \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##W##_t)((a.lanes[i] > b.lanes[i]) ? a.lanes[i] : b.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_eq(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] == b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_ne(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] != b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_lt(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] < b.lanes[i]) ? -1 : 0);    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_le(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] <= b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_gt(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] > b.lanes[i]) ? -1 : 0);    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_u##W##_##N##_simd_ge(               \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] >= b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_simd_u##W##_##N##_eq(                                 \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        return memcmp(a.lanes, b.lanes, sizeof(a.lanes)) == 0;                  \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_sum(                  \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = (uint##W##_t)0u;                                      \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            acc = mb_simd_add_u##W(acc, v.lanes[i]);                            \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_or(                   \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = v.lanes[0];                                           \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc | v.lanes[i]);                              \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_and(                  \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = v.lanes[0];                                           \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc & v.lanes[i]);                              \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_xor(                  \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = v.lanes[0];                                           \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc ^ v.lanes[i]);                              \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_min(                  \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = v.lanes[0];                                           \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            if (v.lanes[i] < acc) { acc = v.lanes[i]; }                         \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline uint##W##_t mb_simd_u##W##_##N##_reduce_max(                  \
        MbSimd_u##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = v.lanes[0];                                           \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            if (v.lanes[i] > acc) { acc = v.lanes[i]; }                         \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline MbSimdPair_u##W##_##N mb_simd_u##W##_##N##_interleave(        \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimdPair_u##W##_##N pair;                                             \
        size_t half = (size_t)(N) / 2u;                                         \
        size_t k;                                                               \
        for (k = 0u; k < half; ++k) {                                           \
            pair.first.lanes[2u * k] = a.lanes[k];                              \
            pair.first.lanes[2u * k + 1u] = b.lanes[k];                         \
            pair.second.lanes[2u * k] = a.lanes[half + k];                      \
            pair.second.lanes[2u * k + 1u] = b.lanes[half + k];                 \
        }                                                                       \
        return pair;                                                            \
    }                                                                           \
    static inline MbSimdPair_u##W##_##N mb_simd_u##W##_##N##_deinterleave(      \
        MbSimd_u##W##_##N a, MbSimd_u##W##_##N b                                \
    ) {                                                                         \
        MbSimdPair_u##W##_##N pair;                                             \
        size_t half = (size_t)(N) / 2u;                                         \
        size_t k;                                                               \
        for (k = 0u; k < half; ++k) {                                           \
            pair.first.lanes[k] = a.lanes[2u * k];                              \
            pair.second.lanes[k] = a.lanes[2u * k + 1u];                        \
            pair.first.lanes[half + k] = b.lanes[2u * k];                       \
            pair.second.lanes[half + k] = b.lanes[2u * k + 1u];                 \
        }                                                                       \
        return pair;                                                            \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_elements_left(  \
        MbSimd_u##W##_##N v, size_t offset                                      \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t shift = offset % (size_t)(N);                                    \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = v.lanes[(i + shift) % (size_t)(N)];                  \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_rotate_elements_right( \
        MbSimd_u##W##_##N v, size_t offset                                      \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t shift = offset % (size_t)(N);                                    \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = v.lanes[(i + (size_t)(N) - shift) % (size_t)(N)];    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_swizzle(               \
        MbSimd_u##W##_##N v, const size_t indices[N]                            \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        if (indices == NULL) { mb_simd_trap("swizzle: null indices"); }         \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            size_t idx = indices[i];                                            \
            if (idx >= (size_t)(N)) {                                           \
                mb_simd_trap("swizzle: lane index out of bounds");              \
            }                                                                   \
            out.lanes[i] = v.lanes[idx];                                        \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u##W##_##N mb_simd_u##W##_##N##_concat_swizzle(        \
        MbSimd_u##W##_##N first,                                                \
        MbSimd_u##W##_##N second,                                               \
        const size_t indices[N]                                                 \
    ) {                                                                         \
        MbSimd_u##W##_##N out;                                                  \
        size_t i;                                                               \
        if (indices == NULL) { mb_simd_trap("concat_swizzle: null indices"); }  \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            size_t idx = indices[i];                                            \
            if (idx < (size_t)(N)) {                                            \
                out.lanes[i] = first.lanes[idx];                                \
            } else if (idx < (size_t)(N) * 2u) {                                \
                out.lanes[i] = second.lanes[idx - (size_t)(N)];                 \
            } else {                                                            \
                mb_simd_trap("concat_swizzle: lane index out of bounds");       \
            }                                                                   \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_UINT(8, 2)
MB_SIMD_DEFINE_UINT(8, 4)
MB_SIMD_DEFINE_UINT(8, 8)
MB_SIMD_DEFINE_UINT(8, 16)
MB_SIMD_DEFINE_UINT(8, 32)
MB_SIMD_DEFINE_UINT(8, 64)

MB_SIMD_DEFINE_UINT(16, 2)
MB_SIMD_DEFINE_UINT(16, 4)
MB_SIMD_DEFINE_UINT(16, 8)
MB_SIMD_DEFINE_UINT(16, 16)
MB_SIMD_DEFINE_UINT(16, 32)

MB_SIMD_DEFINE_UINT(32, 2)
MB_SIMD_DEFINE_UINT(32, 4)
MB_SIMD_DEFINE_UINT(32, 8)
MB_SIMD_DEFINE_UINT(32, 16)
MB_SIMD_DEFINE_UINT(32, 32)

MB_SIMD_DEFINE_UINT(64, 2)
MB_SIMD_DEFINE_UINT(64, 4)
MB_SIMD_DEFINE_UINT(64, 8)
MB_SIMD_DEFINE_UINT(64, 16)

#undef MB_SIMD_DEFINE_UINT

/* -------------------------------------------------------------------------
 * Dynamic byte-table lookup: Simd<u8, N>::swizzle_dyn (OOB indices yield 0)
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DEFINE_SWIZZLE_DYN(N)                                           \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_swizzle_dyn(                   \
        MbSimd_u8_##N table, MbSimd_u8_##N idxs                                 \
    ) {                                                                         \
        MbSimd_u8_##N out;                                                      \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint8_t idx = idxs.lanes[i];                                        \
            out.lanes[i] = (uint8_t)(((size_t)idx < (size_t)(N))                \
                ? table.lanes[idx] : 0u);                                       \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_SWIZZLE_DYN(4)
MB_SIMD_DEFINE_SWIZZLE_DYN(8)
MB_SIMD_DEFINE_SWIZZLE_DYN(16)
MB_SIMD_DEFINE_SWIZZLE_DYN(32)
MB_SIMD_DEFINE_SWIZZLE_DYN(64)

#undef MB_SIMD_DEFINE_SWIZZLE_DYN

/* -------------------------------------------------------------------------
 * Signed SIMD vector operations (mirrors Mask::to_simd and SimdInt)
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DEFINE_SINT(W, N)                                               \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_splat(int##W##_t v) {  \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) { out.lanes[i] = v; }                \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_from_array(            \
        const int##W##_t arr[N]                                                 \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        if (arr == NULL) { mb_simd_trap("from_array: null pointer"); }          \
        memcpy(out.lanes, arr, sizeof(out.lanes));                              \
        return out;                                                             \
    }                                                                           \
    static inline void mb_simd_i##W##_##N##_to_array(                           \
        MbSimd_i##W##_##N v, int##W##_t out[N]                                  \
    ) {                                                                         \
        if (out == NULL) { mb_simd_trap("to_array: null pointer"); }            \
        memcpy(out, v.lanes, sizeof(v.lanes));                                  \
    }                                                                           \
    static inline const int##W##_t *mb_simd_i##W##_##N##_as_array(              \
        const MbSimd_i##W##_##N *v                                              \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("as_array: null pointer"); }              \
        return v->lanes;                                                        \
    }                                                                           \
    static inline int##W##_t *mb_simd_i##W##_##N##_as_mut_array(                \
        MbSimd_i##W##_##N *v                                                    \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("as_mut_array: null pointer"); }          \
        return v->lanes;                                                        \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_from_slice(            \
        const int##W##_t *ptr, size_t len                                       \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        if (len < (size_t)(N) || ptr == NULL) {                                 \
            mb_simd_trap("from_slice: slice shorter than lane count");          \
        }                                                                       \
        memcpy(out.lanes, ptr, sizeof(out.lanes));                              \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_load_or_default(       \
        const int##W##_t *ptr, size_t len                                       \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t count = (len < (size_t)(N)) ? len : (size_t)(N);                 \
        memset(out.lanes, 0, sizeof(out.lanes));                                \
        if (count > 0u) {                                                       \
            if (ptr == NULL) { mb_simd_trap("load_or_default: null pointer"); } \
            memcpy(out.lanes, ptr, count * sizeof(int##W##_t));                 \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_load_or(               \
        const int##W##_t *ptr, size_t len, MbSimd_i##W##_##N def                \
    ) {                                                                         \
        MbSimd_i##W##_##N out = def;                                            \
        size_t count = (len < (size_t)(N)) ? len : (size_t)(N);                 \
        if (count > 0u) {                                                       \
            if (ptr == NULL) { mb_simd_trap("load_or: null pointer"); }         \
            memcpy(out.lanes, ptr, count * sizeof(int##W##_t));                 \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline void mb_simd_i##W##_##N##_copy_to_slice(                      \
        MbSimd_i##W##_##N v, int##W##_t *ptr, size_t len                        \
    ) {                                                                         \
        if (len < (size_t)(N) || ptr == NULL) {                                 \
            mb_simd_trap("copy_to_slice: slice shorter than lane count");       \
        }                                                                       \
        memcpy(ptr, v.lanes, sizeof(v.lanes));                                  \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_get(                          \
        MbSimd_i##W##_##N v, size_t idx                                         \
    ) {                                                                         \
        if (idx >= (size_t)(N)) { mb_simd_trap("get: lane index out of bounds"); } \
        return v.lanes[idx];                                                    \
    }                                                                           \
    static inline void mb_simd_i##W##_##N##_set(                                \
        MbSimd_i##W##_##N *v, size_t idx, int##W##_t val                        \
    ) {                                                                         \
        if (v == NULL) { mb_simd_trap("set: null pointer"); }                   \
        if (idx >= (size_t)(N)) { mb_simd_trap("set: lane index out of bounds"); } \
        v->lanes[idx] = val;                                                    \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_add(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_add_i##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_sub(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_sub_i##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_mul(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_mul_i##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_neg(                   \
        MbSimd_i##W##_##N a                                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_neg_i##W(a.lanes[i]);                        \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_abs(                   \
        MbSimd_i##W##_##N a                                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_abs_i##W(a.lanes[i]);                        \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_and(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##W##_t ua = mb_simd_bits_i##W##_to_u##W(a.lanes[i]);           \
            uint##W##_t ub = mb_simd_bits_i##W##_to_u##W(b.lanes[i]);           \
            out.lanes[i] = mb_simd_bits_u##W##_to_i##W((uint##W##_t)(ua & ub)); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_or(                    \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##W##_t ua = mb_simd_bits_i##W##_to_u##W(a.lanes[i]);           \
            uint##W##_t ub = mb_simd_bits_i##W##_to_u##W(b.lanes[i]);           \
            out.lanes[i] = mb_simd_bits_u##W##_to_i##W((uint##W##_t)(ua | ub)); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_xor(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##W##_t ua = mb_simd_bits_i##W##_to_u##W(a.lanes[i]);           \
            uint##W##_t ub = mb_simd_bits_i##W##_to_u##W(b.lanes[i]);           \
            out.lanes[i] = mb_simd_bits_u##W##_to_i##W((uint##W##_t)(ua ^ ub)); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_not(                   \
        MbSimd_i##W##_##N a                                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##W##_t ua = mb_simd_bits_i##W##_to_u##W(a.lanes[i]);           \
            out.lanes[i] = mb_simd_bits_u##W##_to_i##W(mb_simd_not_u##W(ua));   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_shl(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shl_i##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_shr(                   \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shr_i##W(a.lanes[i], b.lanes[i]);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_shl_scalar(            \
        MbSimd_i##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        int##W##_t s = mb_simd_bits_u##W##_to_i##W((uint##W##_t)shift);         \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shl_i##W(a.lanes[i], s);                     \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_shr_scalar(            \
        MbSimd_i##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        int##W##_t s = mb_simd_bits_u##W##_to_i##W((uint##W##_t)shift);         \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_shr_i##W(a.lanes[i], s);                     \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_left(           \
        MbSimd_i##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotl_i##W(a.lanes[i], shift);                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_right(          \
        MbSimd_i##W##_##N a, uint32_t shift                                     \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_rotr_i##W(a.lanes[i], shift);                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_left_vec(       \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N shifts                           \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t s = (uint32_t)mb_simd_bits_i##W##_to_u##W(shifts.lanes[i]); \
            out.lanes[i] = mb_simd_rotl_i##W(a.lanes[i], s);                    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_right_vec(      \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N shifts                           \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t s = (uint32_t)mb_simd_bits_i##W##_to_u##W(shifts.lanes[i]); \
            out.lanes[i] = mb_simd_rotr_i##W(a.lanes[i], s);                    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_saturating_add(        \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_sadd_i##W(a.lanes[i], b.lanes[i]);           \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_saturating_sub(        \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = mb_simd_ssub_i##W(a.lanes[i], b.lanes[i]);           \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_simd_min(              \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] < b.lanes[i]) ? a.lanes[i] : b.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_simd_max(              \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] > b.lanes[i]) ? a.lanes[i] : b.lanes[i]); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_eq(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] == b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_ne(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] != b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_lt(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] < b.lanes[i]) ? -1 : 0);    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_le(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] <= b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_gt(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] > b.lanes[i]) ? -1 : 0);    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_i##W##_##N mb_simd_i##W##_##N##_simd_ge(               \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbMask_i##W##_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (int##W##_t)((a.lanes[i] >= b.lanes[i]) ? -1 : 0);   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_simd_i##W##_##N##_eq(                                 \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        return memcmp(a.lanes, b.lanes, sizeof(a.lanes)) == 0;                  \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_sum(                   \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        int##W##_t acc = (int##W##_t)0;                                         \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            acc = mb_simd_add_i##W(acc, v.lanes[i]);                            \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_or(                    \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = mb_simd_bits_i##W##_to_u##W(v.lanes[0]);              \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc | mb_simd_bits_i##W##_to_u##W(v.lanes[i])); \
        }                                                                       \
        return mb_simd_bits_u##W##_to_i##W(acc);                                \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_and(                   \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = mb_simd_bits_i##W##_to_u##W(v.lanes[0]);              \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc & mb_simd_bits_i##W##_to_u##W(v.lanes[i])); \
        }                                                                       \
        return mb_simd_bits_u##W##_to_i##W(acc);                                \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_xor(                   \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        uint##W##_t acc = mb_simd_bits_i##W##_to_u##W(v.lanes[0]);              \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            acc = (uint##W##_t)(acc ^ mb_simd_bits_i##W##_to_u##W(v.lanes[i])); \
        }                                                                       \
        return mb_simd_bits_u##W##_to_i##W(acc);                                \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_min(                   \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        int##W##_t acc = v.lanes[0];                                            \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            if (v.lanes[i] < acc) { acc = v.lanes[i]; }                         \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline int##W##_t mb_simd_i##W##_##N##_reduce_max(                   \
        MbSimd_i##W##_##N v                                                     \
    ) {                                                                         \
        int##W##_t acc = v.lanes[0];                                            \
        size_t i;                                                               \
        for (i = 1u; i < (size_t)(N); ++i) {                                    \
            if (v.lanes[i] > acc) { acc = v.lanes[i]; }                         \
        }                                                                       \
        return acc;                                                             \
    }                                                                           \
    static inline MbSimdPair_i##W##_##N mb_simd_i##W##_##N##_interleave(        \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimdPair_i##W##_##N pair;                                             \
        size_t half = (size_t)(N) / 2u;                                         \
        size_t k;                                                               \
        for (k = 0u; k < half; ++k) {                                           \
            pair.first.lanes[2u * k] = a.lanes[k];                              \
            pair.first.lanes[2u * k + 1u] = b.lanes[k];                         \
            pair.second.lanes[2u * k] = a.lanes[half + k];                      \
            pair.second.lanes[2u * k + 1u] = b.lanes[half + k];                 \
        }                                                                       \
        return pair;                                                            \
    }                                                                           \
    static inline MbSimdPair_i##W##_##N mb_simd_i##W##_##N##_deinterleave(      \
        MbSimd_i##W##_##N a, MbSimd_i##W##_##N b                                \
    ) {                                                                         \
        MbSimdPair_i##W##_##N pair;                                             \
        size_t half = (size_t)(N) / 2u;                                         \
        size_t k;                                                               \
        for (k = 0u; k < half; ++k) {                                           \
            pair.first.lanes[k] = a.lanes[2u * k];                              \
            pair.second.lanes[k] = a.lanes[2u * k + 1u];                        \
            pair.first.lanes[half + k] = b.lanes[2u * k];                       \
            pair.second.lanes[half + k] = b.lanes[2u * k + 1u];                 \
        }                                                                       \
        return pair;                                                            \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_elements_left(  \
        MbSimd_i##W##_##N v, size_t offset                                      \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t shift = offset % (size_t)(N);                                    \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = v.lanes[(i + shift) % (size_t)(N)];                  \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_rotate_elements_right( \
        MbSimd_i##W##_##N v, size_t offset                                      \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t shift = offset % (size_t)(N);                                    \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = v.lanes[(i + (size_t)(N) - shift) % (size_t)(N)];    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_swizzle(               \
        MbSimd_i##W##_##N v, const size_t indices[N]                            \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        if (indices == NULL) { mb_simd_trap("swizzle: null indices"); }         \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            size_t idx = indices[i];                                            \
            if (idx >= (size_t)(N)) {                                           \
                mb_simd_trap("swizzle: lane index out of bounds");              \
            }                                                                   \
            out.lanes[i] = v.lanes[idx];                                        \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_concat_swizzle(        \
        MbSimd_i##W##_##N first,                                                \
        MbSimd_i##W##_##N second,                                               \
        const size_t indices[N]                                                 \
    ) {                                                                         \
        MbSimd_i##W##_##N out;                                                  \
        size_t i;                                                               \
        if (indices == NULL) { mb_simd_trap("concat_swizzle: null indices"); }  \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            size_t idx = indices[i];                                            \
            if (idx < (size_t)(N)) {                                            \
                out.lanes[i] = first.lanes[idx];                                \
            } else if (idx < (size_t)(N) * 2u) {                                \
                out.lanes[i] = second.lanes[idx - (size_t)(N)];                 \
            } else {                                                            \
                mb_simd_trap("concat_swizzle: lane index out of bounds");       \
            }                                                                   \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_SINT(8, 2)
MB_SIMD_DEFINE_SINT(8, 4)
MB_SIMD_DEFINE_SINT(8, 8)
MB_SIMD_DEFINE_SINT(8, 16)
MB_SIMD_DEFINE_SINT(8, 32)
MB_SIMD_DEFINE_SINT(8, 64)

MB_SIMD_DEFINE_SINT(16, 2)
MB_SIMD_DEFINE_SINT(16, 4)
MB_SIMD_DEFINE_SINT(16, 8)
MB_SIMD_DEFINE_SINT(16, 16)
MB_SIMD_DEFINE_SINT(16, 32)

MB_SIMD_DEFINE_SINT(32, 2)
MB_SIMD_DEFINE_SINT(32, 4)
MB_SIMD_DEFINE_SINT(32, 8)
MB_SIMD_DEFINE_SINT(32, 16)
MB_SIMD_DEFINE_SINT(32, 32)

MB_SIMD_DEFINE_SINT(64, 2)
MB_SIMD_DEFINE_SINT(64, 4)
MB_SIMD_DEFINE_SINT(64, 8)
MB_SIMD_DEFINE_SINT(64, 16)

#undef MB_SIMD_DEFINE_SINT

/* -------------------------------------------------------------------------
 * `simd_swizzle!` inline-index convenience macros (ISO C99 compound literals)
 * ------------------------------------------------------------------------- */

#define MB_SIMD_SWIZZLE(ty, n, vec, ...) \
    mb_simd_##ty##_##n##_swizzle((vec), (const size_t[n]){ __VA_ARGS__ })

#define MB_SIMD_CONCAT_SWIZZLE(ty, n, first, second, ...) \
    mb_simd_##ty##_##n##_concat_swizzle((first), (second), (const size_t[n]){ __VA_ARGS__ })

/* -------------------------------------------------------------------------
 * `core::simd::ToBytes`: to_ne_bytes / from_ne_bytes / to_le_bytes /
 * from_le_bytes / to_be_bytes / from_be_bytes
 * ------------------------------------------------------------------------- */

#define MB_SIMD_DEFINE_BYTES_U16(N, BN)                                         \
    static inline MbSimd_u8_##BN mb_simd_u16_##N##_to_ne_bytes(                 \
        MbSimd_u16_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        memcpy(out.lanes, v.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u16_##N mb_simd_u16_##N##_from_ne_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u16_##N out;                                                     \
        memcpy(out.lanes, b.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u16_##N##_to_le_bytes(                 \
        MbSimd_u16_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t w = (uint32_t)v.lanes[i];                                  \
            out.lanes[2u * i + 0u] = (uint8_t)(w & 0xFFu);                      \
            out.lanes[2u * i + 1u] = (uint8_t)((w >> 8u) & 0xFFu);              \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u16_##N mb_simd_u16_##N##_from_le_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u16_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t lo = (uint32_t)b.lanes[2u * i + 0u];                       \
            uint32_t hi = (uint32_t)b.lanes[2u * i + 1u];                       \
            out.lanes[i] = (uint16_t)(lo | (hi << 8u));                         \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u16_##N##_to_be_bytes(                 \
        MbSimd_u16_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t w = (uint32_t)v.lanes[i];                                  \
            out.lanes[2u * i + 0u] = (uint8_t)((w >> 8u) & 0xFFu);              \
            out.lanes[2u * i + 1u] = (uint8_t)(w & 0xFFu);                      \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u16_##N mb_simd_u16_##N##_from_be_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u16_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t hi = (uint32_t)b.lanes[2u * i + 0u];                       \
            uint32_t lo = (uint32_t)b.lanes[2u * i + 1u];                       \
            out.lanes[i] = (uint16_t)((hi << 8u) | lo);                         \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_DEFINE_BYTES_U32(N, BN)                                         \
    static inline MbSimd_u8_##BN mb_simd_u32_##N##_to_ne_bytes(                 \
        MbSimd_u32_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        memcpy(out.lanes, v.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u32_##N mb_simd_u32_##N##_from_ne_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u32_##N out;                                                     \
        memcpy(out.lanes, b.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u32_##N##_to_le_bytes(                 \
        MbSimd_u32_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t w = v.lanes[i];                                            \
            out.lanes[4u * i + 0u] = (uint8_t)(w & 0xFFu);                      \
            out.lanes[4u * i + 1u] = (uint8_t)((w >> 8u) & 0xFFu);              \
            out.lanes[4u * i + 2u] = (uint8_t)((w >> 16u) & 0xFFu);             \
            out.lanes[4u * i + 3u] = (uint8_t)((w >> 24u) & 0xFFu);             \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u32_##N mb_simd_u32_##N##_from_le_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u32_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] =                                                      \
                ((uint32_t)b.lanes[4u * i + 0u])                                \
                | ((uint32_t)b.lanes[4u * i + 1u] << 8u)                        \
                | ((uint32_t)b.lanes[4u * i + 2u] << 16u)                       \
                | ((uint32_t)b.lanes[4u * i + 3u] << 24u);                      \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u32_##N##_to_be_bytes(                 \
        MbSimd_u32_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint32_t w = v.lanes[i];                                            \
            out.lanes[4u * i + 0u] = (uint8_t)((w >> 24u) & 0xFFu);             \
            out.lanes[4u * i + 1u] = (uint8_t)((w >> 16u) & 0xFFu);             \
            out.lanes[4u * i + 2u] = (uint8_t)((w >> 8u) & 0xFFu);              \
            out.lanes[4u * i + 3u] = (uint8_t)(w & 0xFFu);                      \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u32_##N mb_simd_u32_##N##_from_be_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u32_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] =                                                      \
                ((uint32_t)b.lanes[4u * i + 0u] << 24u)                         \
                | ((uint32_t)b.lanes[4u * i + 1u] << 16u)                       \
                | ((uint32_t)b.lanes[4u * i + 2u] << 8u)                        \
                | ((uint32_t)b.lanes[4u * i + 3u]);                             \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_DEFINE_BYTES_U64(N, BN)                                         \
    static inline MbSimd_u8_##BN mb_simd_u64_##N##_to_ne_bytes(                 \
        MbSimd_u64_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        memcpy(out.lanes, v.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u64_##N mb_simd_u64_##N##_from_ne_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u64_##N out;                                                     \
        memcpy(out.lanes, b.lanes, sizeof(out.lanes));                          \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u64_##N##_to_le_bytes(                 \
        MbSimd_u64_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint64_t w = v.lanes[i];                                            \
            out.lanes[8u * i + 0u] = (uint8_t)(w & UINT64_C(0xFF));             \
            out.lanes[8u * i + 1u] = (uint8_t)((w >> 8u) & UINT64_C(0xFF));     \
            out.lanes[8u * i + 2u] = (uint8_t)((w >> 16u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 3u] = (uint8_t)((w >> 24u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 4u] = (uint8_t)((w >> 32u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 5u] = (uint8_t)((w >> 40u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 6u] = (uint8_t)((w >> 48u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 7u] = (uint8_t)((w >> 56u) & UINT64_C(0xFF));    \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u64_##N mb_simd_u64_##N##_from_le_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u64_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] =                                                      \
                ((uint64_t)b.lanes[8u * i + 0u])                                \
                | ((uint64_t)b.lanes[8u * i + 1u] << 8u)                        \
                | ((uint64_t)b.lanes[8u * i + 2u] << 16u)                       \
                | ((uint64_t)b.lanes[8u * i + 3u] << 24u)                       \
                | ((uint64_t)b.lanes[8u * i + 4u] << 32u)                       \
                | ((uint64_t)b.lanes[8u * i + 5u] << 40u)                       \
                | ((uint64_t)b.lanes[8u * i + 6u] << 48u)                       \
                | ((uint64_t)b.lanes[8u * i + 7u] << 56u);                      \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u8_##BN mb_simd_u64_##N##_to_be_bytes(                 \
        MbSimd_u64_##N v                                                        \
    ) {                                                                         \
        MbSimd_u8_##BN out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint64_t w = v.lanes[i];                                            \
            out.lanes[8u * i + 0u] = (uint8_t)((w >> 56u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 1u] = (uint8_t)((w >> 48u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 2u] = (uint8_t)((w >> 40u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 3u] = (uint8_t)((w >> 32u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 4u] = (uint8_t)((w >> 24u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 5u] = (uint8_t)((w >> 16u) & UINT64_C(0xFF));    \
            out.lanes[8u * i + 6u] = (uint8_t)((w >> 8u) & UINT64_C(0xFF));     \
            out.lanes[8u * i + 7u] = (uint8_t)(w & UINT64_C(0xFF));             \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbSimd_u64_##N mb_simd_u64_##N##_from_be_bytes(               \
        MbSimd_u8_##BN b                                                        \
    ) {                                                                         \
        MbSimd_u64_##N out;                                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] =                                                      \
                ((uint64_t)b.lanes[8u * i + 0u] << 56u)                         \
                | ((uint64_t)b.lanes[8u * i + 1u] << 48u)                       \
                | ((uint64_t)b.lanes[8u * i + 2u] << 40u)                       \
                | ((uint64_t)b.lanes[8u * i + 3u] << 32u)                       \
                | ((uint64_t)b.lanes[8u * i + 4u] << 24u)                       \
                | ((uint64_t)b.lanes[8u * i + 5u] << 16u)                       \
                | ((uint64_t)b.lanes[8u * i + 6u] << 8u)                        \
                | ((uint64_t)b.lanes[8u * i + 7u]);                             \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_BYTES_U16(8, 16)
MB_SIMD_DEFINE_BYTES_U16(16, 32)
MB_SIMD_DEFINE_BYTES_U16(32, 64)

MB_SIMD_DEFINE_BYTES_U32(2, 8)
MB_SIMD_DEFINE_BYTES_U32(4, 16)
MB_SIMD_DEFINE_BYTES_U32(8, 32)
MB_SIMD_DEFINE_BYTES_U32(16, 64)

MB_SIMD_DEFINE_BYTES_U64(2, 16)
MB_SIMD_DEFINE_BYTES_U64(4, 32)
MB_SIMD_DEFINE_BYTES_U64(8, 64)

/* Byte representation of u32x32 and u64x16 (128 bytes). */
typedef struct MbSimd_u8_128 {
    uint8_t lanes[128];
} MbSimd_u8_128;

MB_SIMD_DEFINE_BYTES_U16(2, 4)
MB_SIMD_DEFINE_BYTES_U16(4, 8)
MB_SIMD_DEFINE_BYTES_U32(32, 128)
MB_SIMD_DEFINE_BYTES_U64(16, 128)

#undef MB_SIMD_DEFINE_BYTES_U16
#undef MB_SIMD_DEFINE_BYTES_U32
#undef MB_SIMD_DEFINE_BYTES_U64

/* -------------------------------------------------------------------------
 * Lane-wise `Simd::cast<Dst>()` conversions (exact Rust `as` semantics, zero UB)
 * ------------------------------------------------------------------------- */

#define MB_SIMD_CAST_UU(SW, DW, N)                                              \
    static inline MbSimd_u##DW##_##N mb_simd_cast_u##SW##_u##DW##_##N(          \
        MbSimd_u##SW##_##N v                                                    \
    ) {                                                                         \
        MbSimd_u##DW##_##N out;                                                 \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (uint##DW##_t)((uint64_t)v.lanes[i]);                \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_CAST_US(SW, DW, N)                                              \
    static inline MbSimd_i##DW##_##N mb_simd_cast_u##SW##_i##DW##_##N(          \
        MbSimd_u##SW##_##N v                                                    \
    ) {                                                                         \
        MbSimd_i##DW##_##N out;                                                 \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##DW##_t t = (uint##DW##_t)((uint64_t)v.lanes[i]);              \
            out.lanes[i] = mb_simd_bits_u##DW##_to_i##DW(t);                    \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_CAST_SU(SW, DW, N)                                              \
    static inline MbSimd_u##DW##_##N mb_simd_cast_i##SW##_u##DW##_##N(          \
        MbSimd_i##SW##_##N v                                                    \
    ) {                                                                         \
        MbSimd_u##DW##_##N out;                                                 \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint64_t u64 = (uint64_t)((int64_t)v.lanes[i]);                     \
            out.lanes[i] = (uint##DW##_t)u64;                                   \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_CAST_SS(SW, DW, N)                                              \
    static inline MbSimd_i##DW##_##N mb_simd_cast_i##SW##_i##DW##_##N(          \
        MbSimd_i##SW##_##N v                                                    \
    ) {                                                                         \
        MbSimd_i##DW##_##N out;                                                 \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            uint##DW##_t t = (uint##DW##_t)((uint64_t)((int64_t)v.lanes[i]));   \
            out.lanes[i] = mb_simd_bits_u##DW##_to_i##DW(t);                    \
        }                                                                       \
        return out;                                                             \
    }

#define MB_SIMD_CAST_PAIR(SW, DW, N)                                           \
    MB_SIMD_CAST_UU(SW, DW, N)                                                 \
    MB_SIMD_CAST_US(SW, DW, N)                                                 \
    MB_SIMD_CAST_SU(SW, DW, N)                                                 \
    MB_SIMD_CAST_SS(SW, DW, N)

MB_SIMD_CAST_PAIR(8, 8, 2)
MB_SIMD_CAST_PAIR(8, 16, 2)
MB_SIMD_CAST_PAIR(8, 32, 2)
MB_SIMD_CAST_PAIR(8, 64, 2)
MB_SIMD_CAST_PAIR(16, 8, 2)
MB_SIMD_CAST_PAIR(16, 16, 2)
MB_SIMD_CAST_PAIR(16, 32, 2)
MB_SIMD_CAST_PAIR(16, 64, 2)
MB_SIMD_CAST_PAIR(32, 8, 2)
MB_SIMD_CAST_PAIR(32, 16, 2)
MB_SIMD_CAST_PAIR(32, 32, 2)
MB_SIMD_CAST_PAIR(32, 64, 2)
MB_SIMD_CAST_PAIR(64, 8, 2)
MB_SIMD_CAST_PAIR(64, 16, 2)
MB_SIMD_CAST_PAIR(64, 32, 2)
MB_SIMD_CAST_PAIR(64, 64, 2)
MB_SIMD_CAST_PAIR(8, 8, 4)
MB_SIMD_CAST_PAIR(8, 16, 4)
MB_SIMD_CAST_PAIR(8, 32, 4)
MB_SIMD_CAST_PAIR(8, 64, 4)
MB_SIMD_CAST_PAIR(16, 8, 4)
MB_SIMD_CAST_PAIR(16, 16, 4)
MB_SIMD_CAST_PAIR(16, 32, 4)
MB_SIMD_CAST_PAIR(16, 64, 4)
MB_SIMD_CAST_PAIR(32, 8, 4)
MB_SIMD_CAST_PAIR(32, 16, 4)
MB_SIMD_CAST_PAIR(32, 32, 4)
MB_SIMD_CAST_PAIR(32, 64, 4)
MB_SIMD_CAST_PAIR(64, 8, 4)
MB_SIMD_CAST_PAIR(64, 16, 4)
MB_SIMD_CAST_PAIR(64, 32, 4)
MB_SIMD_CAST_PAIR(64, 64, 4)
MB_SIMD_CAST_PAIR(8, 8, 8)
MB_SIMD_CAST_PAIR(8, 16, 8)
MB_SIMD_CAST_PAIR(8, 32, 8)
MB_SIMD_CAST_PAIR(8, 64, 8)
MB_SIMD_CAST_PAIR(16, 8, 8)
MB_SIMD_CAST_PAIR(16, 16, 8)
MB_SIMD_CAST_PAIR(16, 32, 8)
MB_SIMD_CAST_PAIR(16, 64, 8)
MB_SIMD_CAST_PAIR(32, 8, 8)
MB_SIMD_CAST_PAIR(32, 16, 8)
MB_SIMD_CAST_PAIR(32, 32, 8)
MB_SIMD_CAST_PAIR(32, 64, 8)
MB_SIMD_CAST_PAIR(64, 8, 8)
MB_SIMD_CAST_PAIR(64, 16, 8)
MB_SIMD_CAST_PAIR(64, 32, 8)
MB_SIMD_CAST_PAIR(64, 64, 8)
MB_SIMD_CAST_PAIR(8, 8, 16)
MB_SIMD_CAST_PAIR(8, 16, 16)
MB_SIMD_CAST_PAIR(8, 32, 16)
MB_SIMD_CAST_PAIR(8, 64, 16)
MB_SIMD_CAST_PAIR(16, 8, 16)
MB_SIMD_CAST_PAIR(16, 16, 16)
MB_SIMD_CAST_PAIR(16, 32, 16)
MB_SIMD_CAST_PAIR(16, 64, 16)
MB_SIMD_CAST_PAIR(32, 8, 16)
MB_SIMD_CAST_PAIR(32, 16, 16)
MB_SIMD_CAST_PAIR(32, 32, 16)
MB_SIMD_CAST_PAIR(32, 64, 16)
MB_SIMD_CAST_PAIR(64, 8, 16)
MB_SIMD_CAST_PAIR(64, 16, 16)
MB_SIMD_CAST_PAIR(64, 32, 16)
MB_SIMD_CAST_PAIR(64, 64, 16)
MB_SIMD_CAST_PAIR(8, 8, 32)
MB_SIMD_CAST_PAIR(8, 16, 32)
MB_SIMD_CAST_PAIR(8, 32, 32)
MB_SIMD_CAST_PAIR(16, 8, 32)
MB_SIMD_CAST_PAIR(16, 16, 32)
MB_SIMD_CAST_PAIR(16, 32, 32)
MB_SIMD_CAST_PAIR(32, 8, 32)
MB_SIMD_CAST_PAIR(32, 16, 32)
MB_SIMD_CAST_PAIR(32, 32, 32)
MB_SIMD_CAST_PAIR(8, 8, 64)

#undef MB_SIMD_CAST_PAIR


/* Signed and single-byte ToBytes conversions. */

#define MB_SIMD_SIGNED_BYTES(W, N, BN)                                         \
    static inline MbSimd_u8_##BN mb_simd_i##W##_##N##_to_ne_bytes(             \
        MbSimd_i##W##_##N v                                                    \
    ) {                                                                        \
        return mb_simd_u##W##_##N##_to_ne_bytes(mb_simd_cast_i##W##_u##W##_##N(v));\
    }                                                                          \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_from_ne_bytes(        \
        MbSimd_u8_##BN bytes                                                   \
    ) {                                                                        \
        return mb_simd_cast_u##W##_i##W##_##N(mb_simd_u##W##_##N##_from_ne_bytes(bytes));\
    }                                                                          \
    static inline MbSimd_u8_##BN mb_simd_i##W##_##N##_to_le_bytes(             \
        MbSimd_i##W##_##N v                                                    \
    ) {                                                                        \
        return mb_simd_u##W##_##N##_to_le_bytes(mb_simd_cast_i##W##_u##W##_##N(v));\
    }                                                                          \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_from_le_bytes(        \
        MbSimd_u8_##BN bytes                                                   \
    ) {                                                                        \
        return mb_simd_cast_u##W##_i##W##_##N(mb_simd_u##W##_##N##_from_le_bytes(bytes));\
    }                                                                          \
    static inline MbSimd_u8_##BN mb_simd_i##W##_##N##_to_be_bytes(             \
        MbSimd_i##W##_##N v                                                    \
    ) {                                                                        \
        return mb_simd_u##W##_##N##_to_be_bytes(mb_simd_cast_i##W##_u##W##_##N(v));\
    }                                                                          \
    static inline MbSimd_i##W##_##N mb_simd_i##W##_##N##_from_be_bytes(        \
        MbSimd_u8_##BN bytes                                                   \
    ) {                                                                        \
        return mb_simd_cast_u##W##_i##W##_##N(mb_simd_u##W##_##N##_from_be_bytes(bytes));\
    }

MB_SIMD_SIGNED_BYTES(16, 2, 4)
MB_SIMD_SIGNED_BYTES(16, 4, 8)
MB_SIMD_SIGNED_BYTES(16, 8, 16)
MB_SIMD_SIGNED_BYTES(16, 16, 32)
MB_SIMD_SIGNED_BYTES(16, 32, 64)
MB_SIMD_SIGNED_BYTES(32, 2, 8)
MB_SIMD_SIGNED_BYTES(32, 4, 16)
MB_SIMD_SIGNED_BYTES(32, 8, 32)
MB_SIMD_SIGNED_BYTES(32, 16, 64)
MB_SIMD_SIGNED_BYTES(32, 32, 128)
MB_SIMD_SIGNED_BYTES(64, 2, 16)
MB_SIMD_SIGNED_BYTES(64, 4, 32)
MB_SIMD_SIGNED_BYTES(64, 8, 64)
MB_SIMD_SIGNED_BYTES(64, 16, 128)

#undef MB_SIMD_SIGNED_BYTES

#define MB_SIMD_U8_BYTES(N)                                                    \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_to_ne_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_from_ne_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_to_le_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_from_le_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_to_be_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_u8_##N##_from_be_bytes(MbSimd_u8_##N v) {\
        return v;                                                              \
    }

MB_SIMD_U8_BYTES(2)
MB_SIMD_U8_BYTES(4)
MB_SIMD_U8_BYTES(8)
MB_SIMD_U8_BYTES(16)
MB_SIMD_U8_BYTES(32)
MB_SIMD_U8_BYTES(64)

#undef MB_SIMD_U8_BYTES

#define MB_SIMD_I8_BYTES(N)                                                    \
    static inline MbSimd_u8_##N mb_simd_i8_##N##_to_ne_bytes(MbSimd_i8_##N v) {\
        return mb_simd_cast_i8_u8_##N(v);                                      \
    }                                                                          \
    static inline MbSimd_i8_##N mb_simd_i8_##N##_from_ne_bytes(MbSimd_u8_##N v) {\
        return mb_simd_cast_u8_i8_##N(v);                                      \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_i8_##N##_to_le_bytes(MbSimd_i8_##N v) {\
        return mb_simd_cast_i8_u8_##N(v);                                      \
    }                                                                          \
    static inline MbSimd_i8_##N mb_simd_i8_##N##_from_le_bytes(MbSimd_u8_##N v) {\
        return mb_simd_cast_u8_i8_##N(v);                                      \
    }                                                                          \
    static inline MbSimd_u8_##N mb_simd_i8_##N##_to_be_bytes(MbSimd_i8_##N v) {\
        return mb_simd_cast_i8_u8_##N(v);                                      \
    }                                                                          \
    static inline MbSimd_i8_##N mb_simd_i8_##N##_from_be_bytes(MbSimd_u8_##N v) {\
        return mb_simd_cast_u8_i8_##N(v);                                      \
    }

MB_SIMD_I8_BYTES(2)
MB_SIMD_I8_BYTES(4)
MB_SIMD_I8_BYTES(8)
MB_SIMD_I8_BYTES(16)
MB_SIMD_I8_BYTES(32)
MB_SIMD_I8_BYTES(64)

#undef MB_SIMD_I8_BYTES

/* Widened arithmetic, resize, and checked contiguous lane extraction. */

#define MB_SIMD_WIDEN(K, SW, DW, N, WIDE, T)                                   \
    static inline MbSimd_##K##DW##_##N mb_simd_##K##SW##_##N##_add_widen(      \
        MbSimd_##K##SW##_##N a, MbSimd_##K##SW##_##N b                         \
    ) {                                                                        \
        MbSimd_##K##DW##_##N out;                                              \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = (T)((WIDE)a.lanes[i] + (WIDE)b.lanes[i]);           \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##DW##_##N mb_simd_##K##SW##_##N##_sub_widen(      \
        MbSimd_##K##SW##_##N a, MbSimd_##K##SW##_##N b                         \
    ) {                                                                        \
        MbSimd_##K##DW##_##N out;                                              \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = (T)((WIDE)a.lanes[i] - (WIDE)b.lanes[i]);           \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##DW##_##N mb_simd_##K##SW##_##N##_mul_widen(      \
        MbSimd_##K##SW##_##N a, MbSimd_##K##SW##_##N b                         \
    ) {                                                                        \
        MbSimd_##K##DW##_##N out;                                              \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = (T)((WIDE)a.lanes[i] * (WIDE)b.lanes[i]);           \
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_WIDEN(u, 8, 16, 4, uint64_t, uint16_t)
MB_SIMD_WIDEN(i, 8, 16, 4, int64_t, int16_t)
MB_SIMD_WIDEN(u, 8, 16, 8, uint64_t, uint16_t)
MB_SIMD_WIDEN(i, 8, 16, 8, int64_t, int16_t)
MB_SIMD_WIDEN(u, 8, 16, 16, uint64_t, uint16_t)
MB_SIMD_WIDEN(i, 8, 16, 16, int64_t, int16_t)
MB_SIMD_WIDEN(u, 8, 16, 32, uint64_t, uint16_t)
MB_SIMD_WIDEN(i, 8, 16, 32, int64_t, int16_t)
MB_SIMD_WIDEN(u, 16, 32, 4, uint64_t, uint32_t)
MB_SIMD_WIDEN(i, 16, 32, 4, int64_t, int32_t)
MB_SIMD_WIDEN(u, 16, 32, 8, uint64_t, uint32_t)
MB_SIMD_WIDEN(i, 16, 32, 8, int64_t, int32_t)
MB_SIMD_WIDEN(u, 16, 32, 16, uint64_t, uint32_t)
MB_SIMD_WIDEN(i, 16, 32, 16, int64_t, int32_t)
MB_SIMD_WIDEN(u, 16, 32, 32, uint64_t, uint32_t)
MB_SIMD_WIDEN(i, 16, 32, 32, int64_t, int32_t)
MB_SIMD_WIDEN(u, 32, 64, 2, uint64_t, uint64_t)
MB_SIMD_WIDEN(i, 32, 64, 2, int64_t, int64_t)
MB_SIMD_WIDEN(u, 32, 64, 4, uint64_t, uint64_t)
MB_SIMD_WIDEN(i, 32, 64, 4, int64_t, int64_t)
MB_SIMD_WIDEN(u, 32, 64, 8, uint64_t, uint64_t)
MB_SIMD_WIDEN(i, 32, 64, 8, int64_t, int64_t)
MB_SIMD_WIDEN(u, 32, 64, 16, uint64_t, uint64_t)
MB_SIMD_WIDEN(i, 32, 64, 16, int64_t, int64_t)

#undef MB_SIMD_WIDEN

#define MB_SIMD_RESIZE_EXTRACT(W, SN, DN)                                      \
    static inline MbSimd_u##W##_##DN mb_simd_u##W##_##SN##_resize_##DN(        \
        MbSimd_u##W##_##SN v, uint##W##_t pad                                  \
    ) {                                                                        \
        MbSimd_u##W##_##DN out = mb_simd_u##W##_##DN##_splat(pad);             \
        const size_t count = (SN) < (DN) ? (SN) : (DN);                        \
        memcpy(out.lanes, v.lanes, count * sizeof(*v.lanes));                  \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_u##W##_##DN mb_simd_u##W##_##SN##_extract_##DN(       \
        MbSimd_u##W##_##SN v, size_t start                                     \
    ) {                                                                        \
        const size_t source_count = (SN);                                      \
        const size_t dest_count = (DN);                                        \
        if (start > source_count || dest_count > source_count - start) {       \
            mb_simd_trap("extract: lane range out of bounds");                 \
        }                                                                      \
        return mb_simd_u##W##_##DN##_from_array(v.lanes + start);              \
    }

MB_SIMD_RESIZE_EXTRACT(8, 8, 8)
MB_SIMD_RESIZE_EXTRACT(8, 8, 16)
MB_SIMD_RESIZE_EXTRACT(8, 8, 32)
MB_SIMD_RESIZE_EXTRACT(8, 8, 64)
MB_SIMD_RESIZE_EXTRACT(8, 16, 8)
MB_SIMD_RESIZE_EXTRACT(8, 16, 16)
MB_SIMD_RESIZE_EXTRACT(8, 16, 32)
MB_SIMD_RESIZE_EXTRACT(8, 16, 64)
MB_SIMD_RESIZE_EXTRACT(8, 32, 8)
MB_SIMD_RESIZE_EXTRACT(8, 32, 16)
MB_SIMD_RESIZE_EXTRACT(8, 32, 32)
MB_SIMD_RESIZE_EXTRACT(8, 32, 64)
MB_SIMD_RESIZE_EXTRACT(8, 64, 8)
MB_SIMD_RESIZE_EXTRACT(8, 64, 16)
MB_SIMD_RESIZE_EXTRACT(8, 64, 32)
MB_SIMD_RESIZE_EXTRACT(8, 64, 64)
MB_SIMD_RESIZE_EXTRACT(16, 8, 8)
MB_SIMD_RESIZE_EXTRACT(16, 8, 16)
MB_SIMD_RESIZE_EXTRACT(16, 8, 32)
MB_SIMD_RESIZE_EXTRACT(16, 16, 8)
MB_SIMD_RESIZE_EXTRACT(16, 16, 16)
MB_SIMD_RESIZE_EXTRACT(16, 16, 32)
MB_SIMD_RESIZE_EXTRACT(16, 32, 8)
MB_SIMD_RESIZE_EXTRACT(16, 32, 16)
MB_SIMD_RESIZE_EXTRACT(16, 32, 32)
MB_SIMD_RESIZE_EXTRACT(32, 2, 2)
MB_SIMD_RESIZE_EXTRACT(32, 2, 4)
MB_SIMD_RESIZE_EXTRACT(32, 2, 8)
MB_SIMD_RESIZE_EXTRACT(32, 2, 16)
MB_SIMD_RESIZE_EXTRACT(32, 2, 32)
MB_SIMD_RESIZE_EXTRACT(32, 4, 2)
MB_SIMD_RESIZE_EXTRACT(32, 4, 4)
MB_SIMD_RESIZE_EXTRACT(32, 4, 8)
MB_SIMD_RESIZE_EXTRACT(32, 4, 16)
MB_SIMD_RESIZE_EXTRACT(32, 4, 32)
MB_SIMD_RESIZE_EXTRACT(32, 8, 2)
MB_SIMD_RESIZE_EXTRACT(32, 8, 4)
MB_SIMD_RESIZE_EXTRACT(32, 8, 8)
MB_SIMD_RESIZE_EXTRACT(32, 8, 16)
MB_SIMD_RESIZE_EXTRACT(32, 8, 32)
MB_SIMD_RESIZE_EXTRACT(32, 16, 2)
MB_SIMD_RESIZE_EXTRACT(32, 16, 4)
MB_SIMD_RESIZE_EXTRACT(32, 16, 8)
MB_SIMD_RESIZE_EXTRACT(32, 16, 16)
MB_SIMD_RESIZE_EXTRACT(32, 16, 32)
MB_SIMD_RESIZE_EXTRACT(32, 32, 2)
MB_SIMD_RESIZE_EXTRACT(32, 32, 4)
MB_SIMD_RESIZE_EXTRACT(32, 32, 8)
MB_SIMD_RESIZE_EXTRACT(32, 32, 16)
MB_SIMD_RESIZE_EXTRACT(32, 32, 32)
MB_SIMD_RESIZE_EXTRACT(64, 2, 2)
MB_SIMD_RESIZE_EXTRACT(64, 2, 4)
MB_SIMD_RESIZE_EXTRACT(64, 2, 8)
MB_SIMD_RESIZE_EXTRACT(64, 2, 16)
MB_SIMD_RESIZE_EXTRACT(64, 4, 2)
MB_SIMD_RESIZE_EXTRACT(64, 4, 4)
MB_SIMD_RESIZE_EXTRACT(64, 4, 8)
MB_SIMD_RESIZE_EXTRACT(64, 4, 16)
MB_SIMD_RESIZE_EXTRACT(64, 8, 2)
MB_SIMD_RESIZE_EXTRACT(64, 8, 4)
MB_SIMD_RESIZE_EXTRACT(64, 8, 8)
MB_SIMD_RESIZE_EXTRACT(64, 8, 16)
MB_SIMD_RESIZE_EXTRACT(64, 16, 2)
MB_SIMD_RESIZE_EXTRACT(64, 16, 4)
MB_SIMD_RESIZE_EXTRACT(64, 16, 8)
MB_SIMD_RESIZE_EXTRACT(64, 16, 16)

#undef MB_SIMD_RESIZE_EXTRACT

/* Mixed-width shifts. Wider count vectors supply their low N lanes. */

#define MB_SIMD_SHIFT_LANE_u(W) uint##W##_t
#define MB_SIMD_SHIFT_LANE_i(W) int##W##_t

#define MB_SIMD_MIXED_SHIFT(K, W, N, SK, SW, SN, RHS)                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_shl_##RHS(        \
        MbSimd_##K##W##_##N v, MbSimd_##SK##SW##_##SN counts                   \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = mb_simd_shl_##K##W(                                 \
                v.lanes[i], (MB_SIMD_SHIFT_LANE_##K(W))((uint64_t)counts.lanes[i] & ((W) - 1u)));\
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_shr_##RHS(        \
        MbSimd_##K##W##_##N v, MbSimd_##SK##SW##_##SN counts                   \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = mb_simd_shr_##K##W(                                 \
                v.lanes[i], (MB_SIMD_SHIFT_LANE_##K(W))((uint64_t)counts.lanes[i] & ((W) - 1u)));\
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_MIXED_SHIFT(u, 64, 2, u, 32, 2, u32)
MB_SIMD_MIXED_SHIFT(u, 64, 4, u, 32, 4, u32)
MB_SIMD_MIXED_SHIFT(u, 64, 8, u, 32, 8, u32)
MB_SIMD_MIXED_SHIFT(u, 64, 2, u, 8, 2, u8)
MB_SIMD_MIXED_SHIFT(u, 64, 4, u, 8, 4, u8)
MB_SIMD_MIXED_SHIFT(u, 64, 8, u, 8, 8, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 8, 2, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 8, 4, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 8, 8, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 16, u, 8, 16, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 32, u, 8, 32, u8)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 16, 2, u16)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 16, 4, u16)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 16, 8, u16)
MB_SIMD_MIXED_SHIFT(u, 32, 16, u, 16, 16, u16)
MB_SIMD_MIXED_SHIFT(u, 32, 32, u, 16, 32, u16)
MB_SIMD_MIXED_SHIFT(u, 16, 8, u, 8, 8, u8)
MB_SIMD_MIXED_SHIFT(u, 16, 16, u, 8, 16, u8)
MB_SIMD_MIXED_SHIFT(u, 16, 32, u, 8, 32, u8)
MB_SIMD_MIXED_SHIFT(i, 64, 2, u, 32, 2, u32)
MB_SIMD_MIXED_SHIFT(i, 64, 4, u, 32, 4, u32)
MB_SIMD_MIXED_SHIFT(i, 64, 8, u, 32, 8, u32)
MB_SIMD_MIXED_SHIFT(i, 32, 4, u, 8, 4, u8)
MB_SIMD_MIXED_SHIFT(i, 32, 8, u, 8, 8, u8)
MB_SIMD_MIXED_SHIFT(i, 32, 16, u, 8, 16, u8)
MB_SIMD_MIXED_SHIFT(i, 32, 4, u, 32, 4, u32)
MB_SIMD_MIXED_SHIFT(i, 32, 8, u, 32, 8, u32)
MB_SIMD_MIXED_SHIFT(i, 32, 16, u, 32, 16, u32)
MB_SIMD_MIXED_SHIFT(u, 64, 2, u, 8, 8, u8_8)
MB_SIMD_MIXED_SHIFT(u, 64, 4, u, 8, 8, u8_8)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 8, 8, u8_8)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 8, 16, u8_16)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 8, 32, u8_32)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 8, 8, u8_8)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 8, 16, u8_16)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 8, 32, u8_32)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 8, 16, u8_16)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 8, 32, u8_32)
MB_SIMD_MIXED_SHIFT(u, 32, 16, u, 8, 32, u8_32)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 16, 8, u16_8)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 16, 16, u16_16)
MB_SIMD_MIXED_SHIFT(u, 32, 2, u, 16, 32, u16_32)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 16, 8, u16_8)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 16, 16, u16_16)
MB_SIMD_MIXED_SHIFT(u, 32, 4, u, 16, 32, u16_32)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 16, 16, u16_16)
MB_SIMD_MIXED_SHIFT(u, 32, 8, u, 16, 32, u16_32)
MB_SIMD_MIXED_SHIFT(u, 32, 16, u, 16, 32, u16_32)
MB_SIMD_MIXED_SHIFT(i, 32, 4, u, 8, 16, u8_16)
MB_SIMD_MIXED_SHIFT(i, 32, 8, u, 8, 16, u8_16)

#undef MB_SIMD_MIXED_SHIFT
#undef MB_SIMD_SHIFT_LANE_u
#undef MB_SIMD_SHIFT_LANE_i

/* Integer operations shared across signed and unsigned families. */

#define MB_SIMD_INVALID_UDIV(W, a, b) ((b) == 0)
#define MB_SIMD_INVALID_IDIV(W, a, b) ((b) == 0 || ((a) == INT##W##_MIN && (b) == -1))

#define MB_SIMD_INT_EXT(K, T, W, N, INVALID_DIVISOR)                           \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_div(              \
        MbSimd_##K##W##_##N a, MbSimd_##K##W##_##N b                           \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            if (INVALID_DIVISOR(W, a.lanes[i], b.lanes[i])) {                  \
                mb_simd_trap("div: invalid integer divisor");                  \
            }                                                                  \
            out.lanes[i] = (T)(a.lanes[i] / b.lanes[i]);                       \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_rem(              \
        MbSimd_##K##W##_##N a, MbSimd_##K##W##_##N b                           \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            if (INVALID_DIVISOR(W, a.lanes[i], b.lanes[i])) {                  \
                mb_simd_trap("rem: invalid integer divisor");                  \
            }                                                                  \
            out.lanes[i] = (T)(a.lanes[i] % b.lanes[i]);                       \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_simd_clamp(       \
        MbSimd_##K##W##_##N v, MbSimd_##K##W##_##N lo, MbSimd_##K##W##_##N hi  \
    ) {                                                                        \
        if (mb_mask_i##W##_##N##_any(mb_simd_##K##W##_##N##_simd_gt(lo, hi))) {\
            mb_simd_trap("simd_clamp: lower bound exceeds upper bound");       \
        }                                                                      \
        return mb_simd_##K##W##_##N##_simd_max(                                \
            lo, mb_simd_##K##W##_##N##_simd_min(v, hi));                       \
    }                                                                          \
    static inline MbSimd_u##W##_##N mb_simd_##K##W##_##N##_abs_diff(           \
        MbSimd_##K##W##_##N a, MbSimd_##K##W##_##N b                           \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            T lhs = a.lanes[i];                                                \
            T rhs = b.lanes[i];                                                \
            out.lanes[i] = lhs < rhs                                           \
                ? mb_simd_sub_u##W((uint##W##_t)rhs, (uint##W##_t)lhs)         \
                : mb_simd_sub_u##W((uint##W##_t)lhs, (uint##W##_t)rhs);        \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline T mb_simd_##K##W##_##N##_reduce_product(MbSimd_##K##W##_##N v) {\
        T product = (T)1;                                                      \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            product = mb_simd_mul_##K##W(product, v.lanes[i]);                 \
        }                                                                      \
        return product;                                                        \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_reverse(          \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = v.lanes[(N) - 1u - i];                              \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_load_select(      \
        const T *ptr, size_t len, MbMask_i##W##_##N mask, MbSimd_##K##W##_##N def\
    ) {                                                                        \
        for (size_t i = 0u; i < (N) && i < len; ++i) {                         \
            if (mask.lanes[i] != 0) {                                          \
                if (ptr == NULL) { mb_simd_trap("load_select: null pointer"); }\
                def.lanes[i] = ptr[i];                                         \
            }                                                                  \
        }                                                                      \
        return def;                                                            \
    }                                                                          \
    static inline void mb_simd_##K##W##_##N##_store_select(                    \
        MbSimd_##K##W##_##N v, T *ptr, size_t len, MbMask_i##W##_##N mask      \
    ) {                                                                        \
        for (size_t i = 0u; i < (N) && i < len; ++i) {                         \
            if (mask.lanes[i] != 0) {                                          \
                if (ptr == NULL) { mb_simd_trap("store_select: null pointer"); }\
                ptr[i] = v.lanes[i];                                           \
            }                                                                  \
        }                                                                      \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_gather_select(    \
        const T *ptr, size_t len, MbMask_i##W##_##N mask,                      \
        const size_t indices[N], MbSimd_##K##W##_##N def                       \
    ) {                                                                        \
        if (indices == NULL) { mb_simd_trap("gather_select: null indices"); }  \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            if (mask.lanes[i] != 0 && indices[i] < len) {                      \
                if (ptr == NULL) { mb_simd_trap("gather_select: null pointer"); }\
                def.lanes[i] = ptr[indices[i]];                                \
            }                                                                  \
        }                                                                      \
        return def;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_gather_or(        \
        const T *ptr, size_t len, const size_t indices[N], MbSimd_##K##W##_##N def\
    ) {                                                                        \
        return mb_simd_##K##W##_##N##_gather_select(                           \
            ptr, len, mb_mask_i##W##_##N##_splat(true), indices, def);         \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_gather_or_default(\
        const T *ptr, size_t len, const size_t indices[N]                      \
    ) {                                                                        \
        return mb_simd_##K##W##_##N##_gather_or(                               \
            ptr, len, indices, mb_simd_##K##W##_##N##_splat((T)0));            \
    }                                                                          \
    static inline void mb_simd_##K##W##_##N##_scatter_select(                  \
        MbSimd_##K##W##_##N v, T *ptr, size_t len,                             \
        MbMask_i##W##_##N mask, const size_t indices[N]                        \
    ) {                                                                        \
        if (indices == NULL) { mb_simd_trap("scatter_select: null indices"); } \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            if (mask.lanes[i] != 0 && indices[i] < len) {                      \
                if (ptr == NULL) { mb_simd_trap("scatter_select: null pointer"); }\
                ptr[indices[i]] = v.lanes[i];                                  \
            }                                                                  \
        }                                                                      \
    }                                                                          \
    static inline void mb_simd_##K##W##_##N##_scatter(                         \
        MbSimd_##K##W##_##N v, T *ptr, size_t len, const size_t indices[N]     \
    ) {                                                                        \
        mb_simd_##K##W##_##N##_scatter_select(                                 \
            v, ptr, len, mb_mask_i##W##_##N##_splat(true), indices);           \
    }

MB_SIMD_INT_EXT(u, uint8_t, 8, 2, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 2, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint8_t, 8, 4, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 4, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint8_t, 8, 8, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 8, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint8_t, 8, 16, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 16, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint8_t, 8, 32, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 32, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint8_t, 8, 64, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int8_t, 8, 64, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint16_t, 16, 2, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int16_t, 16, 2, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint16_t, 16, 4, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int16_t, 16, 4, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint16_t, 16, 8, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int16_t, 16, 8, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint16_t, 16, 16, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int16_t, 16, 16, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint16_t, 16, 32, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int16_t, 16, 32, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint32_t, 32, 2, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int32_t, 32, 2, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint32_t, 32, 4, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int32_t, 32, 4, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint32_t, 32, 8, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int32_t, 32, 8, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint32_t, 32, 16, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int32_t, 32, 16, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint32_t, 32, 32, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int32_t, 32, 32, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint64_t, 64, 2, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int64_t, 64, 2, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint64_t, 64, 4, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int64_t, 64, 4, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint64_t, 64, 8, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int64_t, 64, 8, MB_SIMD_INVALID_IDIV)
MB_SIMD_INT_EXT(u, uint64_t, 64, 16, MB_SIMD_INVALID_UDIV)
MB_SIMD_INT_EXT(i, int64_t, 64, 16, MB_SIMD_INVALID_IDIV)

#undef MB_SIMD_INT_EXT
#undef MB_SIMD_INVALID_UDIV
#undef MB_SIMD_INVALID_IDIV

#define MB_SIMD_UNSIGNED_ABS(W, N)                                             \
    static inline MbSimd_u##W##_##N mb_simd_i##W##_##N##_unsigned_abs(         \
        MbSimd_i##W##_##N v                                                    \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint##W##_t bits = (uint##W##_t)v.lanes[i];                        \
            out.lanes[i] = v.lanes[i] < 0 ? mb_simd_sub_u##W(0u, bits) : bits; \
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_UNSIGNED_ABS(8, 2)
MB_SIMD_UNSIGNED_ABS(8, 4)
MB_SIMD_UNSIGNED_ABS(8, 8)
MB_SIMD_UNSIGNED_ABS(8, 16)
MB_SIMD_UNSIGNED_ABS(8, 32)
MB_SIMD_UNSIGNED_ABS(8, 64)
MB_SIMD_UNSIGNED_ABS(16, 2)
MB_SIMD_UNSIGNED_ABS(16, 4)
MB_SIMD_UNSIGNED_ABS(16, 8)
MB_SIMD_UNSIGNED_ABS(16, 16)
MB_SIMD_UNSIGNED_ABS(16, 32)
MB_SIMD_UNSIGNED_ABS(32, 2)
MB_SIMD_UNSIGNED_ABS(32, 4)
MB_SIMD_UNSIGNED_ABS(32, 8)
MB_SIMD_UNSIGNED_ABS(32, 16)
MB_SIMD_UNSIGNED_ABS(32, 32)
MB_SIMD_UNSIGNED_ABS(64, 2)
MB_SIMD_UNSIGNED_ABS(64, 4)
MB_SIMD_UNSIGNED_ABS(64, 8)
MB_SIMD_UNSIGNED_ABS(64, 16)

#undef MB_SIMD_UNSIGNED_ABS

static inline unsigned mb_simd_lane_leading_zeros(uint64_t bits, unsigned width) {
    unsigned count = 0u;
    uint64_t top = UINT64_C(1) << (width - 1u);
    while (count < width && (bits & top) == 0u) {
        ++count;
        bits <<= 1u;
    }
    return count;
}

static inline unsigned mb_simd_lane_trailing_zeros(uint64_t bits, unsigned width) {
    if (bits == 0u) { return width; }
    unsigned count = 0u;
    while ((bits & UINT64_C(1)) == 0u) {
        ++count;
        bits >>= 1u;
    }
    return count;
}

static inline unsigned mb_simd_lane_count_ones(uint64_t bits) {
    unsigned count = 0u;
    while (bits != 0u) {
        bits &= bits - UINT64_C(1);
        ++count;
    }
    return count;
}

static inline uint64_t mb_simd_lane_reverse_groups(
    uint64_t bits, unsigned width, unsigned group, uint64_t mask
) {
    uint64_t out = 0u;
    for (unsigned offset = 0u; offset < width; offset += group) {
        out = (out << group) | (bits & mask);
        bits >>= group;
    }
    return out;
}

#define MB_SIMD_BITS_UNSIGNED(W, x) (x)
#define MB_SIMD_BITS_SIGNED(W, x) mb_simd_bits_u##W##_to_i##W(x)

#define MB_SIMD_INT_BITS(K, W, N, FROM_BITS)                                   \
    static inline MbSimd_u##W##_##N mb_simd_##K##W##_##N##_leading_zeros(      \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint64_t bits = (uint##W##_t)v.lanes[i];                           \
            out.lanes[i] = (uint##W##_t)mb_simd_lane_leading_zeros(bits, W);   \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_u##W##_##N mb_simd_##K##W##_##N##_trailing_zeros(     \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint64_t bits = (uint##W##_t)v.lanes[i];                           \
            out.lanes[i] = (uint##W##_t)mb_simd_lane_trailing_zeros(bits, W);  \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_u##W##_##N mb_simd_##K##W##_##N##_count_ones(         \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint64_t bits = (uint##W##_t)v.lanes[i];                           \
            out.lanes[i] = (uint##W##_t)mb_simd_lane_count_ones(bits);         \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_swap_bytes(       \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint64_t bits = (uint##W##_t)v.lanes[i];                           \
            out.lanes[i] = FROM_BITS(W, (uint##W##_t)mb_simd_lane_reverse_groups(bits, W, 8u, UINT64_C(255)));\
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##K##W##_##N mb_simd_##K##W##_##N##_reverse_bits(     \
        MbSimd_##K##W##_##N v                                                  \
    ) {                                                                        \
        MbSimd_##K##W##_##N out;                                               \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            uint64_t bits = (uint##W##_t)v.lanes[i];                           \
            out.lanes[i] = FROM_BITS(W, (uint##W##_t)mb_simd_lane_reverse_groups(bits, W, 1u, UINT64_C(1)));\
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_INT_BITS(u, 8, 2, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 2, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 8, 4, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 4, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 8, 8, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 8, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 8, 16, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 16, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 8, 32, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 32, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 8, 64, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 8, 64, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 16, 2, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 16, 2, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 16, 4, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 16, 4, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 16, 8, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 16, 8, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 16, 16, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 16, 16, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 16, 32, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 16, 32, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 32, 2, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 32, 2, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 32, 4, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 32, 4, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 32, 8, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 32, 8, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 32, 16, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 32, 16, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 32, 32, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 32, 32, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 64, 2, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 64, 2, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 64, 4, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 64, 4, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 64, 8, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 64, 8, MB_SIMD_BITS_SIGNED)
MB_SIMD_INT_BITS(u, 64, 16, MB_SIMD_BITS_UNSIGNED)
MB_SIMD_INT_BITS(i, 64, 16, MB_SIMD_BITS_SIGNED)

#undef MB_SIMD_INT_BITS
#undef MB_SIMD_BITS_UNSIGNED
#undef MB_SIMD_BITS_SIGNED


/* Mask permutations and lane-width casts. */

#define MB_SIMD_MASK_EXT(W, N)                                                 \
    typedef struct MbMaskPair_i##W##_##N {                                     \
        MbMask_i##W##_##N first;                                               \
        MbMask_i##W##_##N second;                                              \
    } MbMaskPair_i##W##_##N;                                                   \
    static inline bool mb_mask_i##W##_##N##_ne(                                \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                               \
    ) {                                                                        \
        return !mb_mask_i##W##_##N##_eq(a, b);                                 \
    }                                                                          \
    static inline MbSimd_i##W##_##N mb_mask_i##W##_##N##_to_int(               \
        MbMask_i##W##_##N m                                                    \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_to_simd(m);                                \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_from_int(             \
        MbSimd_i##W##_##N v                                                    \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(v);                              \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_select_mask(          \
        MbMask_i##W##_##N m, MbMask_i##W##_##N yes, MbMask_i##W##_##N no       \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_mask_i##W##_##N##_select_i##W(\
            m, mb_mask_i##W##_##N##_to_simd(yes),                              \
            mb_mask_i##W##_##N##_to_simd(no)));                                \
    }                                                                          \
    static inline size_t mb_mask_i##W##_##N##_count_ones(MbMask_i##W##_##N m) {\
        size_t count = 0u;                                                     \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            count += (size_t)(m.lanes[i] != 0);                                \
        }                                                                      \
        return count;                                                          \
    }                                                                          \
    static inline MbMaskPair_i##W##_##N mb_mask_i##W##_##N##_interleave(       \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                               \
    ) {                                                                        \
        MbSimdPair_i##W##_##N pair = mb_simd_i##W##_##N##_interleave(          \
            mb_mask_i##W##_##N##_to_simd(a), mb_mask_i##W##_##N##_to_simd(b)); \
        MbMaskPair_i##W##_##N out;                                             \
        out.first = mb_mask_i##W##_##N##_from_simd(pair.first);                \
        out.second = mb_mask_i##W##_##N##_from_simd(pair.second);              \
        return out;                                                            \
    }                                                                          \
    static inline MbMaskPair_i##W##_##N mb_mask_i##W##_##N##_deinterleave(     \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b                               \
    ) {                                                                        \
        MbSimdPair_i##W##_##N pair = mb_simd_i##W##_##N##_deinterleave(        \
            mb_mask_i##W##_##N##_to_simd(a), mb_mask_i##W##_##N##_to_simd(b)); \
        MbMaskPair_i##W##_##N out;                                             \
        out.first = mb_mask_i##W##_##N##_from_simd(pair.first);                \
        out.second = mb_mask_i##W##_##N##_from_simd(pair.second);              \
        return out;                                                            \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_rotate_elements_left( \
        MbMask_i##W##_##N a, size_t offset                                     \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_simd_i##W##_##N##_rotate_elements_left(\
            mb_mask_i##W##_##N##_to_simd(a), offset));                         \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_rotate_elements_right(\
        MbMask_i##W##_##N a, size_t offset                                     \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_simd_i##W##_##N##_rotate_elements_right(\
            mb_mask_i##W##_##N##_to_simd(a), offset));                         \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_reverse(              \
        MbMask_i##W##_##N a                                                    \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_simd_i##W##_##N##_reverse(    \
            mb_mask_i##W##_##N##_to_simd(a)));                                 \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_swizzle(              \
        MbMask_i##W##_##N a, const size_t indices[N]                           \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_simd_i##W##_##N##_swizzle(    \
            mb_mask_i##W##_##N##_to_simd(a), indices));                        \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_mask_i##W##_##N##_concat_swizzle(       \
        MbMask_i##W##_##N a, MbMask_i##W##_##N b, const size_t indices[N]      \
    ) {                                                                        \
        return mb_mask_i##W##_##N##_from_simd(mb_simd_i##W##_##N##_concat_swizzle(\
            mb_mask_i##W##_##N##_to_simd(a), mb_mask_i##W##_##N##_to_simd(b), indices));\
    }

MB_SIMD_MASK_EXT(8, 2)
MB_SIMD_MASK_EXT(8, 4)
MB_SIMD_MASK_EXT(8, 8)
MB_SIMD_MASK_EXT(8, 16)
MB_SIMD_MASK_EXT(8, 32)
MB_SIMD_MASK_EXT(8, 64)
MB_SIMD_MASK_EXT(16, 2)
MB_SIMD_MASK_EXT(16, 4)
MB_SIMD_MASK_EXT(16, 8)
MB_SIMD_MASK_EXT(16, 16)
MB_SIMD_MASK_EXT(16, 32)
MB_SIMD_MASK_EXT(32, 2)
MB_SIMD_MASK_EXT(32, 4)
MB_SIMD_MASK_EXT(32, 8)
MB_SIMD_MASK_EXT(32, 16)
MB_SIMD_MASK_EXT(32, 32)
MB_SIMD_MASK_EXT(64, 2)
MB_SIMD_MASK_EXT(64, 4)
MB_SIMD_MASK_EXT(64, 8)
MB_SIMD_MASK_EXT(64, 16)

#undef MB_SIMD_MASK_EXT

#define MB_SIMD_MASK_CAST(SW, DW, N)                                           \
    static inline MbMask_i##DW##_##N mb_mask_cast_i##SW##_i##DW##_##N(         \
        MbMask_i##SW##_##N m                                                   \
    ) {                                                                        \
        MbMask_i##DW##_##N out;                                                \
        for (size_t i = 0u; i < (N); ++i) {                                    \
            out.lanes[i] = (int##DW##_t)(m.lanes[i] != 0 ? -1 : 0);            \
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_MASK_CAST(8, 8, 2)
MB_SIMD_MASK_CAST(8, 16, 2)
MB_SIMD_MASK_CAST(8, 32, 2)
MB_SIMD_MASK_CAST(8, 64, 2)
MB_SIMD_MASK_CAST(16, 8, 2)
MB_SIMD_MASK_CAST(16, 16, 2)
MB_SIMD_MASK_CAST(16, 32, 2)
MB_SIMD_MASK_CAST(16, 64, 2)
MB_SIMD_MASK_CAST(32, 8, 2)
MB_SIMD_MASK_CAST(32, 16, 2)
MB_SIMD_MASK_CAST(32, 32, 2)
MB_SIMD_MASK_CAST(32, 64, 2)
MB_SIMD_MASK_CAST(64, 8, 2)
MB_SIMD_MASK_CAST(64, 16, 2)
MB_SIMD_MASK_CAST(64, 32, 2)
MB_SIMD_MASK_CAST(64, 64, 2)
MB_SIMD_MASK_CAST(8, 8, 4)
MB_SIMD_MASK_CAST(8, 16, 4)
MB_SIMD_MASK_CAST(8, 32, 4)
MB_SIMD_MASK_CAST(8, 64, 4)
MB_SIMD_MASK_CAST(16, 8, 4)
MB_SIMD_MASK_CAST(16, 16, 4)
MB_SIMD_MASK_CAST(16, 32, 4)
MB_SIMD_MASK_CAST(16, 64, 4)
MB_SIMD_MASK_CAST(32, 8, 4)
MB_SIMD_MASK_CAST(32, 16, 4)
MB_SIMD_MASK_CAST(32, 32, 4)
MB_SIMD_MASK_CAST(32, 64, 4)
MB_SIMD_MASK_CAST(64, 8, 4)
MB_SIMD_MASK_CAST(64, 16, 4)
MB_SIMD_MASK_CAST(64, 32, 4)
MB_SIMD_MASK_CAST(64, 64, 4)
MB_SIMD_MASK_CAST(8, 8, 8)
MB_SIMD_MASK_CAST(8, 16, 8)
MB_SIMD_MASK_CAST(8, 32, 8)
MB_SIMD_MASK_CAST(8, 64, 8)
MB_SIMD_MASK_CAST(16, 8, 8)
MB_SIMD_MASK_CAST(16, 16, 8)
MB_SIMD_MASK_CAST(16, 32, 8)
MB_SIMD_MASK_CAST(16, 64, 8)
MB_SIMD_MASK_CAST(32, 8, 8)
MB_SIMD_MASK_CAST(32, 16, 8)
MB_SIMD_MASK_CAST(32, 32, 8)
MB_SIMD_MASK_CAST(32, 64, 8)
MB_SIMD_MASK_CAST(64, 8, 8)
MB_SIMD_MASK_CAST(64, 16, 8)
MB_SIMD_MASK_CAST(64, 32, 8)
MB_SIMD_MASK_CAST(64, 64, 8)
MB_SIMD_MASK_CAST(8, 8, 16)
MB_SIMD_MASK_CAST(8, 16, 16)
MB_SIMD_MASK_CAST(8, 32, 16)
MB_SIMD_MASK_CAST(8, 64, 16)
MB_SIMD_MASK_CAST(16, 8, 16)
MB_SIMD_MASK_CAST(16, 16, 16)
MB_SIMD_MASK_CAST(16, 32, 16)
MB_SIMD_MASK_CAST(16, 64, 16)
MB_SIMD_MASK_CAST(32, 8, 16)
MB_SIMD_MASK_CAST(32, 16, 16)
MB_SIMD_MASK_CAST(32, 32, 16)
MB_SIMD_MASK_CAST(32, 64, 16)
MB_SIMD_MASK_CAST(64, 8, 16)
MB_SIMD_MASK_CAST(64, 16, 16)
MB_SIMD_MASK_CAST(64, 32, 16)
MB_SIMD_MASK_CAST(64, 64, 16)
MB_SIMD_MASK_CAST(8, 8, 32)
MB_SIMD_MASK_CAST(8, 16, 32)
MB_SIMD_MASK_CAST(8, 32, 32)
MB_SIMD_MASK_CAST(16, 8, 32)
MB_SIMD_MASK_CAST(16, 16, 32)
MB_SIMD_MASK_CAST(16, 32, 32)
MB_SIMD_MASK_CAST(32, 8, 32)
MB_SIMD_MASK_CAST(32, 16, 32)
MB_SIMD_MASK_CAST(32, 32, 32)

#undef MB_SIMD_MASK_CAST


/* Signed byte-table lookup uses the same unsigned indices as swizzle_dyn. */

#define MB_SIMD_SIGNED_SWIZZLE_DYN(N)                                          \
    static inline MbSimd_i8_##N mb_simd_i8_##N##_swizzle_dyn(                  \
        MbSimd_i8_##N table, MbSimd_u8_##N indices                             \
    ) {                                                                        \
        return mb_simd_cast_u8_i8_##N(mb_simd_u8_##N##_swizzle_dyn(            \
            mb_simd_cast_i8_u8_##N(table), indices));                          \
    }

MB_SIMD_SIGNED_SWIZZLE_DYN(4)
MB_SIMD_SIGNED_SWIZZLE_DYN(8)
MB_SIMD_SIGNED_SWIZZLE_DYN(16)
MB_SIMD_SIGNED_SWIZZLE_DYN(32)
MB_SIMD_SIGNED_SWIZZLE_DYN(64)

#undef MB_SIMD_SIGNED_SWIZZLE_DYN

/* -------------------------------------------------------------------------
 * Floating-point and pointer-sized SIMD families
 * ------------------------------------------------------------------------- */

typedef char MbSimdFloatWidthCheck[
    (sizeof(float) == sizeof(uint32_t)
        && sizeof(double) == sizeof(uint64_t)) ? 1 : -1];

static inline uint32_t mb_simd_f32_to_u32_bits(float x) {
    uint32_t b = 0u;
    memcpy(&b, &x, sizeof(b));
    return b;
}
static inline float mb_simd_u32_bits_to_f32(uint32_t b) {
    float x = 0.0f;
    memcpy(&x, &b, sizeof(x));
    return x;
}
static inline uint64_t mb_simd_f64_to_u64_bits(double x) {
    uint64_t b = UINT64_C(0);
    memcpy(&b, &x, sizeof(b));
    return b;
}
static inline double mb_simd_u64_bits_to_f64(uint64_t b) {
    double x = 0.0;
    memcpy(&x, &b, sizeof(x));
    return x;
}
static inline bool mb_simd_isnan_f32(float x) {
    uint32_t b = mb_simd_f32_to_u32_bits(x);
    return (b & 0x7F800000u) == 0x7F800000u && (b & 0x007FFFFFu) != 0u;
}
static inline bool mb_simd_isnan_f64(double x) {
    uint64_t b = mb_simd_f64_to_u64_bits(x);
    return (b & UINT64_C(0x7FF0000000000000)) == UINT64_C(0x7FF0000000000000)
        && (b & UINT64_C(0x000FFFFFFFFFFFFF)) != UINT64_C(0);
}
static inline bool mb_simd_isfinite_f32(float x) {
    return (mb_simd_f32_to_u32_bits(x) & 0x7F800000u) != 0x7F800000u;
}
static inline bool mb_simd_isfinite_f64(double x) {
    return (mb_simd_f64_to_u64_bits(x) & UINT64_C(0x7FF0000000000000))
        != UINT64_C(0x7FF0000000000000);
}
static inline bool mb_simd_signbit_f32(float x) {
    return (mb_simd_f32_to_u32_bits(x) & 0x80000000u) != 0u;
}
static inline bool mb_simd_signbit_f64(double x) {
    return (mb_simd_f64_to_u64_bits(x) & UINT64_C(0x8000000000000000)) != UINT64_C(0);
}
static inline float mb_simd_abs_f32(float x) {
    return mb_simd_u32_bits_to_f32(mb_simd_f32_to_u32_bits(x) & 0x7FFFFFFFu);
}
static inline double mb_simd_abs_f64(double x) {
    return mb_simd_u64_bits_to_f64(
        mb_simd_f64_to_u64_bits(x) & UINT64_C(0x7FFFFFFFFFFFFFFF));
}

/* Equal operands use a deterministic zero tie: min(-0, +0) = -0,
 * max(-0, +0) = +0. A lone NaN yields the other operand.
 * Clamp uses ordered comparisons so a NaN input and in-range zeros survive. */

#define MB_SIMD_FLOAT_SCALAR(W, T) \
static inline T mb_simd_min_f##W(T a, T b) {                                   \
        if (mb_simd_isnan_f##W(a)) { return b; }                               \
        if (mb_simd_isnan_f##W(b)) { return a; }                               \
        if (a == b) { return mb_simd_signbit_f##W(a) ? a : b; }                \
        return a < b ? a : b;                                                  \
    }                                                                          \
    static inline T mb_simd_max_f##W(T a, T b) {                               \
        if (mb_simd_isnan_f##W(a)) { return b; }                               \
        if (mb_simd_isnan_f##W(b)) { return a; }                               \
        if (a == b) { return mb_simd_signbit_f##W(a) ? b : a; }                \
        return a > b ? a : b;                                                  \
    }

MB_SIMD_FLOAT_SCALAR(32, float)
MB_SIMD_FLOAT_SCALAR(64, double)
#undef MB_SIMD_FLOAT_SCALAR

#define MB_SIMD_DEFINE_ARRAY(T, S, N) \
static inline MbSimd_##S##_##N mb_simd_##S##_##N##_splat(T val) {              \
        MbSimd_##S##_##N out;                                                  \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { out.lanes[i] = val; }             \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_##S##_##N mb_simd_##S##_##N##_from_array(             \
        const T arr[N]                                                         \
    ) {                                                                        \
        MbSimd_##S##_##N out;                                                  \
        if (arr == NULL) { mb_simd_trap("from_array: null pointer"); }         \
        memcpy(out.lanes, arr, sizeof(out.lanes));                             \
        return out;                                                            \
    }                                                                          \
    static inline void mb_simd_##S##_##N##_to_array(                           \
        MbSimd_##S##_##N v, T out[N]                                           \
    ) {                                                                        \
        if (out == NULL) { mb_simd_trap("to_array: null pointer"); }           \
        memcpy(out, v.lanes, sizeof(v.lanes));                                 \
    }                                                                          \
    static inline MbSimd_##S##_##N mb_simd_##S##_##N##_from_slice(             \
        const T *ptr, size_t len                                               \
    ) {                                                                        \
        if (len < (size_t)(N) || ptr == NULL) {                                \
            mb_simd_trap("from_slice: slice shorter than lane count");         \
        }                                                                      \
        return mb_simd_##S##_##N##_from_array(ptr);                            \
    }                                                                          \
    static inline void mb_simd_##S##_##N##_copy_to_slice(                      \
        MbSimd_##S##_##N v, T *ptr, size_t len                                 \
    ) {                                                                        \
        if (len < (size_t)(N) || ptr == NULL) {                                \
            mb_simd_trap("copy_to_slice: slice shorter than lane count");      \
        }                                                                      \
        mb_simd_##S##_##N##_to_array(v, ptr);                                  \
    }                                                                          \
    static inline T mb_simd_##S##_##N##_get(MbSimd_##S##_##N v, size_t idx) {  \
        if (idx >= (size_t)(N)) { mb_simd_trap("get: lane index out of bounds"); } \
        return v.lanes[idx];                                                   \
    }                                                                          \
    static inline void mb_simd_##S##_##N##_set(                                \
        MbSimd_##S##_##N *v, size_t idx, T val                                 \
    ) {                                                                        \
        if (v == NULL) { mb_simd_trap("set: null pointer"); }                  \
        if (idx >= (size_t)(N)) { mb_simd_trap("set: lane index out of bounds"); } \
        v->lanes[idx] = val;                                                   \
    }

#define MB_SIMD_DEFINE_BINARY(S, N, NAME, EXPR) \
static inline MbSimd_##S##_##N mb_simd_##S##_##N##_##NAME(                     \
        MbSimd_##S##_##N a, MbSimd_##S##_##N b                                 \
    ) {                                                                        \
        MbSimd_##S##_##N out;                                                  \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { out.lanes[i] = (EXPR); }          \
        return out;                                                            \
    }

#define MB_SIMD_DEFINE_COMPARE(S, M, MT, N, NAME, OP) \
static inline MbMask_##M##_##N mb_simd_##S##_##N##_simd_##NAME(                \
        MbSimd_##S##_##N a, MbSimd_##S##_##N b                                 \
    ) {                                                                        \
        MbMask_##M##_##N out;                                                  \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = (MT)((a.lanes[i] OP b.lanes[i]) ? -1 : 0);          \
        }                                                                      \
        return out;                                                            \
    }

#define MB_SIMD_DEFINE_COMPARISONS(S, M, MT, N) \
MB_SIMD_DEFINE_COMPARE(S, M, MT, N, eq, ==)                                    \
    MB_SIMD_DEFINE_COMPARE(S, M, MT, N, ne, !=)                                \
    MB_SIMD_DEFINE_COMPARE(S, M, MT, N, lt, <)                                 \
    MB_SIMD_DEFINE_COMPARE(S, M, MT, N, le, <=)                                \
    MB_SIMD_DEFINE_COMPARE(S, M, MT, N, gt, >)                                 \
    MB_SIMD_DEFINE_COMPARE(S, M, MT, N, ge, >=)

#define MB_SIMD_DEFINE_SELECT(S, M, N) \
static inline MbSimd_##S##_##N mb_mask_##M##_##N##_select_##S(                 \
        MbMask_##M##_##N m,                                                    \
        MbSimd_##S##_##N true_vals, MbSimd_##S##_##N false_vals                \
    ) {                                                                        \
        MbSimd_##S##_##N out;                                                  \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = m.lanes[i] != 0                                     \
                ? true_vals.lanes[i] : false_vals.lanes[i];                    \
        }                                                                      \
        return out;                                                            \
    }

#define MB_SIMD_DEFINE_FLOAT(W, T, N, ABS) \
typedef struct MbSimd_f##W##_##N { T lanes[N]; } MbSimd_f##W##_##N;            \
    typedef struct MbSimdPair_f##W##_##N {                                     \
        MbSimd_f##W##_##N first;                                               \
        MbSimd_f##W##_##N second;                                              \
    } MbSimdPair_f##W##_##N;                                                   \
    MB_SIMD_DEFINE_ARRAY(T, f##W, N)                                           \
    MB_SIMD_DEFINE_BINARY(f##W, N, add, a.lanes[i] + b.lanes[i])               \
    MB_SIMD_DEFINE_BINARY(f##W, N, sub, a.lanes[i] - b.lanes[i])               \
    MB_SIMD_DEFINE_BINARY(f##W, N, mul, a.lanes[i] * b.lanes[i])               \
    MB_SIMD_DEFINE_BINARY(f##W, N, div, a.lanes[i] / b.lanes[i])               \
    MB_SIMD_DEFINE_BINARY(f##W, N, simd_min,                                   \
        mb_simd_min_f##W(a.lanes[i], b.lanes[i]))                              \
    MB_SIMD_DEFINE_BINARY(f##W, N, simd_max,                                   \
        mb_simd_max_f##W(a.lanes[i], b.lanes[i]))                              \
    MB_SIMD_DEFINE_COMPARISONS(f##W, i##W, int##W##_t, N)                      \
    MB_SIMD_DEFINE_SELECT(f##W, i##W, N)                                       \
    static inline const T *mb_simd_f##W##_##N##_as_array(                      \
        const MbSimd_f##W##_##N *v                                             \
    ) {                                                                        \
        if (v == NULL) { mb_simd_trap("as_array: null pointer"); }             \
        return v->lanes;                                                       \
    }                                                                          \
    static inline T *mb_simd_f##W##_##N##_as_mut_array(MbSimd_f##W##_##N *v) { \
        if (v == NULL) { mb_simd_trap("as_mut_array: null pointer"); }         \
        return v->lanes;                                                       \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_load_or(              \
        const T *ptr, size_t len, MbSimd_f##W##_##N def                        \
    ) {                                                                        \
        size_t count = len < (size_t)(N) ? len : (size_t)(N);                  \
        if (count > 0u) {                                                      \
            if (ptr == NULL) { mb_simd_trap("load_or: null pointer"); }        \
            memcpy(def.lanes, ptr, count * sizeof(T));                         \
        }                                                                      \
        return def;                                                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_load_or_default(      \
        const T *ptr, size_t len                                               \
    ) {                                                                        \
        return mb_simd_f##W##_##N##_load_or(                                   \
            ptr, len, mb_simd_f##W##_##N##_splat((T)0));                       \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_load_select(          \
        const T *ptr, size_t len, MbMask_i##W##_##N mask, MbSimd_f##W##_##N def \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N) && i < len; ++i) {                        \
            if (mask.lanes[i] != 0) {                                          \
                if (ptr == NULL) { mb_simd_trap("load_select: null pointer"); } \
                def.lanes[i] = ptr[i];                                         \
            }                                                                  \
        }                                                                      \
        return def;                                                            \
    }                                                                          \
    static inline void mb_simd_f##W##_##N##_store_select(                      \
        MbSimd_f##W##_##N v, T *ptr, size_t len, MbMask_i##W##_##N mask        \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N) && i < len; ++i) {                        \
            if (mask.lanes[i] != 0) {                                          \
                if (ptr == NULL) { mb_simd_trap("store_select: null pointer"); } \
                ptr[i] = v.lanes[i];                                           \
            }                                                                  \
        }                                                                      \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_neg(                  \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { v.lanes[i] = -v.lanes[i]; }       \
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_abs(                  \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { v.lanes[i] = ABS(v.lanes[i]); }   \
        return v;                                                              \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_simd_clamp(           \
        MbSimd_f##W##_##N v, MbSimd_f##W##_##N min, MbSimd_f##W##_##N max      \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            if (!(min.lanes[i] <= max.lanes[i])) {                             \
                mb_simd_trap("simd_clamp: unordered bounds");                  \
            }                                                                  \
        }                                                                      \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            if (v.lanes[i] < min.lanes[i]) { v.lanes[i] = min.lanes[i]; }      \
            if (v.lanes[i] > max.lanes[i]) { v.lanes[i] = max.lanes[i]; }      \
        }                                                                      \
        return v;                                                              \
    }                                                                          \
    static inline bool mb_simd_f##W##_##N##_eq(                                \
        MbSimd_f##W##_##N a, MbSimd_f##W##_##N b                               \
    ) {                                                                        \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            if (a.lanes[i] != b.lanes[i]) { return false; }                    \
        }                                                                      \
        return true;                                                           \
    }                                                                          \
    static inline T mb_simd_f##W##_##N##_reduce_sum(MbSimd_f##W##_##N v) {     \
        T acc = (T)-0.0;                                                       \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { acc += v.lanes[i]; }              \
        return acc;                                                            \
    }                                                                          \
    static inline T mb_simd_f##W##_##N##_reduce_product(MbSimd_f##W##_##N v) { \
        T acc = (T)1;                                                          \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { acc *= v.lanes[i]; }              \
        return acc;                                                            \
    }                                                                          \
    static inline T mb_simd_f##W##_##N##_reduce_min(MbSimd_f##W##_##N v) {     \
        T acc = v.lanes[0];                                                    \
        size_t i;                                                              \
        for (i = 1u; i < (size_t)(N); ++i) {                                   \
            acc = mb_simd_min_f##W(acc, v.lanes[i]);                           \
        }                                                                      \
        return acc;                                                            \
    }                                                                          \
    static inline T mb_simd_f##W##_##N##_reduce_max(MbSimd_f##W##_##N v) {     \
        T acc = v.lanes[0];                                                    \
        size_t i;                                                              \
        for (i = 1u; i < (size_t)(N); ++i) {                                   \
            acc = mb_simd_max_f##W(acc, v.lanes[i]);                           \
        }                                                                      \
        return acc;                                                            \
    }                                                                          \
    static inline MbSimd_u##W##_##N mb_simd_f##W##_##N##_to_bits(              \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        MbSimd_u##W##_##N out;                                                 \
        memcpy(out.lanes, v.lanes, sizeof(out.lanes));                         \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_from_bits(            \
        MbSimd_u##W##_##N v                                                    \
    ) {                                                                        \
        MbSimd_f##W##_##N out;                                                 \
        memcpy(out.lanes, v.lanes, sizeof(out.lanes));                         \
        return out;                                                            \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_simd_f##W##_##N##_is_nan(               \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        MbMask_i##W##_##N out;                                                 \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = (int##W##_t)(mb_simd_isnan_f##W(v.lanes[i]) ? -1 : 0); \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_simd_f##W##_##N##_is_finite(            \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        MbMask_i##W##_##N out;                                                 \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = (int##W##_t)(mb_simd_isfinite_f##W(v.lanes[i]) ? -1 : 0); \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbMask_i##W##_##N mb_simd_f##W##_##N##_is_sign_negative(     \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        MbMask_i##W##_##N out;                                                 \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = (int##W##_t)(mb_simd_signbit_f##W(v.lanes[i]) ? -1 : 0); \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimdPair_f##W##_##N mb_simd_f##W##_##N##_interleave(       \
        MbSimd_f##W##_##N a, MbSimd_f##W##_##N b                               \
    ) {                                                                        \
        MbSimdPair_f##W##_##N pair;                                            \
        size_t half = (size_t)(N) / 2u;                                        \
        size_t k;                                                              \
        for (k = 0u; k < half; ++k) {                                          \
            pair.first.lanes[2u * k] = a.lanes[k];                             \
            pair.first.lanes[2u * k + 1u] = b.lanes[k];                        \
            pair.second.lanes[2u * k] = a.lanes[half + k];                     \
            pair.second.lanes[2u * k + 1u] = b.lanes[half + k];                \
        }                                                                      \
        return pair;                                                           \
    }                                                                          \
    static inline MbSimdPair_f##W##_##N mb_simd_f##W##_##N##_deinterleave(     \
        MbSimd_f##W##_##N a, MbSimd_f##W##_##N b                               \
    ) {                                                                        \
        MbSimdPair_f##W##_##N pair;                                            \
        size_t half = (size_t)(N) / 2u;                                        \
        size_t k;                                                              \
        for (k = 0u; k < half; ++k) {                                          \
            pair.first.lanes[k] = a.lanes[2u * k];                             \
            pair.second.lanes[k] = a.lanes[2u * k + 1u];                       \
            pair.first.lanes[half + k] = b.lanes[2u * k];                      \
            pair.second.lanes[half + k] = b.lanes[2u * k + 1u];                \
        }                                                                      \
        return pair;                                                           \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_rotate_elements_left( \
        MbSimd_f##W##_##N v, size_t offset                                     \
    ) {                                                                        \
        MbSimd_f##W##_##N out;                                                 \
        size_t shift = offset % (size_t)(N);                                   \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = v.lanes[(i + shift) % (size_t)(N)];                 \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_rotate_elements_right( \
        MbSimd_f##W##_##N v, size_t offset                                     \
    ) {                                                                        \
        return mb_simd_f##W##_##N##_rotate_elements_left(                      \
            v, (size_t)(N) - offset % (size_t)(N));                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_reverse(              \
        MbSimd_f##W##_##N v                                                    \
    ) {                                                                        \
        MbSimd_f##W##_##N out;                                                 \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            out.lanes[i] = v.lanes[(size_t)(N) - 1u - i];                      \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_swizzle(              \
        MbSimd_f##W##_##N v, const size_t indices[N]                           \
    ) {                                                                        \
        MbSimd_f##W##_##N out;                                                 \
        size_t i;                                                              \
        if (indices == NULL) { mb_simd_trap("swizzle: null indices"); }        \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            size_t idx = indices[i];                                           \
            if (idx >= (size_t)(N)) {                                          \
                mb_simd_trap("swizzle: lane index out of bounds");             \
            }                                                                  \
            out.lanes[i] = v.lanes[idx];                                       \
        }                                                                      \
        return out;                                                            \
    }                                                                          \
    static inline MbSimd_f##W##_##N mb_simd_f##W##_##N##_concat_swizzle(       \
        MbSimd_f##W##_##N first, MbSimd_f##W##_##N second,                     \
        const size_t indices[N]                                                \
    ) {                                                                        \
        MbSimd_f##W##_##N out;                                                 \
        size_t i;                                                              \
        if (indices == NULL) { mb_simd_trap("concat_swizzle: null indices"); } \
        for (i = 0u; i < (size_t)(N); ++i) {                                   \
            size_t idx = indices[i];                                           \
            if (idx < (size_t)(N)) {                                           \
                out.lanes[i] = first.lanes[idx];                               \
            } else if (idx < (size_t)(N) * 2u) {                               \
                out.lanes[i] = second.lanes[idx - (size_t)(N)];                \
            } else {                                                           \
                mb_simd_trap("concat_swizzle: lane index out of bounds");      \
            }                                                                  \
        }                                                                      \
        return out;                                                            \
    }

MB_SIMD_DEFINE_FLOAT(32, float, 2, mb_simd_abs_f32)
MB_SIMD_DEFINE_FLOAT(32, float, 4, mb_simd_abs_f32)
MB_SIMD_DEFINE_FLOAT(32, float, 8, mb_simd_abs_f32)
MB_SIMD_DEFINE_FLOAT(32, float, 16, mb_simd_abs_f32)
MB_SIMD_DEFINE_FLOAT(64, double, 2, mb_simd_abs_f64)
MB_SIMD_DEFINE_FLOAT(64, double, 4, mb_simd_abs_f64)
MB_SIMD_DEFINE_FLOAT(64, double, 8, mb_simd_abs_f64)
#undef MB_SIMD_DEFINE_FLOAT

/* Saturation bounds are exact powers of two, not rounded integer maxima.
 * Every C float-to-integer cast below is strictly inside its valid range. */

#define MB_SIMD_FLOAT_INT_SCALAR(W, T, UPPER, LOWER) \
static inline uint##W##_t mb_simd_cast_f##W##_u##W##_scalar(T v) {             \
        if (mb_simd_isnan_f##W(v) || v <= (T)0) { return (uint##W##_t)0; }     \
        if (v >= (UPPER)) { return UINT##W##_MAX; }                            \
        return (uint##W##_t)v;                                                 \
    }                                                                          \
    static inline int##W##_t mb_simd_cast_f##W##_i##W##_scalar(T v) {          \
        if (mb_simd_isnan_f##W(v)) { return (int##W##_t)0; }                   \
        if (v <= -(LOWER)) { return INT##W##_MIN; }                            \
        if (v >= (LOWER)) { return INT##W##_MAX; }                             \
        return (int##W##_t)v;                                                  \
    }

MB_SIMD_FLOAT_INT_SCALAR(32, float, 0x1p32f, 0x1p31f)
MB_SIMD_FLOAT_INT_SCALAR(64, double, 0x1p64, 0x1p63)
#undef MB_SIMD_FLOAT_INT_SCALAR

/* Rust narrows to the nearest IEEE value (ties to even), including infinity.
 * Guard values beyond f32's finite range before using the ISO C conversion. */
static inline float mb_simd_cast_f64_f32_scalar(double v) {
    if (v > 0x1.fffffep127) {
        return v < 0x1.ffffffp127 ? 0x1.fffffep127f : mb_simd_u32_bits_to_f32(0x7F800000u);
    }
    if (v < -0x1.fffffep127) {
        return v > -0x1.ffffffp127 ? -0x1.fffffep127f : mb_simd_u32_bits_to_f32(0xFF800000u);
    }
    return (float)v;
}

#define MB_SIMD_CAST_FLOAT(S, D, DT, N, EXPR) \
static inline MbSimd_##D##_##N mb_simd_cast_##S##_##D##_##N(                   \
        MbSimd_##S##_##N v                                                     \
    ) {                                                                        \
        MbSimd_##D##_##N out;                                                  \
        size_t i;                                                              \
        for (i = 0u; i < (size_t)(N); ++i) { out.lanes[i] = (DT)(EXPR); }      \
        return out;                                                            \
    }

#define MB_SIMD_CAST_FLOAT_INT(W, T, N) \
MB_SIMD_CAST_FLOAT(f##W, u##W, uint##W##_t, N,                                 \
        mb_simd_cast_f##W##_u##W##_scalar(v.lanes[i]))                         \
    MB_SIMD_CAST_FLOAT(f##W, i##W, int##W##_t, N,                              \
        mb_simd_cast_f##W##_i##W##_scalar(v.lanes[i]))                         \
    MB_SIMD_CAST_FLOAT(u##W, f##W, T, N, v.lanes[i])                           \
    MB_SIMD_CAST_FLOAT(i##W, f##W, T, N, v.lanes[i])

MB_SIMD_CAST_FLOAT_INT(32, float, 2)
MB_SIMD_CAST_FLOAT_INT(32, float, 4)
MB_SIMD_CAST_FLOAT_INT(32, float, 8)
MB_SIMD_CAST_FLOAT_INT(32, float, 16)
MB_SIMD_CAST_FLOAT_INT(64, double, 2)
MB_SIMD_CAST_FLOAT_INT(64, double, 4)
MB_SIMD_CAST_FLOAT_INT(64, double, 8)
#undef MB_SIMD_CAST_FLOAT_INT

MB_SIMD_CAST_FLOAT(f32, f64, double, 2, v.lanes[i])
MB_SIMD_CAST_FLOAT(f64, f32, float, 2,
    mb_simd_cast_f64_f32_scalar(v.lanes[i]))

MB_SIMD_CAST_FLOAT(f32, f64, double, 4, v.lanes[i])
MB_SIMD_CAST_FLOAT(f64, f32, float, 4,
    mb_simd_cast_f64_f32_scalar(v.lanes[i]))

MB_SIMD_CAST_FLOAT(f32, f64, double, 8, v.lanes[i])
MB_SIMD_CAST_FLOAT(f64, f32, float, 8,
    mb_simd_cast_f64_f32_scalar(v.lanes[i]))

#undef MB_SIMD_CAST_FLOAT

/* Pointer-sized lanes have distinct public types, even on targets where their
 * widths match i32/i64. Signed operations wrap through unsigned arithmetic. */
typedef char MbSimdPointerWidthCheck[
    (sizeof(size_t) == sizeof(ptrdiff_t)
        && PTRDIFF_MAX == (SIZE_MAX >> 1)) ? 1 : -1];

static inline ptrdiff_t mb_simd_bits_usize_to_isize(size_t v) {
    ptrdiff_t out = 0;
    memcpy(&out, &v, sizeof(out));
    return out;
}

static inline ptrdiff_t mb_simd_add_isize(ptrdiff_t a, ptrdiff_t b) {
    size_t bits = (size_t)((uintmax_t)(size_t)a + (uintmax_t)(size_t)b);
    return mb_simd_bits_usize_to_isize(bits);
}

static inline ptrdiff_t mb_simd_sub_isize(ptrdiff_t a, ptrdiff_t b) {
    size_t bits = (size_t)((uintmax_t)(size_t)a - (uintmax_t)(size_t)b);
    return mb_simd_bits_usize_to_isize(bits);
}

#define MB_SIMD_DECLARE_POINTER(N) \
typedef struct MbSimd_usize_##N { size_t lanes[N]; } MbSimd_usize_##N;         \
    typedef struct MbSimd_isize_##N { ptrdiff_t lanes[N]; } MbSimd_isize_##N;  \
    typedef struct MbMask_isize_##N { ptrdiff_t lanes[N]; } MbMask_isize_##N;

MB_SIMD_DECLARE_POINTER(2)
MB_SIMD_DECLARE_POINTER(4)
MB_SIMD_DECLARE_POINTER(8)
#undef MB_SIMD_DECLARE_POINTER

#define MB_SIMD_DEFINE_POINTER(N) \
MB_SIMD_DEFINE_ARRAY(size_t, usize, N)                                         \
    MB_SIMD_DEFINE_ARRAY(ptrdiff_t, isize, N)                                  \
    MB_SIMD_DEFINE_BINARY(usize, N, add,                                       \
        (size_t)((uintmax_t)a.lanes[i] + (uintmax_t)b.lanes[i]))               \
    MB_SIMD_DEFINE_BINARY(usize, N, sub,                                       \
        (size_t)((uintmax_t)a.lanes[i] - (uintmax_t)b.lanes[i]))               \
    MB_SIMD_DEFINE_BINARY(usize, N, and, (size_t)(a.lanes[i] & b.lanes[i]))    \
    MB_SIMD_DEFINE_BINARY(usize, N, or, (size_t)(a.lanes[i] | b.lanes[i]))     \
    MB_SIMD_DEFINE_BINARY(usize, N, xor, (size_t)(a.lanes[i] ^ b.lanes[i]))    \
    MB_SIMD_DEFINE_BINARY(isize, N, add,                                       \
        mb_simd_add_isize(a.lanes[i], b.lanes[i]))                             \
    MB_SIMD_DEFINE_BINARY(isize, N, sub,                                       \
        mb_simd_sub_isize(a.lanes[i], b.lanes[i]))                             \
    MB_SIMD_DEFINE_BINARY(isize, N, and,                                       \
        mb_simd_bits_usize_to_isize((size_t)a.lanes[i] & (size_t)b.lanes[i]))  \
    MB_SIMD_DEFINE_BINARY(isize, N, or,                                        \
        mb_simd_bits_usize_to_isize((size_t)a.lanes[i] | (size_t)b.lanes[i]))  \
    MB_SIMD_DEFINE_BINARY(isize, N, xor,                                       \
        mb_simd_bits_usize_to_isize((size_t)a.lanes[i] ^ (size_t)b.lanes[i]))  \
    MB_SIMD_DEFINE_COMPARISONS(usize, isize, ptrdiff_t, N)                     \
    MB_SIMD_DEFINE_COMPARISONS(isize, isize, ptrdiff_t, N)                     \
    MB_SIMD_DEFINE_SELECT(usize, isize, N)                                     \
    MB_SIMD_DEFINE_SELECT(isize, isize, N)

MB_SIMD_DEFINE_POINTER(2)
MB_SIMD_DEFINE_POINTER(4)
MB_SIMD_DEFINE_POINTER(8)
#undef MB_SIMD_DEFINE_POINTER

#define MB_SIMD_DEFINE_POINTER_MASK(N)                                               \
    static inline MbMask_isize_##N mb_mask_isize_##N##_splat(bool val) {      \
        MbMask_isize_##N out;                                                  \
        ptrdiff_t lane = (ptrdiff_t)(val ? -1 : 0);                           \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = lane;                                                \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_from_array(            \
        const bool arr[N]                                                       \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        if (arr == NULL) { mb_simd_trap("mask from_array: null pointer"); }     \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)(arr[i] ? -1 : 0);                       \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline void mb_mask_isize_##N##_to_array(                           \
        MbMask_isize_##N m, bool out[N]                                        \
    ) {                                                                         \
        size_t i;                                                               \
        if (out == NULL) { mb_simd_trap("mask to_array: null pointer"); }       \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out[i] = (m.lanes[i] != 0);                                         \
        }                                                                       \
    }                                                                           \
    static inline bool mb_mask_isize_##N##_test(                               \
        MbMask_isize_##N m, size_t idx                                         \
    ) {                                                                         \
        if (idx >= (size_t)(N)) { mb_simd_trap("mask test: index out of bounds"); } \
        return m.lanes[idx] != 0;                                               \
    }                                                                           \
    static inline void mb_mask_isize_##N##_set(                                \
        MbMask_isize_##N *m, size_t idx, bool val                              \
    ) {                                                                         \
        if (m == NULL) { mb_simd_trap("mask set: null pointer"); }              \
        if (idx >= (size_t)(N)) { mb_simd_trap("mask set: index out of bounds"); } \
        m->lanes[idx] = (ptrdiff_t)(val ? -1 : 0);                             \
    }                                                                           \
    static inline uint64_t mb_mask_isize_##N##_to_bitmask(                     \
        MbMask_isize_##N m                                                     \
    ) {                                                                         \
        uint64_t bits = UINT64_C(0);                                            \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) {                                              \
                bits |= (UINT64_C(1) << (unsigned int)i);                       \
            }                                                                   \
        }                                                                       \
        return bits;                                                            \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_from_bitmask(          \
        uint64_t bitmask                                                        \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            bool set = ((bitmask >> (unsigned int)i) & UINT64_C(1)) != UINT64_C(0); \
            out.lanes[i] = (ptrdiff_t)(set ? -1 : 0);                          \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_mask_isize_##N##_any(MbMask_isize_##N m) {          \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) { return true; }                               \
        }                                                                       \
        return false;                                                           \
    }                                                                           \
    static inline bool mb_mask_isize_##N##_all(MbMask_isize_##N m) {          \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] == 0) { return false; }                              \
        }                                                                       \
        return true;                                                            \
    }                                                                           \
    static inline MbSimdOptUsize mb_mask_isize_##N##_first_set(                \
        MbMask_isize_##N m                                                     \
    ) {                                                                         \
        MbSimdOptUsize res = { 0u, false };                                     \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if (m.lanes[i] != 0) {                                              \
                res.val = i;                                                    \
                res.is_some = true;                                             \
                return res;                                                     \
            }                                                                   \
        }                                                                       \
        return res;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_and(                   \
        MbMask_isize_##N a, MbMask_isize_##N b                                \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)((a.lanes[i] != 0 && b.lanes[i] != 0) ? -1 : 0); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_or(                    \
        MbMask_isize_##N a, MbMask_isize_##N b                                \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)((a.lanes[i] != 0 || b.lanes[i] != 0) ? -1 : 0); \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_xor(                   \
        MbMask_isize_##N a, MbMask_isize_##N b                                \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            bool ta = (a.lanes[i] != 0);                                        \
            bool tb = (b.lanes[i] != 0);                                        \
            out.lanes[i] = (ptrdiff_t)((ta != tb) ? -1 : 0);                   \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_not(                   \
        MbMask_isize_##N a                                                     \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)((a.lanes[i] != 0) ? 0 : -1);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline bool mb_mask_isize_##N##_eq(                                 \
        MbMask_isize_##N a, MbMask_isize_##N b                                \
    ) {                                                                         \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            if ((a.lanes[i] != 0) != (b.lanes[i] != 0)) { return false; }       \
        }                                                                       \
        return true;                                                            \
    }                                                                           \
    static inline MbSimd_isize_##N mb_mask_isize_##N##_to_simd(               \
        MbMask_isize_##N m                                                     \
    ) {                                                                         \
        MbSimd_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)((m.lanes[i] != 0) ? -1 : 0);            \
        }                                                                       \
        return out;                                                             \
    }                                                                           \
    static inline MbMask_isize_##N mb_mask_isize_##N##_from_simd(             \
        MbSimd_isize_##N v                                                     \
    ) {                                                                         \
        MbMask_isize_##N out;                                                  \
        size_t i;                                                               \
        for (i = 0u; i < (size_t)(N); ++i) {                                    \
            out.lanes[i] = (ptrdiff_t)((v.lanes[i] != 0) ? -1 : 0);            \
        }                                                                       \
        return out;                                                             \
    }

MB_SIMD_DEFINE_POINTER_MASK(2)
MB_SIMD_DEFINE_POINTER_MASK(4)
MB_SIMD_DEFINE_POINTER_MASK(8)
#undef MB_SIMD_DEFINE_POINTER_MASK

#undef MB_SIMD_DEFINE_ARRAY
#undef MB_SIMD_DEFINE_BINARY
#undef MB_SIMD_DEFINE_COMPARE
#undef MB_SIMD_DEFINE_COMPARISONS
#undef MB_SIMD_DEFINE_SELECT

#undef MB_SIMD_CAST_UU
#undef MB_SIMD_CAST_US
#undef MB_SIMD_CAST_SU
#undef MB_SIMD_CAST_SS

#endif /* MBLAZE_SIMD_H */
