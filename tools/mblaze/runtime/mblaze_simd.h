#ifndef MBLAZE_SIMD_H
#define MBLAZE_SIMD_H

/*
 * mblaze_simd.h — Pure scalar ISO C99 runtime shim for Rust `core::simd::Simd<T, N>`
 * and `core::simd::Mask<T, N>`.
 *
 * Covers every SIMD type and operation used across blaze-bootstrap's portable_simd
 * closure (`blaze-blake3`, `blaze-columns`, `blaze-deflate`, `blaze-hex`, `blaze-lex`,
 * `blaze-solve`, `blaze-sort`, `blaze-std`, `blaze-text`, `blaze-ty`):
 *
 *   Unsigned vector types:
 *     MbSimd_u8_8,  MbSimd_u8_16,  MbSimd_u8_32,  MbSimd_u8_64
 *     MbSimd_u16_8, MbSimd_u16_16, MbSimd_u16_32
 *     MbSimd_u32_2, MbSimd_u32_4,  MbSimd_u32_8,  MbSimd_u32_16, MbSimd_u32_32
 *     MbSimd_u64_2, MbSimd_u64_4,  MbSimd_u64_8
 *
 *   Signed vector types (matching Mask::to_simd / from_simd and signed casts):
 *     MbSimd_i8_8,  MbSimd_i8_16,  MbSimd_i8_32,  MbSimd_i8_64
 *     MbSimd_i16_8, MbSimd_i16_16, MbSimd_i16_32
 *     MbSimd_i32_2, MbSimd_i32_4,  MbSimd_i32_8,  MbSimd_i32_16, MbSimd_i32_32
 *     MbSimd_i64_2, MbSimd_i64_4,  MbSimd_i64_8
 *
 *   Matching lane-mask types (-1 = true, 0 = false; LSB = lane 0 in to_bitmask):
 *     MbMask_i8_8,  MbMask_i8_16,  MbMask_i8_32,  MbMask_i8_64
 *     MbMask_i16_8, MbMask_i16_16, MbMask_i16_32
 *     MbMask_i32_2, MbMask_i32_4,  MbMask_i32_8,  MbMask_i32_16, MbMask_i32_32
 *     MbMask_i64_2, MbMask_i64_4,  MbMask_i64_8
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

MB_SIMD_DECLARE_FAMILY(8, 8);
MB_SIMD_DECLARE_FAMILY(8, 16);
MB_SIMD_DECLARE_FAMILY(8, 32);
MB_SIMD_DECLARE_FAMILY(8, 64);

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

MB_SIMD_DEFINE_MASK(8, 8)
MB_SIMD_DEFINE_MASK(8, 16)
MB_SIMD_DEFINE_MASK(8, 32)
MB_SIMD_DEFINE_MASK(8, 64)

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

MB_SIMD_DEFINE_UINT(8, 8)
MB_SIMD_DEFINE_UINT(8, 16)
MB_SIMD_DEFINE_UINT(8, 32)
MB_SIMD_DEFINE_UINT(8, 64)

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

MB_SIMD_DEFINE_SINT(8, 8)
MB_SIMD_DEFINE_SINT(8, 16)
MB_SIMD_DEFINE_SINT(8, 32)
MB_SIMD_DEFINE_SINT(8, 64)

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

/* N = 2: {32, 64} */
MB_SIMD_CAST_UU(32, 64, 2)
MB_SIMD_CAST_UU(64, 32, 2)
MB_SIMD_CAST_US(32, 32, 2)
MB_SIMD_CAST_US(32, 64, 2)
MB_SIMD_CAST_US(64, 32, 2)
MB_SIMD_CAST_US(64, 64, 2)
MB_SIMD_CAST_SU(32, 32, 2)
MB_SIMD_CAST_SU(32, 64, 2)
MB_SIMD_CAST_SU(64, 32, 2)
MB_SIMD_CAST_SU(64, 64, 2)
MB_SIMD_CAST_SS(32, 64, 2)
MB_SIMD_CAST_SS(64, 32, 2)

/* N = 4: {32, 64} (blaze-columns u32x4 -> u64x4) */
MB_SIMD_CAST_UU(32, 64, 4)
MB_SIMD_CAST_UU(64, 32, 4)
MB_SIMD_CAST_US(32, 32, 4)
MB_SIMD_CAST_US(32, 64, 4)
MB_SIMD_CAST_US(64, 32, 4)
MB_SIMD_CAST_US(64, 64, 4)
MB_SIMD_CAST_SU(32, 32, 4)
MB_SIMD_CAST_SU(32, 64, 4)
MB_SIMD_CAST_SU(64, 32, 4)
MB_SIMD_CAST_SU(64, 64, 4)
MB_SIMD_CAST_SS(32, 64, 4)
MB_SIMD_CAST_SS(64, 32, 4)

/* N = 8: {8, 16, 32, 64} */
MB_SIMD_CAST_UU(8, 16, 8)
MB_SIMD_CAST_UU(8, 32, 8)
MB_SIMD_CAST_UU(8, 64, 8)
MB_SIMD_CAST_UU(16, 8, 8)
MB_SIMD_CAST_UU(16, 32, 8)
MB_SIMD_CAST_UU(16, 64, 8)
MB_SIMD_CAST_UU(32, 8, 8)
MB_SIMD_CAST_UU(32, 16, 8)
MB_SIMD_CAST_UU(32, 64, 8)
MB_SIMD_CAST_UU(64, 8, 8)
MB_SIMD_CAST_UU(64, 16, 8)
MB_SIMD_CAST_UU(64, 32, 8)

MB_SIMD_CAST_US(8, 8, 8)
MB_SIMD_CAST_US(16, 16, 8)
MB_SIMD_CAST_US(32, 32, 8)
MB_SIMD_CAST_US(64, 64, 8)
MB_SIMD_CAST_SU(8, 8, 8)
MB_SIMD_CAST_SU(16, 16, 8)
MB_SIMD_CAST_SU(32, 32, 8)
MB_SIMD_CAST_SU(64, 64, 8)

MB_SIMD_CAST_SS(8, 16, 8)
MB_SIMD_CAST_SS(8, 32, 8)
MB_SIMD_CAST_SS(8, 64, 8)
MB_SIMD_CAST_SS(16, 8, 8)
MB_SIMD_CAST_SS(16, 32, 8)
MB_SIMD_CAST_SS(16, 64, 8)
MB_SIMD_CAST_SS(32, 8, 8)
MB_SIMD_CAST_SS(32, 16, 8)
MB_SIMD_CAST_SS(32, 64, 8)
MB_SIMD_CAST_SS(64, 8, 8)
MB_SIMD_CAST_SS(64, 16, 8)
MB_SIMD_CAST_SS(64, 32, 8)

/* N = 16: {8, 16, 32} (blaze-lex i8x16 -> u8x16, widening casts) */
MB_SIMD_CAST_UU(8, 16, 16)
MB_SIMD_CAST_UU(8, 32, 16)
MB_SIMD_CAST_UU(16, 8, 16)
MB_SIMD_CAST_UU(16, 32, 16)
MB_SIMD_CAST_UU(32, 8, 16)
MB_SIMD_CAST_UU(32, 16, 16)

MB_SIMD_CAST_US(8, 8, 16)
MB_SIMD_CAST_US(8, 16, 16)
MB_SIMD_CAST_US(8, 32, 16)
MB_SIMD_CAST_US(16, 16, 16)
MB_SIMD_CAST_US(32, 32, 16)

MB_SIMD_CAST_SU(8, 8, 16)
MB_SIMD_CAST_SU(8, 16, 16)
MB_SIMD_CAST_SU(8, 32, 16)
MB_SIMD_CAST_SU(16, 16, 16)
MB_SIMD_CAST_SU(32, 32, 16)

MB_SIMD_CAST_SS(8, 16, 16)
MB_SIMD_CAST_SS(8, 32, 16)
MB_SIMD_CAST_SS(16, 8, 16)
MB_SIMD_CAST_SS(16, 32, 16)
MB_SIMD_CAST_SS(32, 8, 16)
MB_SIMD_CAST_SS(32, 16, 16)

/* N = 32: {8, 16, 32} (blaze-deflate u8x32 -> u16x32 -> u32x32) */
MB_SIMD_CAST_UU(8, 16, 32)
MB_SIMD_CAST_UU(8, 32, 32)
MB_SIMD_CAST_UU(16, 8, 32)
MB_SIMD_CAST_UU(16, 32, 32)
MB_SIMD_CAST_UU(32, 8, 32)
MB_SIMD_CAST_UU(32, 16, 32)

MB_SIMD_CAST_US(8, 8, 32)
MB_SIMD_CAST_US(16, 16, 32)
MB_SIMD_CAST_US(32, 32, 32)
MB_SIMD_CAST_SU(8, 8, 32)
MB_SIMD_CAST_SU(16, 16, 32)
MB_SIMD_CAST_SU(32, 32, 32)

MB_SIMD_CAST_SS(8, 16, 32)
MB_SIMD_CAST_SS(8, 32, 32)
MB_SIMD_CAST_SS(16, 8, 32)
MB_SIMD_CAST_SS(16, 32, 32)
MB_SIMD_CAST_SS(32, 8, 32)
MB_SIMD_CAST_SS(32, 16, 32)

/* N = 64: {8} */
MB_SIMD_CAST_US(8, 8, 64)
MB_SIMD_CAST_SU(8, 8, 64)

#undef MB_SIMD_CAST_UU
#undef MB_SIMD_CAST_US
#undef MB_SIMD_CAST_SU
#undef MB_SIMD_CAST_SS

#endif /* MBLAZE_SIMD_H */
