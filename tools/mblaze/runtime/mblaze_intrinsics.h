#ifndef MBLAZE_INTRINSICS_H
#define MBLAZE_INTRINSICS_H

/*
 * mblaze_intrinsics.h — Pure ISO C99 bit, integer, branch, and memory intrinsics
 * for mblaze Stage-0/Stage-1 codegen (blaze-own, blaze-mem, blaze-cas, bstd, blaze-emit).
 *
 * Design guarantees:
 *   - Compiles cleanly under -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion
 *     with AddressSanitizer and UndefinedBehaviorSanitizer enabled.
 *   - Zero signed integer overflow UB, zero shift-width UB, zero strict-aliasing UB,
 *     zero NULL-with-zero-len libc memcpy/memmove/memset/memcmp UB.
 *   - Co-includable standalone OR after mblaze_rt.h / mblaze_core.h with zero duplicate symbols.
 */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Internal trap & safe bit-reinterpretation helpers (zero signed UB)
 * ------------------------------------------------------------------------- */

static inline void mb_intr_trap(const char *kind) {
    (void)fprintf(stderr, "mblaze intrinsics trap: %s\n", kind != NULL ? kind : "unknown");
    abort();
}

static inline int8_t mb_bits_u8_to_i8(uint8_t u) {
    int8_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int16_t mb_bits_u16_to_i16(uint16_t u) {
    int16_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int32_t mb_bits_u32_to_i32(uint32_t u) {
    int32_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int64_t mb_bits_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline ptrdiff_t mb_bits_usize_to_isize(size_t u) {
    ptrdiff_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint8_t mb_bits_i8_to_u8(int8_t s) {
    uint8_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint16_t mb_bits_i16_to_u16(int16_t s) {
    uint16_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint32_t mb_bits_i32_to_u32(int32_t s) {
    uint32_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline uint64_t mb_bits_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline size_t mb_bits_isize_to_usize(ptrdiff_t s) {
    size_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

/* -------------------------------------------------------------------------
 * Branch hints, black_box, and safe C99 assume
 * ------------------------------------------------------------------------- */

static inline bool mb_likely(bool cond) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_expect(cond ? 1 : 0, 1) != 0;
#else
    return cond;
#endif
}

static inline bool mb_unlikely(bool cond) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_expect(cond ? 1 : 0, 0) != 0;
#else
    return cond;
#endif
}

#define MB_LIKELY(x) mb_likely((x) != 0)
#define MB_UNLIKELY(x) mb_unlikely((x) != 0)

/*
 * Safe ISO C99 assume: never invokes UB when violated. Define MBLAZE_CHECK_ASSUME
 * to trap on violated invariants during verification runs.
 */
static inline void mb_assume(bool cond) {
#if defined(MBLAZE_CHECK_ASSUME)
    if (!cond) {
        mb_intr_trap("assume violated");
    }
#else
    (void)cond;
#endif
}

static inline bool mb_black_box_bool(bool x) { volatile bool v = x; return v; }
static inline uint8_t mb_black_box_u8(uint8_t x) { volatile uint8_t v = x; return v; }
static inline uint16_t mb_black_box_u16(uint16_t x) { volatile uint16_t v = x; return v; }
static inline uint32_t mb_black_box_u32(uint32_t x) { volatile uint32_t v = x; return v; }
static inline uint64_t mb_black_box_u64(uint64_t x) { volatile uint64_t v = x; return v; }
static inline size_t mb_black_box_usize(size_t x) { volatile size_t v = x; return v; }
static inline int8_t mb_black_box_i8(int8_t x) { volatile int8_t v = x; return v; }
static inline int16_t mb_black_box_i16(int16_t x) { volatile int16_t v = x; return v; }
static inline int32_t mb_black_box_i32(int32_t x) { volatile int32_t v = x; return v; }
static inline int64_t mb_black_box_i64(int64_t x) { volatile int64_t v = x; return v; }
static inline ptrdiff_t mb_black_box_isize(ptrdiff_t x) { volatile ptrdiff_t v = x; return v; }

static inline void *mb_black_box_ptr(void *p) {
    void *volatile v = p;
    return v;
}

static inline const void *mb_black_box_const_ptr(const void *p) {
    const void *volatile v = p;
    return v;
}

static inline void mb_black_box_bytes(void *ptr, size_t len) {
    void *volatile p = ptr;
    volatile size_t n = len;
    if (p != NULL && n > 0u) {
        volatile uint8_t *b = (volatile uint8_t *)p;
        uint8_t first = b[0];
        b[0] = first;
    }
}

/* -------------------------------------------------------------------------
 * Bit counting: leading_zeros, trailing_zeros, count_ones
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
static inline uint32_t mb_clz_u32(uint32_t x) {
    uint32_t n = 32u;
    if (x == 0u) { return 32u; }
    if ((x & 0xFFFF0000u) != 0u) { n -= 16u; x >>= 16u; }
    if ((x & 0x0000FF00u) != 0u) { n -= 8u; x >>= 8u; }
    if ((x & 0x000000F0u) != 0u) { n -= 4u; x >>= 4u; }
    if ((x & 0x0000000Cu) != 0u) { n -= 2u; x >>= 2u; }
    if ((x & 0x00000002u) != 0u) { n -= 1u; x >>= 1u; }
    return n - x;
}

static inline uint32_t mb_clz_u64(uint64_t x) {
    uint32_t hi;
    if (x == 0u) { return 64u; }
    hi = (uint32_t)(x >> 32u);
    if (hi != 0u) { return mb_clz_u32(hi); }
    return 32u + mb_clz_u32((uint32_t)x);
}

static inline uint32_t mb_ctz_u32(uint32_t x) {
    uint32_t n = 0u;
    if (x == 0u) { return 32u; }
    if ((x & 0x0000FFFFu) == 0u) { n += 16u; x >>= 16u; }
    if ((x & 0x000000FFu) == 0u) { n += 8u; x >>= 8u; }
    if ((x & 0x0000000Fu) == 0u) { n += 4u; x >>= 4u; }
    if ((x & 0x00000003u) == 0u) { n += 2u; x >>= 2u; }
    if ((x & 0x00000001u) == 0u) { n += 1u; }
    return n;
}

static inline uint32_t mb_ctz_u64(uint64_t x) {
    uint32_t lo;
    if (x == 0u) { return 64u; }
    lo = (uint32_t)x;
    if (lo != 0u) { return mb_ctz_u32(lo); }
    return 32u + mb_ctz_u32((uint32_t)(x >> 32u));
}

static inline uint32_t mb_popcnt_u64(uint64_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        c += 1u;
    }
    return c;
}
#endif /* MBLAZE_CORE_H */

static inline uint32_t mb_leading_zeros_u8(uint8_t x) {
    return (x == 0u) ? 8u : (mb_clz_u32((uint32_t)x) - 24u);
}

static inline uint32_t mb_leading_zeros_u16(uint16_t x) {
    return (x == 0u) ? 16u : (mb_clz_u32((uint32_t)x) - 16u);
}

static inline uint32_t mb_leading_zeros_u32(uint32_t x) {
    return mb_clz_u32(x);
}

static inline uint32_t mb_leading_zeros_u64(uint64_t x) {
    return mb_clz_u64(x);
}

static inline uint32_t mb_leading_zeros_usize(size_t x) {
#if SIZE_MAX == UINT32_MAX
    return mb_clz_u32((uint32_t)x);
#else
    return mb_clz_u64((uint64_t)x);
#endif
}

static inline uint32_t mb_leading_zeros_i8(int8_t x) { return mb_leading_zeros_u8(mb_bits_i8_to_u8(x)); }
static inline uint32_t mb_leading_zeros_i16(int16_t x) { return mb_leading_zeros_u16(mb_bits_i16_to_u16(x)); }
static inline uint32_t mb_leading_zeros_i32(int32_t x) { return mb_leading_zeros_u32(mb_bits_i32_to_u32(x)); }
static inline uint32_t mb_leading_zeros_i64(int64_t x) { return mb_leading_zeros_u64(mb_bits_i64_to_u64(x)); }
static inline uint32_t mb_leading_zeros_isize(ptrdiff_t x) { return mb_leading_zeros_usize(mb_bits_isize_to_usize(x)); }

static inline uint32_t mb_trailing_zeros_u8(uint8_t x) {
    return (x == 0u) ? 8u : mb_ctz_u32((uint32_t)x);
}

static inline uint32_t mb_trailing_zeros_u16(uint16_t x) {
    return (x == 0u) ? 16u : mb_ctz_u32((uint32_t)x);
}

static inline uint32_t mb_trailing_zeros_u32(uint32_t x) {
    return mb_ctz_u32(x);
}

static inline uint32_t mb_trailing_zeros_u64(uint64_t x) {
    return mb_ctz_u64(x);
}

static inline uint32_t mb_trailing_zeros_usize(size_t x) {
#if SIZE_MAX == UINT32_MAX
    return mb_ctz_u32((uint32_t)x);
#else
    return mb_ctz_u64((uint64_t)x);
#endif
}

static inline uint32_t mb_trailing_zeros_i8(int8_t x) { return mb_trailing_zeros_u8(mb_bits_i8_to_u8(x)); }
static inline uint32_t mb_trailing_zeros_i16(int16_t x) { return mb_trailing_zeros_u16(mb_bits_i16_to_u16(x)); }
static inline uint32_t mb_trailing_zeros_i32(int32_t x) { return mb_trailing_zeros_u32(mb_bits_i32_to_u32(x)); }
static inline uint32_t mb_trailing_zeros_i64(int64_t x) { return mb_trailing_zeros_u64(mb_bits_i64_to_u64(x)); }
static inline uint32_t mb_trailing_zeros_isize(ptrdiff_t x) { return mb_trailing_zeros_usize(mb_bits_isize_to_usize(x)); }

static inline uint32_t mb_count_ones_u8(uint8_t x) { return mb_popcnt_u64((uint64_t)x); }
static inline uint32_t mb_count_ones_u16(uint16_t x) { return mb_popcnt_u64((uint64_t)x); }
static inline uint32_t mb_count_ones_u32(uint32_t x) { return mb_popcnt_u64((uint64_t)x); }
static inline uint32_t mb_count_ones_u64(uint64_t x) { return mb_popcnt_u64(x); }
static inline uint32_t mb_count_ones_usize(size_t x) { return mb_popcnt_u64((uint64_t)x); }
static inline uint32_t mb_count_ones_i8(int8_t x) { return mb_popcnt_u64((uint64_t)mb_bits_i8_to_u8(x)); }
static inline uint32_t mb_count_ones_i16(int16_t x) { return mb_popcnt_u64((uint64_t)mb_bits_i16_to_u16(x)); }
static inline uint32_t mb_count_ones_i32(int32_t x) { return mb_popcnt_u64((uint64_t)mb_bits_i32_to_u32(x)); }
static inline uint32_t mb_count_ones_i64(int64_t x) { return mb_popcnt_u64(mb_bits_i64_to_u64(x)); }
static inline uint32_t mb_count_ones_isize(ptrdiff_t x) { return mb_popcnt_u64((uint64_t)mb_bits_isize_to_usize(x)); }

/* -------------------------------------------------------------------------
 * Rotates & byte swaps (zero shift-width UB)
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
static inline uint32_t mb_rotl_u32(uint32_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 31u);
    return (s == 0u) ? x : ((x << s) | (x >> (32u - s)));
}

static inline uint32_t mb_rotr_u32(uint32_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 31u);
    return (s == 0u) ? x : ((x >> s) | (x << (32u - s)));
}

static inline uint64_t mb_rotl_u64(uint64_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 63u);
    return (s == 0u) ? x : ((x << s) | (x >> (64u - s)));
}

static inline uint64_t mb_rotr_u64(uint64_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 63u);
    return (s == 0u) ? x : ((x >> s) | (x << (64u - s)));
}
#endif /* MBLAZE_CORE_H */

static inline uint8_t mb_rotate_left_u8(uint8_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 7u);
    unsigned int ux = (unsigned int)x;
    if (s == 0u) { return x; }
    return (uint8_t)((ux << s) | (ux >> (8u - s)));
}

static inline uint8_t mb_rotate_right_u8(uint8_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 7u);
    unsigned int ux = (unsigned int)x;
    if (s == 0u) { return x; }
    return (uint8_t)((ux >> s) | (ux << (8u - s)));
}

static inline uint16_t mb_rotate_left_u16(uint16_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 15u);
    unsigned int ux = (unsigned int)x;
    if (s == 0u) { return x; }
    return (uint16_t)((ux << s) | (ux >> (16u - s)));
}

static inline uint16_t mb_rotate_right_u16(uint16_t x, uint32_t n) {
    unsigned int s = (unsigned int)(n & 15u);
    unsigned int ux = (unsigned int)x;
    if (s == 0u) { return x; }
    return (uint16_t)((ux >> s) | (ux << (16u - s)));
}

static inline uint32_t mb_rotate_left_u32(uint32_t x, uint32_t n) { return mb_rotl_u32(x, n); }
static inline uint32_t mb_rotate_right_u32(uint32_t x, uint32_t n) { return mb_rotr_u32(x, n); }
static inline uint64_t mb_rotate_left_u64(uint64_t x, uint32_t n) { return mb_rotl_u64(x, n); }
static inline uint64_t mb_rotate_right_u64(uint64_t x, uint32_t n) { return mb_rotr_u64(x, n); }

static inline size_t mb_rotate_left_usize(size_t x, uint32_t n) {
#if SIZE_MAX == UINT32_MAX
    return (size_t)mb_rotl_u32((uint32_t)x, n);
#else
    return (size_t)mb_rotl_u64((uint64_t)x, n);
#endif
}

static inline size_t mb_rotate_right_usize(size_t x, uint32_t n) {
#if SIZE_MAX == UINT32_MAX
    return (size_t)mb_rotr_u32((uint32_t)x, n);
#else
    return (size_t)mb_rotr_u64((uint64_t)x, n);
#endif
}

static inline int8_t mb_rotate_left_i8(int8_t x, uint32_t n) { return mb_bits_u8_to_i8(mb_rotate_left_u8(mb_bits_i8_to_u8(x), n)); }
static inline int8_t mb_rotate_right_i8(int8_t x, uint32_t n) { return mb_bits_u8_to_i8(mb_rotate_right_u8(mb_bits_i8_to_u8(x), n)); }
static inline int16_t mb_rotate_left_i16(int16_t x, uint32_t n) { return mb_bits_u16_to_i16(mb_rotate_left_u16(mb_bits_i16_to_u16(x), n)); }
static inline int16_t mb_rotate_right_i16(int16_t x, uint32_t n) { return mb_bits_u16_to_i16(mb_rotate_right_u16(mb_bits_i16_to_u16(x), n)); }
static inline int32_t mb_rotate_left_i32(int32_t x, uint32_t n) { return mb_bits_u32_to_i32(mb_rotate_left_u32(mb_bits_i32_to_u32(x), n)); }
static inline int32_t mb_rotate_right_i32(int32_t x, uint32_t n) { return mb_bits_u32_to_i32(mb_rotate_right_u32(mb_bits_i32_to_u32(x), n)); }
static inline int64_t mb_rotate_left_i64(int64_t x, uint32_t n) { return mb_bits_u64_to_i64(mb_rotate_left_u64(mb_bits_i64_to_u64(x), n)); }
static inline int64_t mb_rotate_right_i64(int64_t x, uint32_t n) { return mb_bits_u64_to_i64(mb_rotate_right_u64(mb_bits_i64_to_u64(x), n)); }
static inline ptrdiff_t mb_rotate_left_isize(ptrdiff_t x, uint32_t n) { return mb_bits_usize_to_isize(mb_rotate_left_usize(mb_bits_isize_to_usize(x), n)); }
static inline ptrdiff_t mb_rotate_right_isize(ptrdiff_t x, uint32_t n) { return mb_bits_usize_to_isize(mb_rotate_right_usize(mb_bits_isize_to_usize(x), n)); }

static inline uint8_t mb_swap_bytes_u8(uint8_t x) { return x; }

static inline uint16_t mb_swap_bytes_u16(uint16_t x) {
    unsigned int ux = (unsigned int)x;
    return (uint16_t)(((ux & 0x00FFu) << 8u) | ((ux & 0xFF00u) >> 8u));
}

static inline uint32_t mb_swap_bytes_u32(uint32_t x) {
    return ((x & 0x000000FFu) << 24u) |
           ((x & 0x0000FF00u) << 8u) |
           ((x & 0x00FF0000u) >> 8u) |
           ((x & 0xFF000000u) >> 24u);
}

static inline uint64_t mb_swap_bytes_u64(uint64_t x) {
    return ((x & 0x00000000000000FFULL) << 56u) |
           ((x & 0x000000000000FF00ULL) << 40u) |
           ((x & 0x0000000000FF0000ULL) << 24u) |
           ((x & 0x00000000FF000000ULL) << 8u) |
           ((x & 0x000000FF00000000ULL) >> 8u) |
           ((x & 0x0000FF0000000000ULL) >> 24u) |
           ((x & 0x00FF000000000000ULL) >> 40u) |
           ((x & 0xFF00000000000000ULL) >> 56u);
}

static inline size_t mb_swap_bytes_usize(size_t x) {
#if SIZE_MAX == UINT32_MAX
    return (size_t)mb_swap_bytes_u32((uint32_t)x);
#else
    return (size_t)mb_swap_bytes_u64((uint64_t)x);
#endif
}

static inline int8_t mb_swap_bytes_i8(int8_t x) { return x; }
static inline int16_t mb_swap_bytes_i16(int16_t x) { return mb_bits_u16_to_i16(mb_swap_bytes_u16(mb_bits_i16_to_u16(x))); }
static inline int32_t mb_swap_bytes_i32(int32_t x) { return mb_bits_u32_to_i32(mb_swap_bytes_u32(mb_bits_i32_to_u32(x))); }
static inline int64_t mb_swap_bytes_i64(int64_t x) { return mb_bits_u64_to_i64(mb_swap_bytes_u64(mb_bits_i64_to_u64(x))); }
static inline ptrdiff_t mb_swap_bytes_isize(ptrdiff_t x) { return mb_bits_usize_to_isize(mb_swap_bytes_usize(mb_bits_isize_to_usize(x))); }

/* -------------------------------------------------------------------------
 * Wrapping arithmetic (all 10 integer widths, zero signed overflow UB)
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
static inline uint8_t mb_wrap_neg_u8(uint8_t x) { return (uint8_t)(0u - (unsigned int)x); }
static inline uint16_t mb_wrap_neg_u16(uint16_t x) { return (uint16_t)(0u - (unsigned int)x); }
static inline uint32_t mb_wrap_neg_u32(uint32_t x) { return (uint32_t)(0u - x); }
static inline uint64_t mb_wrap_neg_u64(uint64_t x) { return (uint64_t)(0ULL - x); }
static inline size_t mb_wrap_neg_usize(size_t x) { return (size_t)((size_t)0u - x); }
#endif /* MBLAZE_CORE_H */

static inline uint8_t mb_wrapping_add_u8(uint8_t a, uint8_t b) { return (uint8_t)((unsigned int)a + (unsigned int)b); }
static inline uint8_t mb_wrapping_sub_u8(uint8_t a, uint8_t b) { return (uint8_t)((unsigned int)a - (unsigned int)b); }
static inline uint8_t mb_wrapping_mul_u8(uint8_t a, uint8_t b) { return (uint8_t)((unsigned int)a * (unsigned int)b); }
static inline uint8_t mb_wrapping_neg_u8(uint8_t a) { return mb_wrap_neg_u8(a); }

static inline uint16_t mb_wrapping_add_u16(uint16_t a, uint16_t b) { return (uint16_t)((unsigned int)a + (unsigned int)b); }
static inline uint16_t mb_wrapping_sub_u16(uint16_t a, uint16_t b) { return (uint16_t)((unsigned int)a - (unsigned int)b); }
static inline uint16_t mb_wrapping_mul_u16(uint16_t a, uint16_t b) { return (uint16_t)((unsigned int)a * (unsigned int)b); }
static inline uint16_t mb_wrapping_neg_u16(uint16_t a) { return mb_wrap_neg_u16(a); }

static inline uint32_t mb_wrapping_add_u32(uint32_t a, uint32_t b) { return a + b; }
static inline uint32_t mb_wrapping_sub_u32(uint32_t a, uint32_t b) { return a - b; }
static inline uint32_t mb_wrapping_mul_u32(uint32_t a, uint32_t b) { return a * b; }
static inline uint32_t mb_wrapping_neg_u32(uint32_t a) { return mb_wrap_neg_u32(a); }

static inline uint64_t mb_wrapping_add_u64(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t mb_wrapping_sub_u64(uint64_t a, uint64_t b) { return a - b; }
static inline uint64_t mb_wrapping_mul_u64(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t mb_wrapping_neg_u64(uint64_t a) { return mb_wrap_neg_u64(a); }

static inline size_t mb_wrapping_add_usize(size_t a, size_t b) { return a + b; }
static inline size_t mb_wrapping_sub_usize(size_t a, size_t b) { return a - b; }
static inline size_t mb_wrapping_mul_usize(size_t a, size_t b) { return a * b; }
static inline size_t mb_wrapping_neg_usize(size_t a) { return mb_wrap_neg_usize(a); }

static inline int8_t mb_wrapping_add_i8(int8_t a, int8_t b) {
    return mb_bits_u8_to_i8(mb_wrapping_add_u8(mb_bits_i8_to_u8(a), mb_bits_i8_to_u8(b)));
}
static inline int8_t mb_wrapping_sub_i8(int8_t a, int8_t b) {
    return mb_bits_u8_to_i8(mb_wrapping_sub_u8(mb_bits_i8_to_u8(a), mb_bits_i8_to_u8(b)));
}
static inline int8_t mb_wrapping_mul_i8(int8_t a, int8_t b) {
    return mb_bits_u8_to_i8(mb_wrapping_mul_u8(mb_bits_i8_to_u8(a), mb_bits_i8_to_u8(b)));
}
static inline int8_t mb_wrapping_neg_i8(int8_t a) {
    return mb_bits_u8_to_i8(mb_wrapping_neg_u8(mb_bits_i8_to_u8(a)));
}

static inline int16_t mb_wrapping_add_i16(int16_t a, int16_t b) {
    return mb_bits_u16_to_i16(mb_wrapping_add_u16(mb_bits_i16_to_u16(a), mb_bits_i16_to_u16(b)));
}
static inline int16_t mb_wrapping_sub_i16(int16_t a, int16_t b) {
    return mb_bits_u16_to_i16(mb_wrapping_sub_u16(mb_bits_i16_to_u16(a), mb_bits_i16_to_u16(b)));
}
static inline int16_t mb_wrapping_mul_i16(int16_t a, int16_t b) {
    return mb_bits_u16_to_i16(mb_wrapping_mul_u16(mb_bits_i16_to_u16(a), mb_bits_i16_to_u16(b)));
}
static inline int16_t mb_wrapping_neg_i16(int16_t a) {
    return mb_bits_u16_to_i16(mb_wrapping_neg_u16(mb_bits_i16_to_u16(a)));
}

static inline int32_t mb_wrapping_add_i32(int32_t a, int32_t b) {
    return mb_bits_u32_to_i32(mb_bits_i32_to_u32(a) + mb_bits_i32_to_u32(b));
}
static inline int32_t mb_wrapping_sub_i32(int32_t a, int32_t b) {
    return mb_bits_u32_to_i32(mb_bits_i32_to_u32(a) - mb_bits_i32_to_u32(b));
}
static inline int32_t mb_wrapping_mul_i32(int32_t a, int32_t b) {
    return mb_bits_u32_to_i32(mb_bits_i32_to_u32(a) * mb_bits_i32_to_u32(b));
}
static inline int32_t mb_wrapping_neg_i32(int32_t a) {
    return mb_bits_u32_to_i32(0u - mb_bits_i32_to_u32(a));
}

static inline int64_t mb_wrapping_add_i64(int64_t a, int64_t b) {
    return mb_bits_u64_to_i64(mb_bits_i64_to_u64(a) + mb_bits_i64_to_u64(b));
}
static inline int64_t mb_wrapping_sub_i64(int64_t a, int64_t b) {
    return mb_bits_u64_to_i64(mb_bits_i64_to_u64(a) - mb_bits_i64_to_u64(b));
}
static inline int64_t mb_wrapping_mul_i64(int64_t a, int64_t b) {
    return mb_bits_u64_to_i64(mb_bits_i64_to_u64(a) * mb_bits_i64_to_u64(b));
}
static inline int64_t mb_wrapping_neg_i64(int64_t a) {
    return mb_bits_u64_to_i64(0ULL - mb_bits_i64_to_u64(a));
}

static inline ptrdiff_t mb_wrapping_add_isize(ptrdiff_t a, ptrdiff_t b) {
    return mb_bits_usize_to_isize(mb_bits_isize_to_usize(a) + mb_bits_isize_to_usize(b));
}
static inline ptrdiff_t mb_wrapping_sub_isize(ptrdiff_t a, ptrdiff_t b) {
    return mb_bits_usize_to_isize(mb_bits_isize_to_usize(a) - mb_bits_isize_to_usize(b));
}
static inline ptrdiff_t mb_wrapping_mul_isize(ptrdiff_t a, ptrdiff_t b) {
    return mb_bits_usize_to_isize(mb_bits_isize_to_usize(a) * mb_bits_isize_to_usize(b));
}
static inline ptrdiff_t mb_wrapping_neg_isize(ptrdiff_t a) {
    return mb_bits_usize_to_isize((size_t)0u - mb_bits_isize_to_usize(a));
}

/* -------------------------------------------------------------------------
 * Saturating arithmetic (all 10 integer widths, zero UB)
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
static inline uint32_t mb_sat_add_u32(uint32_t a, uint32_t b) { return (a > UINT32_MAX - b) ? UINT32_MAX : (a + b); }
static inline uint32_t mb_sat_sub_u32(uint32_t a, uint32_t b) { return (a < b) ? 0u : (a - b); }
static inline uint32_t mb_sat_mul_u32(uint32_t a, uint32_t b) { return (b != 0u && a > UINT32_MAX / b) ? UINT32_MAX : (a * b); }

static inline uint64_t mb_sat_add_u64(uint64_t a, uint64_t b) { return (a > UINT64_MAX - b) ? UINT64_MAX : (a + b); }
static inline uint64_t mb_sat_sub_u64(uint64_t a, uint64_t b) { return (a < b) ? 0u : (a - b); }
static inline uint64_t mb_sat_mul_u64(uint64_t a, uint64_t b) { return (b != 0u && a > UINT64_MAX / b) ? UINT64_MAX : (a * b); }

static inline size_t mb_sat_add_usize(size_t a, size_t b) { return (a > SIZE_MAX - b) ? SIZE_MAX : (a + b); }
static inline size_t mb_sat_sub_usize(size_t a, size_t b) { return (a < b) ? 0u : (a - b); }
static inline size_t mb_sat_mul_usize(size_t a, size_t b) { return (b != 0u && a > SIZE_MAX / b) ? SIZE_MAX : (a * b); }

static inline int64_t mb_sat_add_i64(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) { return INT64_MAX; }
    if (b < 0 && a < INT64_MIN - b) { return INT64_MIN; }
    return a + b;
}

static inline int64_t mb_sat_sub_i64(int64_t a, int64_t b) {
    if (b < 0 && a > INT64_MAX + b) { return INT64_MAX; }
    if (b > 0 && a < INT64_MIN + b) { return INT64_MIN; }
    return a - b;
}
#endif /* MBLAZE_CORE_H */

static inline uint8_t mb_saturating_add_u8(uint8_t a, uint8_t b) {
    unsigned int sum = (unsigned int)a + (unsigned int)b;
    return (sum > UINT8_MAX) ? UINT8_MAX : (uint8_t)sum;
}
static inline uint8_t mb_saturating_sub_u8(uint8_t a, uint8_t b) {
    return (a < b) ? 0u : (uint8_t)((unsigned int)a - (unsigned int)b);
}
static inline uint8_t mb_saturating_mul_u8(uint8_t a, uint8_t b) {
    unsigned int prod = (unsigned int)a * (unsigned int)b;
    return (prod > UINT8_MAX) ? UINT8_MAX : (uint8_t)prod;
}

static inline uint16_t mb_saturating_add_u16(uint16_t a, uint16_t b) {
    uint32_t sum = (uint32_t)a + (uint32_t)b;
    return (sum > UINT16_MAX) ? UINT16_MAX : (uint16_t)sum;
}
static inline uint16_t mb_saturating_sub_u16(uint16_t a, uint16_t b) {
    return (a < b) ? 0u : (uint16_t)((unsigned int)a - (unsigned int)b);
}
static inline uint16_t mb_saturating_mul_u16(uint16_t a, uint16_t b) {
    uint32_t prod = (uint32_t)a * (uint32_t)b;
    return (prod > UINT16_MAX) ? UINT16_MAX : (uint16_t)prod;
}

static inline uint32_t mb_saturating_add_u32(uint32_t a, uint32_t b) { return mb_sat_add_u32(a, b); }
static inline uint32_t mb_saturating_sub_u32(uint32_t a, uint32_t b) { return mb_sat_sub_u32(a, b); }
static inline uint32_t mb_saturating_mul_u32(uint32_t a, uint32_t b) { return mb_sat_mul_u32(a, b); }

static inline uint64_t mb_saturating_add_u64(uint64_t a, uint64_t b) { return mb_sat_add_u64(a, b); }
static inline uint64_t mb_saturating_sub_u64(uint64_t a, uint64_t b) { return mb_sat_sub_u64(a, b); }
static inline uint64_t mb_saturating_mul_u64(uint64_t a, uint64_t b) { return mb_sat_mul_u64(a, b); }

static inline size_t mb_saturating_add_usize(size_t a, size_t b) { return mb_sat_add_usize(a, b); }
static inline size_t mb_saturating_sub_usize(size_t a, size_t b) { return mb_sat_sub_usize(a, b); }
static inline size_t mb_saturating_mul_usize(size_t a, size_t b) { return mb_sat_mul_usize(a, b); }

static inline int8_t mb_saturating_add_i8(int8_t a, int8_t b) {
    int32_t sum = (int32_t)a + (int32_t)b;
    if (sum > INT8_MAX) { return INT8_MAX; }
    if (sum < INT8_MIN) { return INT8_MIN; }
    return (int8_t)sum;
}
static inline int8_t mb_saturating_sub_i8(int8_t a, int8_t b) {
    int32_t diff = (int32_t)a - (int32_t)b;
    if (diff > INT8_MAX) { return INT8_MAX; }
    if (diff < INT8_MIN) { return INT8_MIN; }
    return (int8_t)diff;
}
static inline int8_t mb_saturating_mul_i8(int8_t a, int8_t b) {
    int32_t prod = (int32_t)a * (int32_t)b;
    if (prod > INT8_MAX) { return INT8_MAX; }
    if (prod < INT8_MIN) { return INT8_MIN; }
    return (int8_t)prod;
}

static inline int16_t mb_saturating_add_i16(int16_t a, int16_t b) {
    int32_t sum = (int32_t)a + (int32_t)b;
    if (sum > INT16_MAX) { return INT16_MAX; }
    if (sum < INT16_MIN) { return INT16_MIN; }
    return (int16_t)sum;
}
static inline int16_t mb_saturating_sub_i16(int16_t a, int16_t b) {
    int32_t diff = (int32_t)a - (int32_t)b;
    if (diff > INT16_MAX) { return INT16_MAX; }
    if (diff < INT16_MIN) { return INT16_MIN; }
    return (int16_t)diff;
}
static inline int16_t mb_saturating_mul_i16(int16_t a, int16_t b) {
    int32_t prod = (int32_t)a * (int32_t)b;
    if (prod > INT16_MAX) { return INT16_MAX; }
    if (prod < INT16_MIN) { return INT16_MIN; }
    return (int16_t)prod;
}

static inline int32_t mb_saturating_add_i32(int32_t a, int32_t b) {
    int64_t sum = (int64_t)a + (int64_t)b;
    if (sum > INT32_MAX) { return INT32_MAX; }
    if (sum < INT32_MIN) { return INT32_MIN; }
    return (int32_t)sum;
}
static inline int32_t mb_saturating_sub_i32(int32_t a, int32_t b) {
    int64_t diff = (int64_t)a - (int64_t)b;
    if (diff > INT32_MAX) { return INT32_MAX; }
    if (diff < INT32_MIN) { return INT32_MIN; }
    return (int32_t)diff;
}
static inline int32_t mb_saturating_mul_i32(int32_t a, int32_t b) {
    int64_t prod = (int64_t)a * (int64_t)b;
    if (prod > INT32_MAX) { return INT32_MAX; }
    if (prod < INT32_MIN) { return INT32_MIN; }
    return (int32_t)prod;
}

static inline int64_t mb_saturating_add_i64(int64_t a, int64_t b) { return mb_sat_add_i64(a, b); }
static inline int64_t mb_saturating_sub_i64(int64_t a, int64_t b) { return mb_sat_sub_i64(a, b); }

static inline int64_t mb_saturating_mul_i64(int64_t a, int64_t b) {
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) { return INT64_MAX; }
        } else if (b < 0) {
            if (b < INT64_MIN / a) { return INT64_MIN; }
        }
    } else if (a < 0) {
        if (b > 0) {
            if (a < INT64_MIN / b) { return INT64_MIN; }
        } else if (b < 0) {
            if (b < INT64_MAX / a) { return INT64_MAX; }
        }
    }
    return a * b;
}

static inline ptrdiff_t mb_saturating_add_isize(ptrdiff_t a, ptrdiff_t b) {
    if (b > 0 && a > PTRDIFF_MAX - b) { return PTRDIFF_MAX; }
    if (b < 0 && a < PTRDIFF_MIN - b) { return PTRDIFF_MIN; }
    return a + b;
}
static inline ptrdiff_t mb_saturating_sub_isize(ptrdiff_t a, ptrdiff_t b) {
    if (b < 0 && a > PTRDIFF_MAX + b) { return PTRDIFF_MAX; }
    if (b > 0 && a < PTRDIFF_MIN + b) { return PTRDIFF_MIN; }
    return a - b;
}
static inline ptrdiff_t mb_saturating_mul_isize(ptrdiff_t a, ptrdiff_t b) {
    if (a > 0) {
        if (b > 0) {
            if (a > PTRDIFF_MAX / b) { return PTRDIFF_MAX; }
        } else if (b < 0) {
            if (b < PTRDIFF_MIN / a) { return PTRDIFF_MIN; }
        }
    } else if (a < 0) {
        if (b > 0) {
            if (a < PTRDIFF_MIN / b) { return PTRDIFF_MIN; }
        } else if (b < 0) {
            if (b < PTRDIFF_MAX / a) { return PTRDIFF_MAX; }
        }
    }
    return a * b;
}

/* -------------------------------------------------------------------------
 * Overflowing arithmetic: returns (wrapped_value, overflowed) with zero UB
 * ------------------------------------------------------------------------- */

typedef struct MbOverflowU8 { uint8_t val; bool overflowed; } MbOverflowU8;
typedef struct MbOverflowU16 { uint16_t val; bool overflowed; } MbOverflowU16;
typedef struct MbOverflowU32 { uint32_t val; bool overflowed; } MbOverflowU32;
typedef struct MbOverflowU64 { uint64_t val; bool overflowed; } MbOverflowU64;
typedef struct MbOverflowUsize { size_t val; bool overflowed; } MbOverflowUsize;
typedef struct MbOverflowI8 { int8_t val; bool overflowed; } MbOverflowI8;
typedef struct MbOverflowI16 { int16_t val; bool overflowed; } MbOverflowI16;
typedef struct MbOverflowI32 { int32_t val; bool overflowed; } MbOverflowI32;
typedef struct MbOverflowI64 { int64_t val; bool overflowed; } MbOverflowI64;
typedef struct MbOverflowIsize { ptrdiff_t val; bool overflowed; } MbOverflowIsize;

static inline MbOverflowU8 mb_overflowing_add_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 r;
    r.val = mb_wrapping_add_u8(a, b);
    r.overflowed = ((unsigned int)a + (unsigned int)b > (unsigned int)UINT8_MAX);
    return r;
}
static inline MbOverflowU8 mb_overflowing_sub_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 r;
    r.val = mb_wrapping_sub_u8(a, b);
    r.overflowed = (a < b);
    return r;
}
static inline MbOverflowU8 mb_overflowing_mul_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 r;
    unsigned int p = (unsigned int)a * (unsigned int)b;
    r.val = (uint8_t)p;
    r.overflowed = (p > UINT8_MAX);
    return r;
}

static inline MbOverflowU16 mb_overflowing_add_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 r;
    r.val = mb_wrapping_add_u16(a, b);
    r.overflowed = ((unsigned int)a + (unsigned int)b > (unsigned int)UINT16_MAX);
    return r;
}
static inline MbOverflowU16 mb_overflowing_sub_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 r;
    r.val = mb_wrapping_sub_u16(a, b);
    r.overflowed = (a < b);
    return r;
}
static inline MbOverflowU16 mb_overflowing_mul_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 r;
    uint32_t p = (uint32_t)a * (uint32_t)b;
    r.val = (uint16_t)p;
    r.overflowed = (p > UINT16_MAX);
    return r;
}

static inline MbOverflowU32 mb_overflowing_add_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 r;
    r.val = a + b;
    r.overflowed = (a > UINT32_MAX - b);
    return r;
}
static inline MbOverflowU32 mb_overflowing_sub_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 r;
    r.val = a - b;
    r.overflowed = (a < b);
    return r;
}
static inline MbOverflowU32 mb_overflowing_mul_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 r;
    uint64_t p = (uint64_t)a * (uint64_t)b;
    r.val = (uint32_t)p;
    r.overflowed = (p > UINT32_MAX);
    return r;
}

static inline MbOverflowU64 mb_overflowing_add_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 r;
    r.val = a + b;
    r.overflowed = (a > UINT64_MAX - b);
    return r;
}
static inline MbOverflowU64 mb_overflowing_sub_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 r;
    r.val = a - b;
    r.overflowed = (a < b);
    return r;
}
static inline MbOverflowU64 mb_overflowing_mul_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 r;
    r.val = a * b;
    r.overflowed = (b != 0u && a > UINT64_MAX / b);
    return r;
}

static inline MbOverflowUsize mb_overflowing_add_usize(size_t a, size_t b) {
    MbOverflowUsize r;
    r.val = a + b;
    r.overflowed = (a > SIZE_MAX - b);
    return r;
}
static inline MbOverflowUsize mb_overflowing_sub_usize(size_t a, size_t b) {
    MbOverflowUsize r;
    r.val = a - b;
    r.overflowed = (a < b);
    return r;
}
static inline MbOverflowUsize mb_overflowing_mul_usize(size_t a, size_t b) {
    MbOverflowUsize r;
    r.val = a * b;
    r.overflowed = (b != 0u && a > SIZE_MAX / b);
    return r;
}

static inline MbOverflowI8 mb_overflowing_add_i8(int8_t a, int8_t b) {
    MbOverflowI8 r;
    int32_t w = (int32_t)a + (int32_t)b;
    r.val = mb_wrapping_add_i8(a, b);
    r.overflowed = (w < INT8_MIN || w > INT8_MAX);
    return r;
}
static inline MbOverflowI8 mb_overflowing_sub_i8(int8_t a, int8_t b) {
    MbOverflowI8 r;
    int32_t w = (int32_t)a - (int32_t)b;
    r.val = mb_wrapping_sub_i8(a, b);
    r.overflowed = (w < INT8_MIN || w > INT8_MAX);
    return r;
}
static inline MbOverflowI8 mb_overflowing_mul_i8(int8_t a, int8_t b) {
    MbOverflowI8 r;
    int32_t w = (int32_t)a * (int32_t)b;
    r.val = mb_wrapping_mul_i8(a, b);
    r.overflowed = (w < INT8_MIN || w > INT8_MAX);
    return r;
}

static inline MbOverflowI16 mb_overflowing_add_i16(int16_t a, int16_t b) {
    MbOverflowI16 r;
    int32_t w = (int32_t)a + (int32_t)b;
    r.val = mb_wrapping_add_i16(a, b);
    r.overflowed = (w < INT16_MIN || w > INT16_MAX);
    return r;
}
static inline MbOverflowI16 mb_overflowing_sub_i16(int16_t a, int16_t b) {
    MbOverflowI16 r;
    int32_t w = (int32_t)a - (int32_t)b;
    r.val = mb_wrapping_sub_i16(a, b);
    r.overflowed = (w < INT16_MIN || w > INT16_MAX);
    return r;
}
static inline MbOverflowI16 mb_overflowing_mul_i16(int16_t a, int16_t b) {
    MbOverflowI16 r;
    int32_t w = (int32_t)a * (int32_t)b;
    r.val = mb_wrapping_mul_i16(a, b);
    r.overflowed = (w < INT16_MIN || w > INT16_MAX);
    return r;
}

static inline MbOverflowI32 mb_overflowing_add_i32(int32_t a, int32_t b) {
    MbOverflowI32 r;
    int64_t w = (int64_t)a + (int64_t)b;
    r.val = mb_wrapping_add_i32(a, b);
    r.overflowed = (w < INT32_MIN || w > INT32_MAX);
    return r;
}
static inline MbOverflowI32 mb_overflowing_sub_i32(int32_t a, int32_t b) {
    MbOverflowI32 r;
    int64_t w = (int64_t)a - (int64_t)b;
    r.val = mb_wrapping_sub_i32(a, b);
    r.overflowed = (w < INT32_MIN || w > INT32_MAX);
    return r;
}
static inline MbOverflowI32 mb_overflowing_mul_i32(int32_t a, int32_t b) {
    MbOverflowI32 r;
    int64_t w = (int64_t)a * (int64_t)b;
    r.val = mb_wrapping_mul_i32(a, b);
    r.overflowed = (w < INT32_MIN || w > INT32_MAX);
    return r;
}

static inline MbOverflowI64 mb_overflowing_add_i64(int64_t a, int64_t b) {
    MbOverflowI64 r;
    r.val = mb_wrapping_add_i64(a, b);
    r.overflowed = (b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b);
    return r;
}
static inline MbOverflowI64 mb_overflowing_sub_i64(int64_t a, int64_t b) {
    MbOverflowI64 r;
    r.val = mb_wrapping_sub_i64(a, b);
    r.overflowed = (b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b);
    return r;
}
static inline MbOverflowI64 mb_overflowing_mul_i64(int64_t a, int64_t b) {
    MbOverflowI64 r;
    bool ov = false;
    if (a > 0) {
        if (b > 0) {
            ov = (a > INT64_MAX / b);
        } else if (b < 0) {
            ov = (b < INT64_MIN / a);
        }
    } else if (a < 0) {
        if (b > 0) {
            ov = (a < INT64_MIN / b);
        } else if (b < 0) {
            ov = (b < INT64_MAX / a);
        }
    }
    r.val = mb_wrapping_mul_i64(a, b);
    r.overflowed = ov;
    return r;
}

static inline MbOverflowIsize mb_overflowing_add_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize r;
    r.val = mb_wrapping_add_isize(a, b);
    r.overflowed = (b > 0 && a > PTRDIFF_MAX - b) || (b < 0 && a < PTRDIFF_MIN - b);
    return r;
}
static inline MbOverflowIsize mb_overflowing_sub_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize r;
    r.val = mb_wrapping_sub_isize(a, b);
    r.overflowed = (b < 0 && a > PTRDIFF_MAX + b) || (b > 0 && a < PTRDIFF_MIN + b);
    return r;
}
static inline MbOverflowIsize mb_overflowing_mul_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize r;
    bool ov = false;
    if (a > 0) {
        if (b > 0) {
            ov = (a > PTRDIFF_MAX / b);
        } else if (b < 0) {
            ov = (b < PTRDIFF_MIN / a);
        }
    } else if (a < 0) {
        if (b > 0) {
            ov = (a < PTRDIFF_MIN / b);
        } else if (b < 0) {
            ov = (b < PTRDIFF_MAX / a);
        }
    }
    r.val = mb_wrapping_mul_isize(a, b);
    r.overflowed = ov;
    return r;
}

/* -------------------------------------------------------------------------
 * Checked arithmetic: returns Option<T> ({ val, is_some }) with zero UB
 * ------------------------------------------------------------------------- */

typedef struct MbCheckedU8 { uint8_t val; bool is_some; } MbCheckedU8;
typedef struct MbCheckedU16 { uint16_t val; bool is_some; } MbCheckedU16;
typedef struct MbCheckedU32 { uint32_t val; bool is_some; } MbCheckedU32;
typedef struct MbCheckedU64 { uint64_t val; bool is_some; } MbCheckedU64;
typedef struct MbCheckedUsize { size_t val; bool is_some; } MbCheckedUsize;
typedef struct MbCheckedI8 { int8_t val; bool is_some; } MbCheckedI8;
typedef struct MbCheckedI16 { int16_t val; bool is_some; } MbCheckedI16;
typedef struct MbCheckedI32 { int32_t val; bool is_some; } MbCheckedI32;
typedef struct MbCheckedI64 { int64_t val; bool is_some; } MbCheckedI64;
typedef struct MbCheckedIsize { ptrdiff_t val; bool is_some; } MbCheckedIsize;

static inline MbCheckedU8 mb_checked_add_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 o = mb_overflowing_add_u8(a, b);
    MbCheckedU8 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU8 mb_checked_sub_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 o = mb_overflowing_sub_u8(a, b);
    MbCheckedU8 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU8 mb_checked_mul_u8(uint8_t a, uint8_t b) {
    MbOverflowU8 o = mb_overflowing_mul_u8(a, b);
    MbCheckedU8 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU8 mb_checked_div_u8(uint8_t a, uint8_t b) {
    MbCheckedU8 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (uint8_t)(a / b); r.is_some = true; return r;
}

static inline MbCheckedU16 mb_checked_add_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 o = mb_overflowing_add_u16(a, b);
    MbCheckedU16 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU16 mb_checked_sub_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 o = mb_overflowing_sub_u16(a, b);
    MbCheckedU16 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU16 mb_checked_mul_u16(uint16_t a, uint16_t b) {
    MbOverflowU16 o = mb_overflowing_mul_u16(a, b);
    MbCheckedU16 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU16 mb_checked_div_u16(uint16_t a, uint16_t b) {
    MbCheckedU16 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (uint16_t)(a / b); r.is_some = true; return r;
}

static inline MbCheckedU32 mb_checked_add_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 o = mb_overflowing_add_u32(a, b);
    MbCheckedU32 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU32 mb_checked_sub_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 o = mb_overflowing_sub_u32(a, b);
    MbCheckedU32 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU32 mb_checked_mul_u32(uint32_t a, uint32_t b) {
    MbOverflowU32 o = mb_overflowing_mul_u32(a, b);
    MbCheckedU32 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU32 mb_checked_div_u32(uint32_t a, uint32_t b) {
    MbCheckedU32 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

static inline MbCheckedU64 mb_checked_add_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 o = mb_overflowing_add_u64(a, b);
    MbCheckedU64 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU64 mb_checked_sub_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 o = mb_overflowing_sub_u64(a, b);
    MbCheckedU64 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU64 mb_checked_mul_u64(uint64_t a, uint64_t b) {
    MbOverflowU64 o = mb_overflowing_mul_u64(a, b);
    MbCheckedU64 r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedU64 mb_checked_div_u64(uint64_t a, uint64_t b) {
    MbCheckedU64 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

static inline MbCheckedUsize mb_checked_add_usize(size_t a, size_t b) {
    MbOverflowUsize o = mb_overflowing_add_usize(a, b);
    MbCheckedUsize r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedUsize mb_checked_sub_usize(size_t a, size_t b) {
    MbOverflowUsize o = mb_overflowing_sub_usize(a, b);
    MbCheckedUsize r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedUsize mb_checked_mul_usize(size_t a, size_t b) {
    MbOverflowUsize o = mb_overflowing_mul_usize(a, b);
    MbCheckedUsize r; r.val = o.overflowed ? 0u : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedUsize mb_checked_div_usize(size_t a, size_t b) {
    MbCheckedUsize r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

static inline MbCheckedI8 mb_checked_add_i8(int8_t a, int8_t b) {
    MbOverflowI8 o = mb_overflowing_add_i8(a, b);
    MbCheckedI8 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI8 mb_checked_sub_i8(int8_t a, int8_t b) {
    MbOverflowI8 o = mb_overflowing_sub_i8(a, b);
    MbCheckedI8 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI8 mb_checked_mul_i8(int8_t a, int8_t b) {
    MbOverflowI8 o = mb_overflowing_mul_i8(a, b);
    MbCheckedI8 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI8 mb_checked_div_i8(int8_t a, int8_t b) {
    MbCheckedI8 r;
    if (b == 0 || (a == INT8_MIN && b == -1)) { r.val = 0; r.is_some = false; return r; }
    r.val = (int8_t)(a / b); r.is_some = true; return r;
}

static inline MbCheckedI16 mb_checked_add_i16(int16_t a, int16_t b) {
    MbOverflowI16 o = mb_overflowing_add_i16(a, b);
    MbCheckedI16 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI16 mb_checked_sub_i16(int16_t a, int16_t b) {
    MbOverflowI16 o = mb_overflowing_sub_i16(a, b);
    MbCheckedI16 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI16 mb_checked_mul_i16(int16_t a, int16_t b) {
    MbOverflowI16 o = mb_overflowing_mul_i16(a, b);
    MbCheckedI16 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI16 mb_checked_div_i16(int16_t a, int16_t b) {
    MbCheckedI16 r;
    if (b == 0 || (a == INT16_MIN && b == -1)) { r.val = 0; r.is_some = false; return r; }
    r.val = (int16_t)(a / b); r.is_some = true; return r;
}

static inline MbCheckedI32 mb_checked_add_i32(int32_t a, int32_t b) {
    MbOverflowI32 o = mb_overflowing_add_i32(a, b);
    MbCheckedI32 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI32 mb_checked_sub_i32(int32_t a, int32_t b) {
    MbOverflowI32 o = mb_overflowing_sub_i32(a, b);
    MbCheckedI32 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI32 mb_checked_mul_i32(int32_t a, int32_t b) {
    MbOverflowI32 o = mb_overflowing_mul_i32(a, b);
    MbCheckedI32 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI32 mb_checked_div_i32(int32_t a, int32_t b) {
    MbCheckedI32 r;
    if (b == 0 || (a == INT32_MIN && b == -1)) { r.val = 0; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

static inline MbCheckedI64 mb_checked_add_i64(int64_t a, int64_t b) {
    MbOverflowI64 o = mb_overflowing_add_i64(a, b);
    MbCheckedI64 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI64 mb_checked_sub_i64(int64_t a, int64_t b) {
    MbOverflowI64 o = mb_overflowing_sub_i64(a, b);
    MbCheckedI64 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI64 mb_checked_mul_i64(int64_t a, int64_t b) {
    MbOverflowI64 o = mb_overflowing_mul_i64(a, b);
    MbCheckedI64 r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedI64 mb_checked_div_i64(int64_t a, int64_t b) {
    MbCheckedI64 r;
    if (b == 0 || (a == INT64_MIN && b == -1)) { r.val = 0; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

static inline MbCheckedIsize mb_checked_add_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize o = mb_overflowing_add_isize(a, b);
    MbCheckedIsize r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedIsize mb_checked_sub_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize o = mb_overflowing_sub_isize(a, b);
    MbCheckedIsize r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedIsize mb_checked_mul_isize(ptrdiff_t a, ptrdiff_t b) {
    MbOverflowIsize o = mb_overflowing_mul_isize(a, b);
    MbCheckedIsize r; r.val = o.overflowed ? 0 : o.val; r.is_some = !o.overflowed; return r;
}
static inline MbCheckedIsize mb_checked_div_isize(ptrdiff_t a, ptrdiff_t b) {
    MbCheckedIsize r;
    if (b == 0 || (a == PTRDIFF_MIN && b == -1)) { r.val = 0; r.is_some = false; return r; }
    r.val = a / b; r.is_some = true; return r;
}

/* -------------------------------------------------------------------------
 * Power-of-two & ceiling division intrinsics
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
static inline bool mb_is_pow2_u8(uint8_t x) { return x != 0u && ((uint8_t)(x & (uint8_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u16(uint16_t x) { return x != 0u && ((uint16_t)(x & (uint16_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u32(uint32_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_u64(uint64_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_usize(size_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
#endif /* MBLAZE_CORE_H */

static inline bool mb_is_power_of_two_u8(uint8_t x) { return mb_is_pow2_u8(x); }
static inline bool mb_is_power_of_two_u16(uint16_t x) { return mb_is_pow2_u16(x); }
static inline bool mb_is_power_of_two_u32(uint32_t x) { return mb_is_pow2_u32(x); }
static inline bool mb_is_power_of_two_u64(uint64_t x) { return mb_is_pow2_u64(x); }
static inline bool mb_is_power_of_two_usize(size_t x) { return mb_is_pow2_usize(x); }

static inline MbCheckedU8 mb_checked_next_power_of_two_u8(uint8_t x) {
    MbCheckedU8 r;
    if (x <= 1u) { r.val = 1u; r.is_some = true; return r; }
    if (x > (uint8_t)0x80u) { r.val = 0u; r.is_some = false; return r; }
    {
        uint32_t shift = 8u - mb_leading_zeros_u8((uint8_t)(x - 1u));
        r.val = (uint8_t)(1u << shift);
        r.is_some = true;
        return r;
    }
}

static inline MbCheckedU16 mb_checked_next_power_of_two_u16(uint16_t x) {
    MbCheckedU16 r;
    if (x <= 1u) { r.val = 1u; r.is_some = true; return r; }
    if (x > (uint16_t)0x8000u) { r.val = 0u; r.is_some = false; return r; }
    {
        uint32_t shift = 16u - mb_leading_zeros_u16((uint16_t)(x - 1u));
        r.val = (uint16_t)(1u << shift);
        r.is_some = true;
        return r;
    }
}

static inline MbCheckedU32 mb_checked_next_power_of_two_u32(uint32_t x) {
    MbCheckedU32 r;
    if (x <= 1u) { r.val = 1u; r.is_some = true; return r; }
    if (x > 0x80000000u) { r.val = 0u; r.is_some = false; return r; }
    {
        uint32_t shift = 32u - mb_leading_zeros_u32(x - 1u);
        r.val = ((uint32_t)1u) << shift;
        r.is_some = true;
        return r;
    }
}

static inline MbCheckedU64 mb_checked_next_power_of_two_u64(uint64_t x) {
    MbCheckedU64 r;
    if (x <= 1u) { r.val = 1u; r.is_some = true; return r; }
    if (x > 0x8000000000000000ULL) { r.val = 0u; r.is_some = false; return r; }
    {
        uint32_t shift = 64u - mb_leading_zeros_u64(x - 1u);
        r.val = ((uint64_t)1u) << shift;
        r.is_some = true;
        return r;
    }
}

static inline MbCheckedUsize mb_checked_next_power_of_two_usize(size_t x) {
    MbCheckedUsize r;
#if SIZE_MAX == UINT32_MAX
    MbCheckedU32 c = mb_checked_next_power_of_two_u32((uint32_t)x);
    r.val = (size_t)c.val;
    r.is_some = c.is_some;
#else
    MbCheckedU64 c = mb_checked_next_power_of_two_u64((uint64_t)x);
    r.val = (size_t)c.val;
    r.is_some = c.is_some;
#endif
    return r;
}

static inline uint8_t mb_next_power_of_two_u8(uint8_t x) {
    MbCheckedU8 c = mb_checked_next_power_of_two_u8(x);
    if (!c.is_some) { mb_intr_trap("next_power_of_two_u8 overflow"); }
    return c.val;
}

static inline uint16_t mb_next_power_of_two_u16(uint16_t x) {
    MbCheckedU16 c = mb_checked_next_power_of_two_u16(x);
    if (!c.is_some) { mb_intr_trap("next_power_of_two_u16 overflow"); }
    return c.val;
}

static inline uint32_t mb_next_power_of_two_u32(uint32_t x) {
    MbCheckedU32 c = mb_checked_next_power_of_two_u32(x);
    if (!c.is_some) { mb_intr_trap("next_power_of_two_u32 overflow"); }
    return c.val;
}

static inline uint64_t mb_next_power_of_two_u64(uint64_t x) {
    MbCheckedU64 c = mb_checked_next_power_of_two_u64(x);
    if (!c.is_some) { mb_intr_trap("next_power_of_two_u64 overflow"); }
    return c.val;
}

static inline size_t mb_next_power_of_two_usize(size_t x) {
    MbCheckedUsize c = mb_checked_next_power_of_two_usize(x);
    if (!c.is_some) { mb_intr_trap("next_power_of_two_usize overflow"); }
    return c.val;
}

/* Overflow-free ceiling division: (a / b) + (a % b != 0 ? 1 : 0) */
static inline MbCheckedU8 mb_checked_div_ceil_u8(uint8_t a, uint8_t b) {
    MbCheckedU8 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (uint8_t)((unsigned int)(a / b) + ((a % b) != 0u ? 1u : 0u));
    r.is_some = true;
    return r;
}

static inline MbCheckedU16 mb_checked_div_ceil_u16(uint16_t a, uint16_t b) {
    MbCheckedU16 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (uint16_t)((unsigned int)(a / b) + ((a % b) != 0u ? 1u : 0u));
    r.is_some = true;
    return r;
}

static inline MbCheckedU32 mb_checked_div_ceil_u32(uint32_t a, uint32_t b) {
    MbCheckedU32 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (a / b) + ((a % b) != 0u ? 1u : 0u);
    r.is_some = true;
    return r;
}

static inline MbCheckedU64 mb_checked_div_ceil_u64(uint64_t a, uint64_t b) {
    MbCheckedU64 r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (a / b) + ((a % b) != 0u ? 1ULL : 0ULL);
    r.is_some = true;
    return r;
}

static inline MbCheckedUsize mb_checked_div_ceil_usize(size_t a, size_t b) {
    MbCheckedUsize r;
    if (b == 0u) { r.val = 0u; r.is_some = false; return r; }
    r.val = (a / b) + ((a % b) != 0u ? (size_t)1u : (size_t)0u);
    r.is_some = true;
    return r;
}

static inline uint8_t mb_div_ceil_u8(uint8_t a, uint8_t b) {
    MbCheckedU8 c = mb_checked_div_ceil_u8(a, b);
    if (!c.is_some) { mb_intr_trap("div_ceil_u8 division by zero"); }
    return c.val;
}

static inline uint16_t mb_div_ceil_u16(uint16_t a, uint16_t b) {
    MbCheckedU16 c = mb_checked_div_ceil_u16(a, b);
    if (!c.is_some) { mb_intr_trap("div_ceil_u16 division by zero"); }
    return c.val;
}

static inline uint32_t mb_div_ceil_u32(uint32_t a, uint32_t b) {
    MbCheckedU32 c = mb_checked_div_ceil_u32(a, b);
    if (!c.is_some) { mb_intr_trap("div_ceil_u32 division by zero"); }
    return c.val;
}

static inline uint64_t mb_div_ceil_u64(uint64_t a, uint64_t b) {
    MbCheckedU64 c = mb_checked_div_ceil_u64(a, b);
    if (!c.is_some) { mb_intr_trap("div_ceil_u64 division by zero"); }
    return c.val;
}

static inline size_t mb_div_ceil_usize(size_t a, size_t b) {
    MbCheckedUsize c = mb_checked_div_ceil_usize(a, b);
    if (!c.is_some) { mb_intr_trap("div_ceil_usize division by zero"); }
    return c.val;
}

/* -------------------------------------------------------------------------
 * Memory & pointer primitives (zero-len NULL safe, strict-aliasing safe)
 * ------------------------------------------------------------------------- */

static inline void mb_memcpy_nonoverlapping(void *dst, const void *src, size_t len) {
    if (len == 0u) {
        return;
    }
    if (dst == NULL || src == NULL) {
        mb_intr_trap("mb_memcpy_nonoverlapping null pointer with non-zero len");
    }
    memcpy(dst, src, len);
}

static inline void mb_memmove(void *dst, const void *src, size_t len) {
    if (len == 0u) {
        return;
    }
    if (dst == NULL || src == NULL) {
        mb_intr_trap("mb_memmove null pointer with non-zero len");
    }
    memmove(dst, src, len);
}

static inline void mb_memset(void *dst, uint8_t byte, size_t len) {
    if (len == 0u) {
        return;
    }
    if (dst == NULL) {
        mb_intr_trap("mb_memset null pointer with non-zero len");
    }
    memset(dst, (int)byte, len);
}

static inline int mb_memcmp(const void *a, const void *b, size_t len) {
    if (len == 0u) {
        return 0;
    }
    if (a == NULL || b == NULL) {
        mb_intr_trap("mb_memcmp null pointer with non-zero len");
    }
    return memcmp(a, b, len);
}

#ifndef MBLAZE_CORE_H
static inline uint8_t mb_read_unaligned_u8(const void *p) {
    uint8_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint16_t mb_read_unaligned_u16(const void *p) {
    uint16_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint32_t mb_read_unaligned_u32(const void *p) {
    uint32_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint64_t mb_read_unaligned_u64(const void *p) {
    uint64_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline void mb_write_unaligned_u8(void *p, uint8_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_u16(void *p, uint16_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_u32(void *p, uint32_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_u64(void *p, uint64_t v) { memcpy(p, &v, sizeof(v)); }
#endif /* MBLAZE_CORE_H */

static inline size_t mb_read_unaligned_usize(const void *p) {
    size_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline int8_t mb_read_unaligned_i8(const void *p) {
    int8_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline int16_t mb_read_unaligned_i16(const void *p) {
    int16_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}

#ifndef MBLAZE_CORE_H
static inline int32_t mb_read_unaligned_i32(const void *p) {
    int32_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline int64_t mb_read_unaligned_i64(const void *p) {
    int64_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}
#endif

static inline ptrdiff_t mb_read_unaligned_isize(const void *p) {
    ptrdiff_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline void mb_write_unaligned_usize(void *p, size_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_i8(void *p, int8_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_i16(void *p, int16_t v) { memcpy(p, &v, sizeof(v)); }
#ifndef MBLAZE_CORE_H
static inline void mb_write_unaligned_i32(void *p, int32_t v) { memcpy(p, &v, sizeof(v)); }
static inline void mb_write_unaligned_i64(void *p, int64_t v) { memcpy(p, &v, sizeof(v)); }
#endif
static inline void mb_write_unaligned_isize(void *p, ptrdiff_t v) { memcpy(p, &v, sizeof(v)); }

/* Volatile scalar & byte-wise reads/writes + non-elidable volatile zeroize */
static inline uint8_t mb_volatile_read_u8(const volatile uint8_t *p) { return *p; }
static inline uint16_t mb_volatile_read_u16(const volatile uint16_t *p) { return *p; }
static inline uint32_t mb_volatile_read_u32(const volatile uint32_t *p) { return *p; }
static inline uint64_t mb_volatile_read_u64(const volatile uint64_t *p) { return *p; }
static inline size_t mb_volatile_read_usize(const volatile size_t *p) { return *p; }
static inline int8_t mb_volatile_read_i8(const volatile int8_t *p) { return *p; }
static inline int16_t mb_volatile_read_i16(const volatile int16_t *p) { return *p; }
static inline int32_t mb_volatile_read_i32(const volatile int32_t *p) { return *p; }
static inline int64_t mb_volatile_read_i64(const volatile int64_t *p) { return *p; }
static inline ptrdiff_t mb_volatile_read_isize(const volatile ptrdiff_t *p) { return *p; }
static inline void *mb_volatile_read_ptr(void *const volatile *p) { return *p; }

static inline void mb_volatile_write_u8(volatile uint8_t *p, uint8_t v) { *p = v; }
static inline void mb_volatile_write_u16(volatile uint16_t *p, uint16_t v) { *p = v; }
static inline void mb_volatile_write_u32(volatile uint32_t *p, uint32_t v) { *p = v; }
static inline void mb_volatile_write_u64(volatile uint64_t *p, uint64_t v) { *p = v; }
static inline void mb_volatile_write_usize(volatile size_t *p, size_t v) { *p = v; }
static inline void mb_volatile_write_i8(volatile int8_t *p, int8_t v) { *p = v; }
static inline void mb_volatile_write_i16(volatile int16_t *p, int16_t v) { *p = v; }
static inline void mb_volatile_write_i32(volatile int32_t *p, int32_t v) { *p = v; }
static inline void mb_volatile_write_i64(volatile int64_t *p, int64_t v) { *p = v; }
static inline void mb_volatile_write_isize(volatile ptrdiff_t *p, ptrdiff_t v) { *p = v; }
static inline void mb_volatile_write_ptr(void *volatile *p, void *v) { *p = v; }

static inline void mb_volatile_read(void *dst, const volatile void *src, size_t len) {
    uint8_t *d = (uint8_t *)dst;
    const volatile uint8_t *s = (const volatile uint8_t *)src;
    size_t i;
    if (len == 0u) {
        return;
    }
    if (d == NULL || s == NULL) {
        mb_intr_trap("mb_volatile_read null pointer with non-zero len");
    }
    for (i = 0u; i < len; ++i) {
        d[i] = s[i];
    }
}

static inline void mb_volatile_write(volatile void *dst, const void *src, size_t len) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    size_t i;
    if (len == 0u) {
        return;
    }
    if (d == NULL || s == NULL) {
        mb_intr_trap("mb_volatile_write null pointer with non-zero len");
    }
    for (i = 0u; i < len; ++i) {
        d[i] = s[i];
    }
}

static inline void mb_zeroize_volatile(void *ptr, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)ptr;
    size_t i;
    if (len == 0u) {
        return;
    }
    if (p == NULL) {
        mb_intr_trap("mb_zeroize_volatile null pointer with non-zero len");
    }
    for (i = 0u; i < len; ++i) {
        p[i] = 0u;
    }
}

#endif /* MBLAZE_INTRINSICS_H */
