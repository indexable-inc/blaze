#ifndef MBLAZE_CORE_H
#define MBLAZE_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Panic / assertion helper (zero UB, strict ISO C99)
 * ------------------------------------------------------------------------- */

static inline void mb_panic_cstr(const char *msg, const char *file, uint32_t line) {
    (void)fprintf(stderr, "mblaze panic: %s at %s:%lu\n",
                  msg != NULL ? msg : "explicit panic",
                  file != NULL ? file : "<unknown>",
                  (unsigned long)line);
    abort();
}

/* -------------------------------------------------------------------------
 * Zero-sized marker & pure ISO C99 128-bit integer structs (no __int128)
 * ------------------------------------------------------------------------- */

typedef struct MbPhantomData {
    uint8_t _unused;
} MbPhantomData;

typedef struct MbU128 {
    uint64_t lo;
    uint64_t hi;
} MbU128;

typedef struct MbI128 {
    uint64_t lo;
    int64_t hi;
} MbI128;

static inline MbU128 mb_u128_from_u64(uint64_t v) {
    MbU128 r;
    r.lo = v;
    r.hi = 0u;
    return r;
}

static inline uint64_t mb_u128_to_u64_sat(MbU128 v) {
    return (v.hi != 0u) ? UINT64_MAX : v.lo;
}

static inline MbU128 mb_u128_add(MbU128 a, MbU128 b) {
    MbU128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? 1u : 0u);
    return r;
}

static inline MbU128 mb_u128_mul_u64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32u;
    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;
    uint64_t mid = (p0 >> 32u) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    MbU128 r;
    r.lo = (p0 & 0xFFFFFFFFULL) | (mid << 32u);
    r.hi = p3 + (p1 >> 32u) + (p2 >> 32u) + (mid >> 32u);
    return r;
}

static inline MbU128 mb_u128_from_i64(int64_t v) {
    MbU128 r;
    r.lo = (uint64_t)v;
    r.hi = (v < 0) ? UINT64_MAX : 0u;
    return r;
}

static inline MbI128 mb_i128_from_i64(int64_t v) {
    MbI128 r;
    r.lo = (uint64_t)v;
    r.hi = (v < 0) ? -1 : 0;
    return r;
}

static inline MbI128 mb_i128_from_u64(uint64_t v) {
    MbI128 r;
    r.lo = v;
    r.hi = 0;
    return r;
}

static inline MbU128 mb_u128_from_i128(MbI128 v) {
    MbU128 r;
    r.lo = v.lo;
    r.hi = (uint64_t)v.hi;
    return r;
}

static inline MbI128 mb_i128_from_u128(MbU128 v) {
    MbI128 r;
    r.lo = v.lo;
    r.hi = (int64_t)v.hi;
    return r;
}

static inline uint64_t mb_u128_to_u64(MbU128 v) { return v.lo; }
static inline int64_t mb_i128_to_i64(MbI128 v) { return (int64_t)v.lo; }

static inline MbU128 mb_u128_sub(MbU128 a, MbU128 b) {
    MbU128 r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1u : 0u);
    return r;
}

static inline MbU128 mb_u128_mul(MbU128 a, MbU128 b) {
    MbU128 r = mb_u128_mul_u64(a.lo, b.lo);
    r.hi += a.lo * b.hi + a.hi * b.lo;
    return r;
}

static inline MbU128 mb_u128_shr(MbU128 a, uint32_t s) {
    MbU128 r;
    s &= 127u;
    if (s == 0u) { return a; }
    if (s >= 64u) {
        r.lo = a.hi >> (s - 64u);
        r.hi = 0u;
    } else {
        r.lo = (a.lo >> s) | (a.hi << (64u - s));
        r.hi = a.hi >> s;
    }
    return r;
}

static inline MbU128 mb_u128_shl(MbU128 a, uint32_t s) {
    MbU128 r;
    s &= 127u;
    if (s == 0u) { return a; }
    if (s >= 64u) {
        r.hi = a.lo << (s - 64u);
        r.lo = 0u;
    } else {
        r.hi = (a.hi << s) | (a.lo >> (64u - s));
        r.lo = a.lo << s;
    }
    return r;
}

static inline MbU128 mb_u128_and(MbU128 a, MbU128 b) { MbU128 r = { a.lo & b.lo, a.hi & b.hi }; return r; }
static inline MbU128 mb_u128_or(MbU128 a, MbU128 b)  { MbU128 r = { a.lo | b.lo, a.hi | b.hi }; return r; }
static inline MbU128 mb_u128_xor(MbU128 a, MbU128 b) { MbU128 r = { a.lo ^ b.lo, a.hi ^ b.hi }; return r; }

static inline int mb_u128_cmp(MbU128 a, MbU128 b) {
    if (a.hi != b.hi) { return a.hi < b.hi ? -1 : 1; }
    if (a.lo != b.lo) { return a.lo < b.lo ? -1 : 1; }
    return 0;
}

static inline int mb_i128_cmp(MbI128 a, MbI128 b) {
    if (a.hi != b.hi) { return a.hi < b.hi ? -1 : 1; }
    if (a.lo != b.lo) { return a.lo < b.lo ? -1 : 1; }
    return 0;
}

static inline MbI128 mb_i128_add(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_add(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}
static inline MbI128 mb_i128_sub(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_sub(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}
static inline MbI128 mb_i128_mul(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_mul(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}
static inline MbI128 mb_i128_neg(MbI128 a) {
    MbU128 z = { 0u, 0u };
    return mb_i128_from_u128(mb_u128_sub(z, mb_u128_from_i128(a)));
}
static inline MbU128 mb_u128_max(void) { MbU128 r = { UINT64_MAX, UINT64_MAX }; return r; }
static inline MbI128 mb_i128_max(void) { MbI128 r = { UINT64_MAX, INT64_MAX }; return r; }
static inline MbI128 mb_i128_min(void) { MbI128 r = { 0u, INT64_MIN }; return r; }

/* -------------------------------------------------------------------------
 * core::cmp::Ordering, core::time::Duration, core::fmt::Formatter, core::alloc::Layout
 * ------------------------------------------------------------------------- */

typedef enum MbOrdering {
    MB_ORD_LESS = -1,
    MB_ORD_EQUAL = 0,
    MB_ORD_GREATER = 1,
    MB_ORD_RELAXED = 10,
    MB_ORD_ACQUIRE = 11,
    MB_ORD_RELEASE = 12,
    MB_ORD_ACQREL = 13,
    MB_ORD_SEQCST = 14
} MbOrdering;

typedef struct MbDuration {
    uint64_t secs;
    uint32_t nanos;
} MbDuration;

static inline MbDuration MbDuration__from_nanos(uint64_t nanos) {
    MbDuration d;
    d.secs = nanos / 1000000000ULL;
    d.nanos = (uint32_t)(nanos % 1000000000ULL);
    return d;
}

static inline MbDuration MbDuration__from_secs(uint64_t secs) {
    MbDuration d;
    d.secs = secs;
    d.nanos = 0u;
    return d;
}

static inline MbU128 MbDuration__as_nanos(MbDuration d) {
    MbU128 base = mb_u128_mul_u64(d.secs, 1000000000ULL);
    return mb_u128_add(base, mb_u128_from_u64((uint64_t)d.nanos));
}

typedef struct MbFmtFormatter {
    FILE *out;
    size_t written;
} MbFmtFormatter;

static inline bool mb_fmt_write_cstr(MbFmtFormatter *f, const char *s, size_t len) {
    if (f != NULL && f->out != NULL && s != NULL && len > 0u) {
        size_t n = fwrite(s, 1u, len, f->out);
        f->written += n;
        return n == len;
    }
    if (f != NULL) {
        f->written += len;
    }
    return true;
}

typedef struct MbLayout {
    size_t size;
    size_t align;
} MbLayout;

static inline MbLayout MbLayout__from_size_align_unchecked(size_t size, size_t align) {
    MbLayout l;
    l.size = size;
    l.align = align;
    return l;
}

static inline size_t MbLayout__size(MbLayout self) {
    return self.size;
}

static inline size_t MbLayout__align(MbLayout self) {
    return self.align;
}

static inline MbLayout MbLayout__pad_to_align(MbLayout self) {
    size_t mask = (self.align > 0u) ? (self.align - 1u) : 0u;
    MbLayout out;
    out.size = (self.size + mask) & ~mask;
    out.align = self.align;
    return out;
}

/* -------------------------------------------------------------------------
 * Sequential ISO C99 atomic wrappers (zero C11 <stdatomic.h> dependency)
 * ------------------------------------------------------------------------- */

typedef struct MbAtomicU8 { uint8_t val; } MbAtomicU8;
typedef struct MbAtomicU32 { uint32_t val; } MbAtomicU32;
typedef struct MbAtomicU64 { uint64_t val; } MbAtomicU64;
typedef struct MbAtomicUsize { size_t val; } MbAtomicUsize;
typedef struct MbAtomicBool { bool val; } MbAtomicBool;

static inline MbAtomicU8 MbAtomicU8__new(uint8_t v) { MbAtomicU8 a; a.val = v; return a; }
static inline uint8_t MbAtomicU8__load(const MbAtomicU8 *a) { return a->val; }
static inline void MbAtomicU8__store(MbAtomicU8 *a, uint8_t v) { a->val = v; }
static inline uint8_t MbAtomicU8__fetch_add(MbAtomicU8 *a, uint8_t v) { uint8_t o = a->val; a->val = (uint8_t)(o + v); return o; }
static inline uint8_t MbAtomicU8__fetch_sub(MbAtomicU8 *a, uint8_t v) { uint8_t o = a->val; a->val = (uint8_t)(o - v); return o; }
static inline uint8_t MbAtomicU8__swap(MbAtomicU8 *a, uint8_t v) { uint8_t o = a->val; a->val = v; return o; }

static inline MbAtomicU32 MbAtomicU32__new(uint32_t v) { MbAtomicU32 a; a.val = v; return a; }
static inline uint32_t MbAtomicU32__load(const MbAtomicU32 *a) { return a->val; }
static inline void MbAtomicU32__store(MbAtomicU32 *a, uint32_t v) { a->val = v; }
static inline uint32_t MbAtomicU32__fetch_add(MbAtomicU32 *a, uint32_t v) { uint32_t o = a->val; a->val = o + v; return o; }
static inline uint32_t MbAtomicU32__fetch_sub(MbAtomicU32 *a, uint32_t v) { uint32_t o = a->val; a->val = o - v; return o; }
static inline uint32_t MbAtomicU32__swap(MbAtomicU32 *a, uint32_t v) { uint32_t o = a->val; a->val = v; return o; }

static inline MbAtomicU64 MbAtomicU64__new(uint64_t v) { MbAtomicU64 a; a.val = v; return a; }
static inline uint64_t MbAtomicU64__load(const MbAtomicU64 *a) { return a->val; }
static inline void MbAtomicU64__store(MbAtomicU64 *a, uint64_t v) { a->val = v; }
static inline uint64_t MbAtomicU64__fetch_add(MbAtomicU64 *a, uint64_t v) { uint64_t o = a->val; a->val = o + v; return o; }
static inline uint64_t MbAtomicU64__fetch_sub(MbAtomicU64 *a, uint64_t v) { uint64_t o = a->val; a->val = o - v; return o; }
static inline uint64_t MbAtomicU64__swap(MbAtomicU64 *a, uint64_t v) { uint64_t o = a->val; a->val = v; return o; }

static inline MbAtomicUsize MbAtomicUsize__new(size_t v) { MbAtomicUsize a; a.val = v; return a; }
static inline size_t MbAtomicUsize__load(const MbAtomicUsize *a) { return a->val; }
static inline void MbAtomicUsize__store(MbAtomicUsize *a, size_t v) { a->val = v; }
static inline size_t MbAtomicUsize__fetch_add(MbAtomicUsize *a, size_t v) { size_t o = a->val; a->val = o + v; return o; }
static inline size_t MbAtomicUsize__fetch_sub(MbAtomicUsize *a, size_t v) { size_t o = a->val; a->val = o - v; return o; }
static inline size_t MbAtomicUsize__swap(MbAtomicUsize *a, size_t v) { size_t o = a->val; a->val = v; return o; }

static inline MbAtomicBool MbAtomicBool__new(bool v) { MbAtomicBool a; a.val = v; return a; }
static inline bool MbAtomicBool__load(const MbAtomicBool *a) { return a->val; }
static inline void MbAtomicBool__store(MbAtomicBool *a, bool v) { a->val = v; }
static inline bool MbAtomicBool__swap(MbAtomicBool *a, bool v) { bool o = a->val; a->val = v; return o; }

/* -------------------------------------------------------------------------
 * Strict-aliasing & alignment safe unaligned loads/stores (via memcpy)
 * ------------------------------------------------------------------------- */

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

static inline uint32_t mb_from_le_bytes_u32(const uint8_t b[4]) {
    return ((uint32_t)b[0]) |
           ((uint32_t)b[1] << 8u) |
           ((uint32_t)b[2] << 16u) |
           ((uint32_t)b[3] << 24u);
}

static inline uint64_t mb_from_le_bytes_u64(const uint8_t b[8]) {
    return ((uint64_t)b[0]) |
           ((uint64_t)b[1] << 8u) |
           ((uint64_t)b[2] << 16u) |
           ((uint64_t)b[3] << 24u) |
           ((uint64_t)b[4] << 32u) |
           ((uint64_t)b[5] << 40u) |
           ((uint64_t)b[6] << 48u) |
           ((uint64_t)b[7] << 56u);
}

/* -------------------------------------------------------------------------
 * Portable ISO C99 integer intrinsics (power-of-two, rotate, saturating, wrapping)
 * ------------------------------------------------------------------------- */

static inline bool mb_is_pow2_u8(uint8_t x) { return x != 0u && ((uint8_t)(x & (uint8_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u16(uint16_t x) { return x != 0u && ((uint16_t)(x & (uint16_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u32(uint32_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_u64(uint64_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_usize(size_t x) { return x != 0u && (x & (x - 1u)) == 0u; }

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

static inline uint32_t mb_wrap_neg_u32(uint32_t x) { return (uint32_t)(0u - x); }
static inline uint64_t mb_wrap_neg_u64(uint64_t x) { return (uint64_t)(0ULL - x); }
static inline size_t mb_wrap_neg_usize(size_t x) { return (size_t)((size_t)0u - x); }
static inline uint8_t mb_wrap_neg_u8(uint8_t x) { return (uint8_t)(0u - (unsigned int)x); }
static inline uint16_t mb_wrap_neg_u16(uint16_t x) { return (uint16_t)(0u - (unsigned int)x); }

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

/* -------------------------------------------------------------------------
 * UTF-8 `Chars<'a>` iterator & `char` / `str` ASCII helpers (pure ISO C99)
 * ------------------------------------------------------------------------- */

typedef struct MbChars {
    const char *ptr;
    size_t len;
} MbChars;

typedef struct MbCharIndices {
    const char *ptr;
    size_t len;
    size_t pos;
} MbCharIndices;

static inline bool mb_chars_next(MbChars *c, uint32_t *out_cp) {
    unsigned char b0;
    if (c->len == 0u) {
        return false;
    }
    b0 = (unsigned char)c->ptr[0];
    if ((b0 & 0x80u) == 0u) {
        *out_cp = (uint32_t)b0;
        c->ptr += 1u;
        c->len -= 1u;
        return true;
    }
    if ((b0 & 0xE0u) == 0xC0u && c->len >= 2u) {
        unsigned char b1 = (unsigned char)c->ptr[1];
        *out_cp = ((uint32_t)(b0 & 0x1Fu) << 6u) | (uint32_t)(b1 & 0x3Fu);
        c->ptr += 2u;
        c->len -= 2u;
        return true;
    }
    if ((b0 & 0xF0u) == 0xE0u && c->len >= 3u) {
        unsigned char b1 = (unsigned char)c->ptr[1];
        unsigned char b2 = (unsigned char)c->ptr[2];
        *out_cp = ((uint32_t)(b0 & 0x0Fu) << 12u) |
                  ((uint32_t)(b1 & 0x3Fu) << 6u) |
                  (uint32_t)(b2 & 0x3Fu);
        c->ptr += 3u;
        c->len -= 3u;
        return true;
    }
    if ((b0 & 0xF8u) == 0xF0u && c->len >= 4u) {
        unsigned char b1 = (unsigned char)c->ptr[1];
        unsigned char b2 = (unsigned char)c->ptr[2];
        unsigned char b3 = (unsigned char)c->ptr[3];
        *out_cp = ((uint32_t)(b0 & 0x07u) << 18u) |
                  ((uint32_t)(b1 & 0x3Fu) << 12u) |
                  ((uint32_t)(b2 & 0x3Fu) << 6u) |
                  (uint32_t)(b3 & 0x3Fu);
        c->ptr += 4u;
        c->len -= 4u;
        return true;
    }
    *out_cp = (uint32_t)b0;
    c->ptr += 1u;
    c->len -= 1u;
    return true;
}

static inline bool mb_chars_next_back(MbChars *c, uint32_t *out_cp) {
    size_t start;
    MbChars sub;
    if (c->len == 0u) {
        return false;
    }
    start = c->len - 1u;
    while (start > 0u && (((unsigned char)c->ptr[start]) & 0xC0u) == 0x80u) {
        start -= 1u;
    }
    sub.ptr = c->ptr + start;
    sub.len = c->len - start;
    c->len = start;
    return mb_chars_next(&sub, out_cp);
}

static inline bool mb_char_indices_next(MbCharIndices *ci, size_t *out_idx, uint32_t *out_cp) {
    MbChars tmp;
    size_t before;
    if (ci->pos >= ci->len) {
        return false;
    }
    before = ci->pos;
    tmp.ptr = ci->ptr + ci->pos;
    tmp.len = ci->len - ci->pos;
    if (!mb_chars_next(&tmp, out_cp)) {
        return false;
    }
    ci->pos = ci->len - tmp.len;
    *out_idx = before;
    return true;
}

static inline bool mb_str_is_ascii(const char *ptr, size_t len) {
    size_t i;
    for (i = 0u; i < len; i += 1u) {
        if (((unsigned char)ptr[i]) >= 0x80u) {
            return false;
        }
    }
    return true;
}

static inline bool mb_char_is_ascii(uint32_t c) { return c <= 0x7Fu; }
static inline bool mb_char_is_ascii_alphabetic(uint32_t c) {
    return (c >= (uint32_t)'A' && c <= (uint32_t)'Z') || (c >= (uint32_t)'a' && c <= (uint32_t)'z');
}
static inline bool mb_char_is_ascii_digit(uint32_t c) {
    return c >= (uint32_t)'0' && c <= (uint32_t)'9';
}
static inline bool mb_char_is_ascii_alphanumeric(uint32_t c) {
    return mb_char_is_ascii_alphabetic(c) || mb_char_is_ascii_digit(c);
}
static inline bool mb_char_is_ascii_hexdigit(uint32_t c) {
    return mb_char_is_ascii_digit(c) ||
           (c >= (uint32_t)'a' && c <= (uint32_t)'f') ||
           (c >= (uint32_t)'A' && c <= (uint32_t)'F');
}
static inline bool mb_char_is_ascii_control(uint32_t c) {
    return c <= 0x1Fu || c == 0x7Fu;
}
static inline bool mb_char_is_ascii_whitespace(uint32_t c) {
    return c == (uint32_t)' ' || c == (uint32_t)'\t' || c == (uint32_t)'\n' ||
           c == (uint32_t)'\r' || c == (uint32_t)'\f';
}
static inline size_t mb_char_len_utf8(uint32_t c) {
    if (c < 0x80u) { return 1u; }
    if (c < 0x800u) { return 2u; }
    if (c < 0x10000u) { return 3u; }
    return 4u;
}

typedef struct MbLines {
    const char *ptr;
    size_t len;
} MbLines;

static inline MbLines mb_str_lines(const char *ptr, size_t len) {
    MbLines l;
    l.ptr = ptr;
    l.len = len;
    return l;
}

static inline bool mb_lines_next(MbLines *l, const char **out_ptr, size_t *out_len) {
    size_t i;
    size_t line_len;
    if (l->len == 0u) {
        return false;
    }
    i = 0u;
    while (i < l->len && l->ptr[i] != '\n') {
        i += 1u;
    }
    line_len = i;
    if (line_len > 0u && l->ptr[line_len - 1u] == '\r') {
        line_len -= 1u;
    }
    *out_ptr = l->ptr;
    *out_len = line_len;
    if (i < l->len) {
        l->ptr += i + 1u;
        l->len -= i + 1u;
    } else {
        l->ptr += l->len;
        l->len = 0u;
    }
    return true;
}

static inline double mb_f64_min(double a, double b) { return a < b ? a : b; }
static inline double mb_f64_max(double a, double b) { return a > b ? a : b; }
static inline double mb_f64_abs(double a) { return a < 0.0 ? -a : a; }
static inline double mb_f64_floor(double a) {
    int64_t i = (int64_t)a;
    double d = (double)i;
    return (a < d) ? (d - 1.0) : d;
}
static inline double mb_f64_round(double a) {
    return (a >= 0.0) ? mb_f64_floor(a + 0.5) : -mb_f64_floor(-a + 0.5);
}
static inline uint64_t mb_f64_to_bits(double a) {
    uint64_t u = 0u;
    memcpy(&u, &a, sizeof(u));
    return u;
}
static inline double mb_f64_from_bits(uint64_t u) {
    double a = 0.0;
    memcpy(&a, &u, sizeof(a));
    return a;
}
static inline float mb_f32_min(float a, float b) { return a < b ? a : b; }
static inline float mb_f32_max(float a, float b) { return a > b ? a : b; }
static inline float mb_f32_abs(float a) { return a < 0.0f ? -a : a; }
static inline uint32_t mb_f32_to_bits(float a) {
    uint32_t u = 0u;
    memcpy(&u, &a, sizeof(u));
    return u;
}
static inline float mb_f32_from_bits(uint32_t u) {
    float a = 0.0f;
    memcpy(&a, &u, sizeof(a));
    return a;
}

static inline uint64_t mb_next_pow2_u64(uint64_t x) {
    if (x <= 1u) { return 1u; }
    x -= 1u;
    x |= x >> 1u;
    x |= x >> 2u;
    x |= x >> 4u;
    x |= x >> 8u;
    x |= x >> 16u;
    x |= x >> 32u;
    return x + 1u;
}

#endif /* MBLAZE_CORE_H */
