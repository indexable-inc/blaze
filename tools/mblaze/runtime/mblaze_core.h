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

#endif /* MBLAZE_CORE_H */
