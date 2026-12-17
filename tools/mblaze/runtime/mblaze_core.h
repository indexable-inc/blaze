#ifndef MBLAZE_CORE_H
#define MBLAZE_CORE_H

#include "mblaze_sys_state.h"
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "mblaze_unicode_char.h"
#ifdef MBLAZE_TEST_CATCH_PANIC
#include <setjmp.h>
#endif

/* -------------------------------------------------------------------------
 * Panic, assertion, and bounds-check helpers (zero UB, strict ISO C99)
 * ------------------------------------------------------------------------- */

#ifdef MBLAZE_TEST_CATCH_PANIC
typedef struct MbTestPanicState {
    jmp_buf env;
    bool armed;
    bool caught;
    const char *file;
    uint32_t line;
    char msg[256];
} MbTestPanicState;

#ifdef MBLAZE_SHARDED
extern MbTestPanicState mb_test_panic_state;
#define MBLAZE_DEFINE_PANIC_STATE MbTestPanicState mb_test_panic_state;
#else
static MbTestPanicState mb_test_panic_state;
#endif

#define MBLAZE_TEST_EXPECT_PANIC(out_panicked, code_block)                     \
    do {                                                                       \
        mb_test_panic_state.armed = true;                                      \
        mb_test_panic_state.caught = false;                                    \
        mb_test_panic_state.file = NULL;                                       \
        mb_test_panic_state.line = 0u;                                         \
        mb_test_panic_state.msg[0] = '\0';                                     \
        if (setjmp(mb_test_panic_state.env) == 0) {                            \
            code_block;                                                        \
        }                                                                      \
        mb_test_panic_state.armed = false;                                     \
        *(out_panicked) = mb_test_panic_state.caught;                          \
    } while (0)
#endif /* MBLAZE_TEST_CATCH_PANIC */

static inline void mblaze_panic_at(const char *file, uint32_t line, const char *msg) {
    const char *safe_file = (file != NULL) ? file : "<unknown>";
    const char *safe_msg = (msg != NULL) ? msg : "explicit panic";
#ifdef MBLAZE_TEST_CATCH_PANIC
    if (mb_test_panic_state.armed) {
        size_t n = strlen(safe_msg);
        if (n >= sizeof(mb_test_panic_state.msg)) {
            n = sizeof(mb_test_panic_state.msg) - 1u;
        }
        if (n > 0u) {
            memcpy(mb_test_panic_state.msg, safe_msg, n);
        }
        mb_test_panic_state.msg[n] = '\0';
        mb_test_panic_state.file = safe_file;
        mb_test_panic_state.line = line;
        mb_test_panic_state.caught = true;
        mb_test_panic_state.armed = false;
        longjmp(mb_test_panic_state.env, 1);
    }
#endif
    (void)fprintf(stderr, "%s:%lu: mblaze panic: %s\n",
                  safe_file,
                  (unsigned long)line,
                  safe_msg);
    abort();
}

static inline void mblaze_panic_bounds_at(const char *file,
                                          uint32_t line,
                                          size_t index,
                                          size_t len) {
    char buf[128];
    (void)snprintf(buf, sizeof(buf),
                   "index out of bounds: index %llu >= len %llu",
                   (unsigned long long)index,
                   (unsigned long long)len);
    mblaze_panic_at(file, line, buf);
}

#define mblaze_panic(msg) \
    mblaze_panic_at(__FILE__, (uint32_t)__LINE__, (msg))

#define mblaze_panic_bounds(idx, len) \
    mblaze_panic_bounds_at(__FILE__, (uint32_t)__LINE__, (size_t)(idx), (size_t)(len))

#define mblaze_assert(cond, msg)                                               \
    do {                                                                       \
        if (!(cond)) {                                                         \
            mblaze_panic_at(__FILE__, (uint32_t)__LINE__, (msg));              \
        }                                                                      \
    } while (0)

#define mblaze_unreachable() \
    mblaze_panic_at(__FILE__, (uint32_t)__LINE__, "entered unreachable code")

static inline void mb_panic_cstr(const char *msg, const char *file, uint32_t line) {
    mblaze_panic_at(file, line, msg);
}

/* -------------------------------------------------------------------------
 * Zero-sized marker & pure ISO C99 128-bit integer structs (no __int128)
 * ------------------------------------------------------------------------- */

typedef struct MbPhantomData {
    uint8_t _unused;
} MbPhantomData;

#ifndef MB_DEF_BIT_COUNT
#define MB_DEF_BIT_COUNT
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
#endif /* MB_DEF_BIT_COUNT */

typedef struct MbU128 {
    uint64_t lo;
    uint64_t hi;
} MbU128;

typedef struct MbI128 {
    uint64_t lo;
    int64_t hi;
} MbI128;

/* The C99 bootstrap ABI requires two limbs with natural 8-byte alignment.
 * Reject an incompatible C target before executing generated field accesses. */
struct MbU128Probe { char pad; MbU128 value; };
struct MbI128Probe { char pad; MbI128 value; };
typedef char MbWideIntegerAbi[
    sizeof(MbU128) == 16 && offsetof(MbU128, hi) == 8 && offsetof(struct MbU128Probe, value) == 8 &&
    sizeof(MbI128) == 16 && offsetof(MbI128, hi) == 8 && offsetof(struct MbI128Probe, value) == 8
        ? 1 : -1];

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
    uint64_t a_lo = a & UINT64_C(0xFFFFFFFF);
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & UINT64_C(0xFFFFFFFF);
    uint64_t b_hi = b >> 32u;
    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;
    uint64_t mid = (p0 >> 32u) + (p1 & UINT64_C(0xFFFFFFFF)) + (p2 & UINT64_C(0xFFFFFFFF));
    MbU128 r;
    r.lo = (p0 & UINT64_C(0xFFFFFFFF)) | (mid << 32u);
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
    memcpy(&r.hi, &v.hi, sizeof(r.hi));
    return r;
}

static inline uint64_t mb_u128_to_u64(MbU128 v) { return v.lo; }
static inline int64_t mb_i128_to_i64(MbI128 v) {
    int64_t lo;
    memcpy(&lo, &v.lo, sizeof(lo));
    return lo;
}

static inline MbU128 mb_u128_sub(MbU128 a, MbU128 b) {
    MbU128 r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1u : 0u);
    return r;
}

static inline MbU128 mb_i128_unsigned_abs(MbI128 v) {
    MbU128 u;
    u.lo = v.lo;
    u.hi = (uint64_t)v.hi;
    if (v.hi < 0) {
        MbU128 z = { UINT64_C(0), UINT64_C(0) };
        return mb_u128_sub(z, u);
    }
    return u;
}

static inline bool mb_i128_checked_add_u128(MbI128 a, MbU128 b, MbI128 *out) {
    MbU128 smax = { UINT64_C(0xffffffffffffffff), UINT64_C(0x7fffffffffffffff) };
    MbU128 au;
    MbU128 room;
    au.lo = a.lo;
    au.hi = (uint64_t)a.hi;
    room = mb_u128_sub(smax, au);
    if (b.hi > room.hi || (b.hi == room.hi && b.lo > room.lo)) { return false; }
    *out = mb_i128_from_u128(mb_u128_add(au, b));
    return true;
}

static inline bool mb_i128_checked_sub_u128(MbI128 a, MbU128 b, MbI128 *out) {
    MbU128 smin = { UINT64_C(0), UINT64_C(0x8000000000000000) };
    MbU128 au;
    MbU128 room;
    au.lo = a.lo;
    au.hi = (uint64_t)a.hi;
    room = mb_u128_sub(au, smin);
    if (b.hi > room.hi || (b.hi == room.hi && b.lo > room.lo)) { return false; }
    *out = mb_i128_from_u128(mb_u128_sub(au, b));
    return true;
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

static inline MbU128 mb_wrapping_add_signed_u128(MbU128 a, MbI128 b) {
    return mb_u128_add(a, mb_u128_from_i128(b));
}

static inline MbU128 mb_abs_diff_u128(MbU128 a, MbU128 b) {
    return mb_u128_cmp(a, b) >= 0 ? mb_u128_sub(a, b) : mb_u128_sub(b, a);
}

static inline MbU128 mb_abs_diff_i128(MbI128 a, MbI128 b) {
    MbU128 ua = mb_u128_from_i128(a), ub = mb_u128_from_i128(b);
    return mb_i128_cmp(a, b) >= 0 ? mb_u128_sub(ua, ub) : mb_u128_sub(ub, ua);
}

static inline MbU128 mb_clamp_u128(MbU128 x, MbU128 min, MbU128 max) {
    mblaze_assert(mb_u128_cmp(min, max) <= 0, "clamp_u128 reversed bounds");
    return mb_u128_cmp(x, min) < 0 ? min : (mb_u128_cmp(x, max) > 0 ? max : x);
}

static inline MbI128 mb_clamp_i128(MbI128 x, MbI128 min, MbI128 max) {
    mblaze_assert(mb_i128_cmp(min, max) <= 0, "clamp_i128 reversed bounds");
    return mb_i128_cmp(x, min) < 0 ? min : (mb_i128_cmp(x, max) > 0 ? max : x);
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
static inline bool mb_checked_add_signed_u128(MbU128 a, MbI128 b, MbU128 *out) {
    *out = mb_wrapping_add_signed_u128(a, b);
    return (mb_u128_cmp(*out, a) < 0) == (b.hi < 0);
}
static inline MbU128 mb_saturating_add_signed_u128(MbU128 a, MbI128 b) {
    MbU128 sum;
    return mb_checked_add_signed_u128(a, b, &sum) ? sum : (b.hi < 0 ? mb_u128_from_u64(0) : mb_u128_max());
}
static inline MbI128 mb_i128_max(void) { MbI128 r = { UINT64_MAX, INT64_MAX }; return r; }

static inline bool mb_u128_checked_add(MbU128 a, MbU128 b, MbU128 *out) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? UINT64_C(1) : UINT64_C(0);
    if (a.hi > UINT64_MAX - b.hi || (a.hi + b.hi) > UINT64_MAX - carry) { return false; }
    out->lo = lo;
    out->hi = a.hi + b.hi + carry;
    return true;
}

static inline bool mb_u128_checked_sub(MbU128 a, MbU128 b, MbU128 *out) {
    if (mb_u128_cmp(a, b) < 0) { return false; }
    *out = mb_u128_sub(a, b);
    return true;
}

static inline bool mb_u128_checked_mul(MbU128 a, MbU128 b, MbU128 *out) {
    if (a.hi != 0u && b.hi != 0u) { return false; }
    {
        MbU128 p = mb_u128_mul_u64(a.lo, b.lo);
        uint64_t cross = 0u;
        if (a.hi != 0u) {
            if (b.lo != 0u && a.hi > UINT64_MAX / b.lo) { return false; }
            cross = a.hi * b.lo;
        } else if (b.hi != 0u) {
            if (a.lo != 0u && b.hi > UINT64_MAX / a.lo) { return false; }
            cross = b.hi * a.lo;
        }
        if (p.hi > UINT64_MAX - cross) { return false; }
        out->lo = p.lo;
        out->hi = p.hi + cross;
        return true;
    }
}

static inline bool mb_i128_checked_add(MbI128 a, MbI128 b, MbI128 *out) {
    MbI128 r = mb_i128_add(a, b);
    bool sa = (a.hi < 0);
    bool sb = (b.hi < 0);
    bool sr = (r.hi < 0);
    if (sa == sb && sr != sa) { return false; }
    *out = r;
    return true;
}

static inline bool mb_i128_checked_sub(MbI128 a, MbI128 b, MbI128 *out) {
    MbI128 r = mb_i128_sub(a, b);
    bool sa = (a.hi < 0);
    bool sb = (b.hi < 0);
    bool sr = (r.hi < 0);
    if (sa != sb && sr != sa) { return false; }
    *out = r;
    return true;
}

static inline bool mb_i128_checked_mul(MbI128 a, MbI128 b, MbI128 *out) {
    bool neg = (a.hi < 0) != (b.hi < 0);
    MbU128 ua = mb_u128_from_i128(a);
    MbU128 ub = mb_u128_from_i128(b);
    MbU128 prod;
    if (a.hi < 0) { ua = mb_u128_sub(mb_u128_from_u64(0u), ua); }
    if (b.hi < 0) { ub = mb_u128_sub(mb_u128_from_u64(0u), ub); }
    if (!mb_u128_checked_mul(ua, ub, &prod)) { return false; }
    if (neg) {
        if (prod.hi > UINT64_C(0x8000000000000000) ||
            (prod.hi == UINT64_C(0x8000000000000000) && prod.lo != 0u)) { return false; }
        *out = mb_i128_from_u128(mb_u128_sub(mb_u128_from_u64(0u), prod));
    } else {
        if (prod.hi >= UINT64_C(0x8000000000000000)) { return false; }
        *out = mb_i128_from_u128(prod);
    }
    return true;
}
static inline MbI128 mb_i128_min(void) { MbI128 r = { 0u, INT64_MIN }; return r; }

static inline MbU128 mb_u128_not(MbU128 a) {
    MbU128 r = { ~a.lo, ~a.hi };
    return r;
}

static inline uint32_t mb_u128_leading_zeros(MbU128 a) {
    return a.hi == 0u ? 64u + mb_clz_u64(a.lo) : mb_clz_u64(a.hi);
}

static inline uint32_t mb_u128_trailing_zeros(MbU128 a) {
    return a.lo == 0u ? 64u + mb_ctz_u64(a.hi) : mb_ctz_u64(a.lo);
}

static inline uint32_t mb_u128_count_ones(MbU128 a) {
    return mb_popcnt_u64(a.lo) + mb_popcnt_u64(a.hi);
}

/* Align the divisor with the dividend's top bit. Each subtraction and
 * subsequent shift stays within two limbs, even with the top bit set. */
static inline bool mb_u128_checked_divmod(MbU128 a, MbU128 b, MbU128 *quot, MbU128 *rem) {
    MbU128 q = { 0u, 0u };
    if ((b.lo | b.hi) == 0u) { return false; }
    if (a.hi == 0u && b.hi == 0u) {
        q.lo = a.lo / b.lo;
        a.lo %= b.lo;
    } else if (mb_u128_cmp(a, b) >= 0) {
        uint32_t shift = mb_u128_leading_zeros(b) - mb_u128_leading_zeros(a);
        MbU128 divisor = mb_u128_shl(b, shift);
        MbU128 bit = mb_u128_shl(mb_u128_from_u64(1u), shift);
        do {
            if (mb_u128_cmp(a, divisor) >= 0) {
                a = mb_u128_sub(a, divisor);
                q = mb_u128_or(q, bit);
            }
            divisor = mb_u128_shr(divisor, 1u);
            bit = mb_u128_shr(bit, 1u);
        } while ((bit.lo | bit.hi) != 0u);
    }
    if (quot != NULL) { *quot = q; }
    if (rem != NULL) { *rem = a; }
    return true;
}

static inline bool mb_u128_checked_div(MbU128 a, MbU128 b, MbU128 *out) {
    return mb_u128_checked_divmod(a, b, out, NULL);
}

static inline bool mb_u128_checked_rem(MbU128 a, MbU128 b, MbU128 *out) {
    return mb_u128_checked_divmod(a, b, NULL, out);
}

static inline MbU128 mb_u128_div(MbU128 a, MbU128 b) {
    MbU128 q = { 0u, 0u };
    mblaze_assert(mb_u128_checked_div(a, b, &q), "u128 division by zero");
    return q;
}

static inline MbU128 mb_wrapping_div_u128(MbU128 a, MbU128 b) {
    return mb_u128_div(a, b);
}

static inline MbI128 mb_wrapping_div_i128(MbI128 a, MbI128 b) {
    MbU128 q = mb_u128_div(mb_i128_unsigned_abs(a), mb_i128_unsigned_abs(b));
    if ((a.hi < 0) != (b.hi < 0)) { q = mb_u128_sub(mb_u128_from_u64(0u), q); }
    return mb_i128_from_u128(q);
}

static inline MbU128 mb_u128_rem(MbU128 a, MbU128 b) {
    MbU128 r = { 0u, 0u };
    mblaze_assert(mb_u128_checked_rem(a, b, &r), "u128 remainder by zero");
    return r;
}

static inline bool mb_next_multiple_checked_u128(MbU128 a, MbU128 b, MbU128 *out) {
    MbU128 rem;
    if (!mb_u128_checked_rem(a, b, &rem)) { return false; }
    if ((rem.lo | rem.hi) == 0u) {
        *out = a;
        return true;
    }
    return mb_u128_checked_add(a, mb_u128_sub(b, rem), out);
}

static inline bool mb_u128_is_multiple_of(MbU128 a, MbU128 b) {
    MbU128 rem;
    if (!mb_u128_checked_rem(a, b, &rem)) { return (a.lo | a.hi) == 0u; }
    return (rem.lo | rem.hi) == 0u;
}

static inline MbU128 mb_u128_next_multiple_of(MbU128 a, MbU128 b) {
    MbU128 out = { 0u, 0u };
    mblaze_assert(mb_next_multiple_checked_u128(a, b, &out), "u128 next_multiple_of zero divisor or overflow");
    return out;
}

static inline MbU128 mb_u128_div_ceil(MbU128 a, MbU128 b) {
    MbU128 q = { 0u, 0u };
    MbU128 r = { 0u, 0u };
    mblaze_assert(mb_u128_checked_divmod(a, b, &q, &r), "u128 division by zero");
    return (r.hi | r.lo) == 0u ? q : mb_u128_add(q, mb_u128_from_u64(1u));
}

static inline MbU128 mb_u128_saturating_add(MbU128 a, MbU128 b) {
    MbU128 r;
    return mb_u128_checked_add(a, b, &r) ? r : mb_u128_max();
}

static inline MbU128 mb_u128_saturating_sub(MbU128 a, MbU128 b) {
    MbU128 r;
    return mb_u128_checked_sub(a, b, &r) ? r : mb_u128_from_u64(0u);
}

static inline MbU128 mb_u128_saturating_mul(MbU128 a, MbU128 b) {
    MbU128 r;
    return mb_u128_checked_mul(a, b, &r) ? r : mb_u128_max();
}

static inline MbU128 mb_u128_rotate_left(MbU128 a, uint32_t shift) {
    return mb_u128_or(mb_u128_shl(a, shift), mb_u128_shr(a, 0u - shift));
}

static inline MbU128 mb_u128_rotate_right(MbU128 a, uint32_t shift) {
    return mb_u128_or(mb_u128_shr(a, shift), mb_u128_shl(a, 0u - shift));
}

static inline bool mb_u128_is_power_of_two(MbU128 a) {
    return mb_u128_count_ones(a) == 1u;
}

static inline bool mb_u128_checked_next_power_of_two(MbU128 a, MbU128 *out) {
    MbU128 one = mb_u128_from_u64(1u);
    uint32_t shift;
    if (mb_u128_cmp(a, one) <= 0) {
        *out = one;
        return true;
    }
    shift = 128u - mb_u128_leading_zeros(mb_u128_sub(a, one));
    if (shift == 128u) { return false; }
    *out = mb_u128_shl(one, shift);
    return true;
}

static inline MbU128 mb_u128_next_power_of_two(MbU128 a) {
    MbU128 r = { 0u, 0u };
    (void)mb_u128_checked_next_power_of_two(a, &r);
    return r;
}

static inline MbI128 mb_i128_not(MbI128 a) {
    return mb_i128_from_u128(mb_u128_not(mb_u128_from_i128(a)));
}

static inline MbI128 mb_i128_and(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_and(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}

static inline MbI128 mb_i128_or(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_or(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}

static inline MbI128 mb_i128_xor(MbI128 a, MbI128 b) {
    return mb_i128_from_u128(mb_u128_xor(mb_u128_from_i128(a), mb_u128_from_i128(b)));
}

static inline MbI128 mb_i128_shl(MbI128 a, uint32_t shift) {
    return mb_i128_from_u128(mb_u128_shl(mb_u128_from_i128(a), shift));
}

static inline MbI128 mb_i128_shr(MbI128 a, uint32_t shift) {
    MbU128 bits = mb_u128_from_i128(a);
    /* Complement before and after the logical shift to fill with ones. */
    if (a.hi < 0) {
        bits = mb_u128_not(mb_u128_shr(mb_u128_not(bits), shift));
    } else {
        bits = mb_u128_shr(bits, shift);
    }
    return mb_i128_from_u128(bits);
}

static inline bool mb_i128_checked_divmod(MbI128 a, MbI128 b, MbI128 *quot, MbI128 *rem) {
    MbU128 q;
    MbU128 r;
    if (a.hi == INT64_MIN && a.lo == 0u && b.hi == -1 && b.lo == UINT64_MAX) {
        return false;
    }
    if (!mb_u128_checked_divmod(mb_i128_unsigned_abs(a), mb_i128_unsigned_abs(b), &q, &r)) {
        return false;
    }
    if (quot != NULL) {
        if ((a.hi < 0) != (b.hi < 0)) { q = mb_u128_sub(mb_u128_from_u64(0u), q); }
        *quot = mb_i128_from_u128(q);
    }
    if (rem != NULL) {
        if (a.hi < 0) { r = mb_u128_sub(mb_u128_from_u64(0u), r); }
        *rem = mb_i128_from_u128(r);
    }
    return true;
}

static inline bool mb_i128_checked_div(MbI128 a, MbI128 b, MbI128 *out) {
    return mb_i128_checked_divmod(a, b, out, NULL);
}

static inline bool mb_i128_checked_rem(MbI128 a, MbI128 b, MbI128 *out) {
    return mb_i128_checked_divmod(a, b, NULL, out);
}

static inline MbI128 mb_i128_div_ceil(MbI128 a, MbI128 b) {
    MbI128 q = { 0u, 0 }, rem = { 0u, 0 };
    mblaze_assert(mb_i128_checked_divmod(a, b, &q, &rem), "i128 div_ceil zero divisor or overflow");
    if ((rem.lo != 0u || rem.hi != 0) && (rem.hi < 0) == (b.hi < 0)) {
        return mb_i128_add(q, mb_i128_from_i64(1));
    }
    return q;
}

static inline bool mb_next_multiple_checked_i128(MbI128 a, MbI128 b, MbI128 *out) {
    MbI128 rem;
    /* Avoid rejecting MIN % -1, whose rounded result is MIN. */
    if (b.hi == -1 && b.lo == UINT64_MAX) { *out = a; return true; }
    if (!mb_i128_checked_rem(a, b, &rem)) { return false; }
    if (rem.lo == 0u && rem.hi == 0) { *out = a; return true; }
    if ((rem.hi < 0) != (b.hi < 0)) { *out = mb_i128_sub(a, rem); return true; }
    return mb_i128_checked_add(a, mb_i128_sub(b, rem), out);
}

static inline MbI128 mb_i128_next_multiple_of(MbI128 a, MbI128 b) {
    MbI128 out = { 0u, 0 };
    mblaze_assert(mb_next_multiple_checked_i128(a, b, &out), "i128 next_multiple_of zero divisor or overflow");
    return out;
}

static inline MbI128 mb_i128_div(MbI128 a, MbI128 b) {
    MbI128 q = { 0u, 0 };
    mblaze_assert(mb_i128_checked_div(a, b, &q), "i128 division by zero or overflow");
    return q;
}

static inline MbI128 mb_i128_rem(MbI128 a, MbI128 b) {
    MbI128 r = { 0u, 0 };
    mblaze_assert(mb_i128_checked_rem(a, b, &r), "i128 remainder by zero or overflow");
    return r;
}

static inline MbU128 mb_wrapping_rem_u128(MbU128 a, MbU128 b) {
    return mb_u128_rem(a, b);
}

static inline MbI128 mb_wrapping_rem_i128(MbI128 a, MbI128 b) {
    MbU128 r = mb_u128_rem(mb_i128_unsigned_abs(a), mb_i128_unsigned_abs(b));
    if (a.hi < 0) { r = mb_u128_sub(mb_u128_from_u64(0u), r); }
    return mb_i128_from_u128(r);
}

static inline MbI128 mb_i128_saturating_add(MbI128 a, MbI128 b) {
    MbI128 r;
    if (mb_i128_checked_add(a, b, &r)) { return r; }
    return a.hi < 0 ? mb_i128_min() : mb_i128_max();
}

static inline MbI128 mb_i128_saturating_sub(MbI128 a, MbI128 b) {
    MbI128 r;
    if (mb_i128_checked_sub(a, b, &r)) { return r; }
    return a.hi < 0 ? mb_i128_min() : mb_i128_max();
}

static inline MbI128 mb_i128_saturating_mul(MbI128 a, MbI128 b) {
    MbI128 r;
    if (mb_i128_checked_mul(a, b, &r)) { return r; }
    return (a.hi < 0) != (b.hi < 0) ? mb_i128_min() : mb_i128_max();
}

static inline bool mb_i128_checked_neg(MbI128 a, MbI128 *out) {
    if (a.hi == INT64_MIN && a.lo == 0u) { return false; }
    *out = mb_i128_neg(a);
    return true;
}

static inline bool mb_i128_checked_abs(MbI128 a, MbI128 *out) {
    if (a.hi < 0) { return mb_i128_checked_neg(a, out); }
    *out = a;
    return true;
}

static inline MbI128 mb_i128_wrapping_abs(MbI128 a) {
    return a.hi < 0 ? mb_i128_neg(a) : a;
}

static inline MbI128 mb_i128_abs(MbI128 a) {
    return mb_i128_wrapping_abs(a);
}

static inline uint32_t mb_i128_leading_zeros(MbI128 a) {
    return mb_u128_leading_zeros(mb_u128_from_i128(a));
}

static inline uint32_t mb_i128_trailing_zeros(MbI128 a) {
    return mb_u128_trailing_zeros(mb_u128_from_i128(a));
}

static inline uint32_t mb_i128_count_ones(MbI128 a) {
    return mb_u128_count_ones(mb_u128_from_i128(a));
}

/* -------------------------------------------------------------------------
 * core::cmp::Ordering, core::time::Duration, core::fmt::Formatter, core::alloc::Layout
 * ------------------------------------------------------------------------- */

#ifndef MB_DEF_ORDERING
#define MB_DEF_ORDERING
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
#endif /* MB_DEF_ORDERING */

typedef struct MbDuration {
    uint64_t secs;
    uint32_t nanos;
} MbDuration;

static inline MbDuration MbDuration__from_nanos(uint64_t nanos) {
    MbDuration d;
    d.secs = nanos / UINT64_C(1000000000);
    d.nanos = (uint32_t)(nanos % UINT64_C(1000000000));
    return d;
}

static inline MbDuration MbDuration__from_secs(uint64_t secs) {
    MbDuration d;
    d.secs = secs;
    d.nanos = 0u;
    return d;
}

static inline MbDuration MbDuration__new(uint64_t secs, uint32_t nanos) {
    MbDuration d;
    uint64_t carry = nanos / UINT32_C(1000000000);
    if (secs > UINT64_MAX - carry) { mblaze_panic("Duration seconds overflow"); }
    d.secs = secs + carry;
    d.nanos = nanos % UINT32_C(1000000000);
    return d;
}

static inline uint64_t MbDuration__as_secs(MbDuration d) { return d.secs; }
static inline uint32_t MbDuration__subsec_nanos(MbDuration d) { return d.nanos; }

static inline MbU128 MbDuration__as_nanos(MbDuration d) {
    MbU128 base = mb_u128_mul_u64(d.secs, UINT64_C(1000000000));
    return mb_u128_add(base, mb_u128_from_u64((uint64_t)d.nanos));
}

static inline MbDuration MbDuration__saturating_sub(MbDuration a, MbDuration b) {
    MbDuration d;
    if (a.secs < b.secs || (a.secs == b.secs && a.nanos <= b.nanos)) {
        d.secs = 0u;
        d.nanos = 0u;
        return d;
    }
    if (a.nanos >= b.nanos) {
        d.secs = a.secs - b.secs;
        d.nanos = a.nanos - b.nanos;
    } else {
        d.secs = (a.secs - b.secs) - 1u;
        d.nanos = (a.nanos + UINT32_C(1000000000)) - b.nanos;
    }
    return d;
}

static inline int MbDuration__cmp(MbDuration a, MbDuration b) {
    if (a.secs < b.secs) { return -1; }
    if (a.secs > b.secs) { return 1; }
    if (a.nanos < b.nanos) { return -1; }
    if (a.nanos > b.nanos) { return 1; }
    return 0;
}

typedef struct MbEscapeDebug {
    uint32_t buf[12];
    size_t pos;
    size_t len;
} MbEscapeDebug;

static inline MbEscapeDebug mb_char_escape_unicode(uint32_t c) {
    static const char HEX[17] = "0123456789abcdef";
    MbEscapeDebug e = {{'\\', 'u', '{'}, 0u, 3u};
    unsigned shift = 0u;
    /* At most eight hex digits plus the four delimiters fit buf[12]. */
    while (shift < 28u && (c >> (shift + 4u)) != 0u) { shift += 4u; }
    for (;;) {
        e.buf[e.len++] = (uint32_t)(unsigned char)HEX[(c >> shift) & 0xFu];
        if (shift == 0u) { break; }
        shift -= 4u;
    }
    e.buf[e.len++] = (uint32_t)'}';
    return e;
}

static inline MbEscapeDebug mb_char_escape_default(uint32_t c) {
    MbEscapeDebug e = {0};
    if (c == (uint32_t)'\t') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'t'; e.len = 2u; }
    else if (c == (uint32_t)'\r') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'r'; e.len = 2u; }
    else if (c == (uint32_t)'\n') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'n'; e.len = 2u; }
    else if (c == (uint32_t)'\\') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'\\'; e.len = 2u; }
    else if (c == (uint32_t)'\'') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'\''; e.len = 2u; }
    else if (c == (uint32_t)'"') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'"'; e.len = 2u; }
    else if (c >= 0x20u && c <= 0x7Eu) { e.buf[0] = c; e.len = 1u; }
    else { return mb_char_escape_unicode(c); }
    return e;
}

static inline MbEscapeDebug mb_char_escape_debug_at(uint32_t c, bool first) {
    if (c == 0u) { return (MbEscapeDebug){{'\\', '0'}, 0u, 2u}; }
    if (c > 0x9Fu) {
        unsigned kind = mb_char_debug_kind(c);
        if (kind == 1u || (first && kind == 2u)) { return mb_char_escape_unicode(c); }
        return (MbEscapeDebug){{c}, 0u, 1u};
    }
    return mb_char_escape_default(c);
}

static inline MbEscapeDebug mb_char_escape_debug(uint32_t c) {
    return mb_char_escape_debug_at(c, true);
}

static inline bool mb_escape_debug_next(MbEscapeDebug *e, uint32_t *out) {
    if (e->pos >= e->len) { return false; }
    *out = e->buf[e->pos];
    e->pos += 1u;
    return true;
}

typedef struct MbFmtFormatter {
    FILE *out;
    size_t written;
    struct MbString *string;
    bool alternate;
} MbFmtFormatter;

typedef struct MbLocation {
    const char *file;
    size_t file_len;
    uint32_t line;
    uint32_t column;
} MbLocation;

static inline MbLocation MbLocation__new(const char *file, size_t file_len, uint32_t line, uint32_t col) {
    MbLocation l;
    l.file = file;
    l.file_len = file_len;
    l.line = line;
    l.column = col;
    return l;
}

static inline uint32_t MbLocation__line(const MbLocation *self) {
    return (self != NULL) ? self->line : 0u;
}

static inline uint32_t MbLocation__column(const MbLocation *self) {
    return (self != NULL) ? self->column : 0u;
}

typedef struct MbGlobal { uint8_t _zst; } MbGlobal;
typedef struct AllocError { uint8_t _zst; } AllocError;
typedef struct MbInfallible { uint8_t _zst; } MbInfallible;
typedef struct MbFmtError { uint8_t _zst; } MbFmtError;
typedef struct MbFmtPiece {
    const char *ptr;
    size_t len;
} MbFmtPiece;
typedef struct MbFmtArguments {
    MbFmtPiece literal;
    const MbFmtPiece *pieces;
    size_t piece_count;
    size_t estimated_capacity;
} MbFmtArguments;
typedef struct MbRangeFull { uint8_t _zst; } MbRangeFull;
typedef struct MbTryFromIntError { uint8_t _zst; } MbTryFromIntError;
typedef struct MbParseIntError { uint8_t _invalid_integer; } MbParseIntError;
typedef struct MbParseBoolError { uint8_t _zst; } MbParseBoolError;
typedef struct MbParseFloatError { uint8_t _zst; } MbParseFloatError;
typedef struct MbAddrParseError { uint8_t _zst; } MbAddrParseError;
typedef struct MbTryReserveError { uint8_t _allocation_failed; } MbTryReserveError;
typedef struct MbTryFromSliceError { uint8_t _zst; } MbTryFromSliceError;
typedef struct MbTypeId { uint64_t hash; } MbTypeId;
static inline MbTypeId MbTypeId__from_hash(uint64_t h) { MbTypeId t; t.hash = h; return t; }
typedef struct MbStrSlice {
    const char *ptr;
    size_t len;
} MbStrSlice;

typedef struct MbTypeInfoField {
    size_t offset;
    MbTypeId type_id;
    MbStrSlice name;
} MbTypeInfoField;

typedef struct MbReflectVariant {
    size_t field_count;
    const MbTypeInfoField *fields;
} MbReflectVariant;

typedef struct MbReflectDesc {
    MbTypeId id;
    size_t variant_count;
    size_t field_list_count;
    const MbReflectVariant *field_lists;
} MbReflectDesc;

static inline const MbReflectDesc *mb_reflect_lookup(const MbReflectDesc *types, size_t count, MbTypeId id) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (types[i].id.hash == id.hash) { return &types[i]; }
    }
    mblaze_panic("unknown reflected type ID");
    return NULL;
}

static inline size_t mb_reflect_variants(const MbReflectDesc *type) {
    return type->variant_count;
}

static inline size_t mb_reflect_fields(const MbReflectDesc *type, size_t v) {
    return v < type->field_list_count ? type->field_lists[v].field_count : 0u;
}

static inline MbTypeInfoField mb_reflect_field(const MbReflectDesc *type, size_t v, size_t f) {
    if (f >= mb_reflect_fields(type, v)) {
        mblaze_panic("reflected field index out of bounds");
    }
    return type->field_lists[v].fields[f];
}

typedef struct MbCStr { const char *ptr; size_t len; } MbCStr;
static inline const char *MbCStr__as_ptr(MbCStr s) { return s.ptr; }
typedef struct MbSimdMask { uint64_t bits; uint64_t active; } MbSimdMask;
static inline uint64_t MbSimdMask__to_bitmask(MbSimdMask m) { return m.bits; }

static inline MbSimdMask MbSimdMask__empty(size_t lanes) {
    if (lanes > 64u) { mblaze_panic("SIMD mask exceeds 64 lanes"); }
    MbSimdMask mask = { UINT64_C(0), lanes == 0u ? UINT64_C(0) : UINT64_MAX >> (64u - lanes) };
    return mask;
}

static inline MbSimdMask MbSimdMask__from_bitmask(uint64_t bits) {
    MbSimdMask mask = { bits, UINT64_MAX };
    return mask;
}

static inline MbSimdMask MbSimdMask__splat(bool value) {
    return MbSimdMask__from_bitmask(value ? UINT64_MAX : UINT64_C(0));
}

static inline bool MbSimdMask__any(MbSimdMask mask) { return mask.bits != 0u; }
static inline bool MbSimdMask__all(MbSimdMask mask) { return mask.bits == mask.active; }

static inline size_t MbSimdMask__first_set_or_max(MbSimdMask mask) {
    return MbSimdMask__any(mask) ? (size_t)mb_ctz_u64(mask.bits) : SIZE_MAX;
}

static inline bool MbSimdMask__has_first_set(MbSimdMask mask) { return MbSimdMask__any(mask); }

static inline bool MbSimdMask__first_set(MbSimdMask mask, size_t *out) {
    size_t index = MbSimdMask__first_set_or_max(mask);
    if (index == SIZE_MAX) { return false; }
    *out = index;
    return true;
}

static inline bool MbSimdMask__test(MbSimdMask mask, size_t lane) {
    if (lane >= 64u || ((mask.active >> lane) & UINT64_C(1)) == 0u) {
        mblaze_panic_bounds(lane, (size_t)mb_popcnt_u64(mask.active));
        return false;
    }
    return ((mask.bits >> lane) & UINT64_C(1)) != 0u;
}

static inline void MbSimdMask__set(MbSimdMask *mask, size_t lane, bool value) {
    uint64_t bit;
    if (lane >= 64u || ((mask->active >> lane) & UINT64_C(1)) == 0u) {
        mblaze_panic_bounds(lane, (size_t)mb_popcnt_u64(mask->active));
        return;
    }
    bit = UINT64_C(1) << lane;
    mask->bits = value ? mask->bits | bit : mask->bits & ~bit;
}

static inline MbSimdMask MbSimdMask__and(MbSimdMask a, MbSimdMask b) {
    a.bits &= b.bits;
    return a;
}
static inline MbSimdMask MbSimdMask__or(MbSimdMask a, MbSimdMask b) {
    a.bits |= b.bits;
    return a;
}
static inline MbSimdMask MbSimdMask__xor(MbSimdMask a, MbSimdMask b) {
    a.bits ^= b.bits;
    return a;
}
static inline MbSimdMask MbSimdMask__not(MbSimdMask mask) {
    mask.bits ^= mask.active;
    return mask;
}
static inline bool MbSimdMask__eq(MbSimdMask a, MbSimdMask b) { return a.bits == b.bits; }
static inline bool MbSimdMask__ne(MbSimdMask a, MbSimdMask b) { return a.bits != b.bits; }

static inline void MbSimdMask__select(
    MbSimdMask mask, void *out, const void *yes, const void *no, size_t width, size_t lanes
) {
    size_t i;
    if (lanes > 64u || (lanes != 0u && width > SIZE_MAX / lanes)) {
        mblaze_panic("SIMD selection size overflow");
    }
    if (width == 0u) { return; }
    for (i = 0u; i < lanes; ++i) {
        const unsigned char *src = MbSimdMask__test(mask, i) ? yes : no;
        memmove((unsigned char *)out + i * width, src + i * width, width);
    }
}

static inline void mb_ptr_write_bytes(void *ptr, uint8_t value, size_t count, size_t width) {
    if (count != 0u && width != 0u) {
        if (count > SIZE_MAX / width) { mblaze_panic("write_bytes size overflow"); }
        memset(ptr, (int)value, count * width);
    }
}

typedef struct MbString {
    char *ptr;
    size_t len;
    size_t cap; /* malloc storage, excluding the trailing NUL */
} MbString;

static inline void MbString__append(MbString *self, const char *ptr, size_t len) {
    size_t needed;
    if (len == 0u) { return; }
    if (self->len >= (size_t)PTRDIFF_MAX || len >= (size_t)PTRDIFF_MAX - self->len) {
        mblaze_panic("String capacity overflow");
    }
    needed = self->len + len;
    if (needed > self->cap) {
        size_t cap = self->cap <= (size_t)PTRDIFF_MAX / 2u ? self->cap * 2u : needed;
        char *data;
        if (cap < needed) { cap = needed; }
        /* The appended slice may borrow the old buffer. Keep it alive
         * through both copies without ordering unrelated pointers. */
        data = (char *)malloc(cap + 1u);
        if (data == NULL) { mblaze_panic("String allocation failed"); }
        if (self->len != 0u) { memcpy(data, self->ptr, self->len); }
        memcpy(data + self->len, ptr, len);
        free(self->ptr);
        self->ptr = data;
        self->cap = cap;
    } else {
        memmove(self->ptr + self->len, ptr, len);
    }
    self->ptr[needed] = '\0';
    self->len = needed;
}

typedef struct MbUtf8Chunks {
    const uint8_t *ptr;
    size_t len;
} MbUtf8Chunks;

static inline bool mb_fmt_write_cstr(MbFmtFormatter *f, const char *s, size_t len) {
    if (f != NULL && f->string != NULL) {
        MbString__append(f->string, s, len);
        f->written = f->string->len;
        return true;
    }
    if (f != NULL && len > SIZE_MAX - f->written) { return false; }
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

typedef uint8_t MbLayoutError;

static inline MbLayout MbLayout__from_size_align_unchecked(size_t size, size_t align) {
    MbLayout l;
    l.size = size;
    l.align = align;
    return l;
}

static inline bool MbLayout__from_size_align(size_t size, size_t align, MbLayout *out) {
    if (align == 0u || (align & (align - 1u)) != 0u ||
        align - 1u > (size_t)PTRDIFF_MAX ||
        size > (size_t)PTRDIFF_MAX - (align - 1u)) {
        return false;
    }
    *out = MbLayout__from_size_align_unchecked(size, align);
    return true;
}

static inline size_t MbLayout__size(MbLayout self) {
    return self.size;
}

static inline size_t MbLayout__align(MbLayout self) {
    return self.align;
}

static inline bool MbLayout__align_to(MbLayout self, size_t align, MbLayout *out) {
    if (align == 0u || (align & (align - 1u)) != 0u) {
        return false;
    }
    if (align < self.align) {
        align = self.align;
    }
    return MbLayout__from_size_align(self.size, align, out);
}

static inline MbLayout MbLayout__pad_to_align(MbLayout self) {
    size_t mask = (self.align > 0u) ? (self.align - 1u) : 0u;
    MbLayout out;
    out.size = (self.size + mask) & ~mask;
    out.align = self.align;
    return out;
}

#ifdef __cplusplus
extern "C" {
#endif
uint8_t *mb_global_allocate(MbLayout layout, bool zero);
void mb_global_deallocate(uint8_t *ptr, MbLayout layout);
uint8_t *mb_global_resize(uint8_t *ptr, MbLayout old_layout, MbLayout new_layout, bool zero_tail);
#ifdef __cplusplus
}
#endif

/* Preserve the original orderless function-pointer signatures when core
 * is included first, using the same atomic implementation in both orders. */
#ifndef MBLAZE_ATOMICS_H
#define MB_ATOMIC_CORE_LEGACY_METHODS
#include "mblaze_atomics.h"
#endif

/* -------------------------------------------------------------------------
 * Strict-aliasing & alignment safe unaligned loads/stores (via memcpy)
 * ------------------------------------------------------------------------- */

#ifndef MB_DEF_UNALIGNED_MEM
#define MB_DEF_UNALIGNED_MEM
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

static inline void mb_write_unaligned_i32(void *p, int32_t v) {
    memcpy(p, &v, sizeof(v));
}

static inline void mb_write_unaligned_i64(void *p, int64_t v) {
    memcpy(p, &v, sizeof(v));
}
#endif /* MB_DEF_UNALIGNED_MEM */

static inline uint16_t mb_from_le_bytes_u16(const uint8_t b[2]) {
    return (uint16_t)(((uint16_t)b[0]) | ((uint16_t)b[1] << 8u));
}

static inline uint16_t mb_from_be_bytes_u16(const uint8_t b[2]) {
    return (uint16_t)(((uint16_t)b[0] << 8u) | ((uint16_t)b[1]));
}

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

static inline uint32_t mb_from_be_bytes_u32(const uint8_t b[4]) {
    return ((uint32_t)b[0] << 24u) |
           ((uint32_t)b[1] << 16u) |
           ((uint32_t)b[2] << 8u) |
           ((uint32_t)b[3]);
}

static inline uint64_t mb_from_be_bytes_u64(const uint8_t b[8]) {
    return ((uint64_t)b[0] << 56u) |
           ((uint64_t)b[1] << 48u) |
           ((uint64_t)b[2] << 40u) |
           ((uint64_t)b[3] << 32u) |
           ((uint64_t)b[4] << 24u) |
           ((uint64_t)b[5] << 16u) |
           ((uint64_t)b[6] << 8u) |
           ((uint64_t)b[7]);
}

static inline void mb_u128_to_le_bytes(MbU128 a, uint8_t out[16]) {
    uint32_t i;
    for (i = 0u; i < 8u; ++i) {
        out[i] = (uint8_t)(a.lo >> (i * 8u));
        out[8u + i] = (uint8_t)(a.hi >> (i * 8u));
    }
}

static inline MbU128 mb_u128_from_le_bytes(const uint8_t b[16]) {
    MbU128 r = { mb_from_le_bytes_u64(b), mb_from_le_bytes_u64(b + 8u) };
    return r;
}

static inline void mb_u128_to_be_bytes(MbU128 a, uint8_t out[16]) {
    uint32_t i;
    for (i = 0u; i < 8u; ++i) {
        out[7u - i] = (uint8_t)(a.hi >> (i * 8u));
        out[15u - i] = (uint8_t)(a.lo >> (i * 8u));
    }
}

static inline MbU128 mb_u128_from_be_bytes(const uint8_t b[16]) {
    MbU128 r = { mb_from_be_bytes_u64(b + 8u), mb_from_be_bytes_u64(b) };
    return r;
}

static inline MbU128 mb_u128_swap_bytes(MbU128 a) {
    uint8_t bytes[16];
    mb_u128_to_le_bytes(a, bytes);
    return mb_u128_from_be_bytes(bytes);
}

static inline void mb_i128_to_le_bytes(MbI128 a, uint8_t out[16]) {
    mb_u128_to_le_bytes(mb_u128_from_i128(a), out);
}

static inline MbI128 mb_i128_from_le_bytes(const uint8_t b[16]) {
    return mb_i128_from_u128(mb_u128_from_le_bytes(b));
}

static inline void mb_i128_to_be_bytes(MbI128 a, uint8_t out[16]) {
    mb_u128_to_be_bytes(mb_u128_from_i128(a), out);
}

static inline MbI128 mb_i128_from_be_bytes(const uint8_t b[16]) {
    return mb_i128_from_u128(mb_u128_from_be_bytes(b));
}

/* -------------------------------------------------------------------------
 * Portable ISO C99 integer intrinsics (power-of-two, rotate, saturating, wrapping)
 * ------------------------------------------------------------------------- */

#ifndef MB_DEF_IS_POW2
#define MB_DEF_IS_POW2
static inline bool mb_is_pow2_u8(uint8_t x) { return x != 0u && ((uint8_t)(x & (uint8_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u16(uint16_t x) { return x != 0u && ((uint16_t)(x & (uint16_t)(x - 1u))) == 0u; }
static inline bool mb_is_pow2_u32(uint32_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_u64(uint64_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
static inline bool mb_is_pow2_usize(size_t x) { return x != 0u && (x & (x - 1u)) == 0u; }
#endif /* MB_DEF_IS_POW2 */

#ifndef MB_DEF_ROTATE
#define MB_DEF_ROTATE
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
#endif /* MB_DEF_ROTATE */

#ifndef MB_DEF_SAT_INT
#define MB_DEF_SAT_INT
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
#endif /* MB_DEF_SAT_INT */

#ifndef MB_DEF_WRAP_NEG_U64
#define MB_DEF_WRAP_NEG_U64
static inline uint32_t mb_wrap_neg_u32(uint32_t x) { return (uint32_t)(0u - x); }
static inline uint64_t mb_wrap_neg_u64(uint64_t x) { return (uint64_t)(UINT64_C(0) - x); }
static inline size_t mb_wrap_neg_usize(size_t x) { return (size_t)((size_t)0u - x); }
static inline uint8_t mb_wrap_neg_u8(uint8_t x) { return (uint8_t)(0u - (unsigned int)x); }
static inline uint16_t mb_wrap_neg_u16(uint16_t x) { return (uint16_t)(0u - (unsigned int)x); }
#endif /* MB_DEF_WRAP_NEG_U64 */

/* -------------------------------------------------------------------------
 * UTF-8 `Chars<'a>` iterator & `char` / `str` ASCII helpers (pure ISO C99)
 * ------------------------------------------------------------------------- */

typedef struct MbChars {
    const char *ptr;
    size_t len;
} MbChars;

typedef struct MbRevChars {
    const char *ptr;
    size_t len;
} MbRevChars;

static inline bool mb_rev_chars_next(MbRevChars *c, uint32_t *out_cp) {
    size_t end;
    size_t start;
    unsigned char b0;
    if (c->len == 0u) {
        return false;
    }
    end = c->len;
    start = end - 1u;
    while (start > 0u && (((unsigned char)c->ptr[start] & 0xC0u) == 0x80u)) {
        start -= 1u;
    }
    b0 = (unsigned char)c->ptr[start];
    if ((b0 & 0x80u) == 0u) {
        *out_cp = (uint32_t)b0;
    } else if ((b0 & 0xE0u) == 0xC0u && (end - start) >= 2u) {
        *out_cp = (((uint32_t)(b0 & 0x1Fu)) << 6u) | ((uint32_t)((unsigned char)c->ptr[start + 1u] & 0x3Fu));
    } else if ((b0 & 0xF0u) == 0xE0u && (end - start) >= 3u) {
        *out_cp = (((uint32_t)(b0 & 0x0Fu)) << 12u) |
                  (((uint32_t)((unsigned char)c->ptr[start + 1u] & 0x3Fu)) << 6u) |
                  ((uint32_t)((unsigned char)c->ptr[start + 2u] & 0x3Fu));
    } else if ((b0 & 0xF8u) == 0xF0u && (end - start) >= 4u) {
        *out_cp = (((uint32_t)(b0 & 0x07u)) << 18u) |
                  (((uint32_t)((unsigned char)c->ptr[start + 1u] & 0x3Fu)) << 12u) |
                  (((uint32_t)((unsigned char)c->ptr[start + 2u] & 0x3Fu)) << 6u) |
                  ((uint32_t)((unsigned char)c->ptr[start + 3u] & 0x3Fu));
    } else {
        *out_cp = 0xFFFDu;
    }
    c->len = start;
    return true;
}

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

typedef struct MbStrEscapeDebug {
    MbChars chars;
    MbEscapeDebug escape;
} MbStrEscapeDebug;

static inline MbStrEscapeDebug mb_str_escape_debug(const char *ptr, size_t len) {
    MbStrEscapeDebug iter = { { ptr, len }, { { 0u }, 0u, 0u } };
    return iter;
}

static inline bool mb_str_escape_debug_next(MbStrEscapeDebug *iter, uint32_t *out) {
    uint32_t scalar;
    if (mb_escape_debug_next(&iter->escape, out)) { return true; }
    if (!mb_chars_next(&iter->chars, &scalar)) { return false; }
    iter->escape = mb_char_escape_debug_at(scalar, iter->escape.len == 0u);
    return mb_escape_debug_next(&iter->escape, out);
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

static inline bool mb_char_matches(uint32_t ch, bool (*predicate)(uint32_t),
                                   const uint32_t *chars, size_t count) {
    if (predicate != NULL) { return predicate(ch); }
    for (size_t i = 0u; i < count; i += 1u) {
        if (chars[i] == ch) { return true; }
    }
    return false;
}

static inline MbChars mb_chars_trim_matches(MbChars text, bool (*predicate)(uint32_t),
                                            const uint32_t *chars, size_t count,
                                            bool front, bool back) {
    uint32_t ch;
    if (front) {
        MbChars next = text;
        while (mb_chars_next(&next, &ch) && mb_char_matches(ch, predicate, chars, count)) {
            text = next;
        }
    }
    if (back) {
        MbChars next = text;
        while (mb_chars_next_back(&next, &ch) && mb_char_matches(ch, predicate, chars, count)) {
            text = next;
        }
    }
    return text;
}

static inline bool mb_rev_chars_next_back(MbRevChars *c, uint32_t *out_cp) {
    MbChars front = { c->ptr, c->len };
    bool found = mb_chars_next(&front, out_cp);
    c->ptr = front.ptr;
    c->len = front.len;
    return found;
}

static inline size_t mb_range_width(uintmax_t start, uintmax_t end, bool inclusive) {
    uintmax_t width = end - start;
    if (width >= SIZE_MAX) { return SIZE_MAX; }
    return (size_t)width + (size_t)inclusive;
}

static inline size_t mb_iter_min(size_t a, size_t b) {
    return a < b ? a : b;
}

static inline size_t mb_iter_sub(size_t a, size_t b) {
    return a > b ? a - b : 0u;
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

static inline bool mb_char_indices_next_back(MbCharIndices *ci, size_t *out_idx, uint32_t *out_cp) {
    MbChars remaining;
    if (ci->pos >= ci->len) { return false; }
    remaining.ptr = ci->ptr + ci->pos;
    remaining.len = ci->len - ci->pos;
    if (!mb_chars_next_back(&remaining, out_cp)) { return false; }
    ci->len = ci->pos + remaining.len;
    *out_idx = ci->len;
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
static inline bool mb_char_is_alphabetic(uint32_t c) {
    return c < 0x80u ? mb_char_is_ascii_alphabetic(c) : (mb_char_unicode_properties(c) & 1u) != 0u;
}
static inline bool mb_char_is_alphanumeric(uint32_t c) {
    return c < 0x80u ? mb_char_is_ascii_alphanumeric(c) : (mb_char_unicode_properties(c) & 3u) != 0u;
}
static inline bool mb_char_is_cased(uint32_t c) {
    return (mb_char_unicode_properties(c) & 4u) != 0u;
}
static inline bool mb_char_is_case_ignorable(uint32_t c) {
    return (mb_char_unicode_properties(c) & 8u) != 0u;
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
static inline bool mb_char_is_whitespace(uint32_t c) {
    /* Unicode White_Space, matching Rust char::is_whitespace. */
    return (c >= 0x09u && c <= 0x0Du) || c == 0x20u || c == 0x85u ||
           c == 0xA0u || c == 0x1680u || (c >= 0x2000u && c <= 0x200Au) ||
           (c >= 0x2028u && c <= 0x2029u) || c == 0x202Fu ||
           c == 0x205Fu || c == 0x3000u;
}
static inline bool mb_char_is_control(uint32_t c) {
    /* Unicode Cc, matching Rust char::is_control. */
    return c <= 0x1Fu || (c >= 0x7Fu && c <= 0x9Fu);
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
    if (i < l->len && line_len > 0u && l->ptr[line_len - 1u] == '\r') {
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

typedef struct MbStrSplitIter {
    const char *ptr;
    size_t len;
    uint8_t delim;
    bool rev;
    bool inclusive;
    bool finished;
} MbStrSplitIter;

static inline MbStrSplitIter mb_str_split_iter(const char *ptr, size_t len, uint8_t delim, bool rev) {
    MbStrSplitIter s;
    s.ptr = ptr;
    s.len = len;
    s.delim = delim;
    s.rev = rev;
    s.inclusive = false;
    s.finished = false;
    return s;
}

static inline MbStrSplitIter mb_str_split_inclusive_iter(const char *ptr, size_t len, uint8_t delim) {
    MbStrSplitIter s;
    s.ptr = ptr;
    s.len = len;
    s.delim = delim;
    s.rev = false;
    s.inclusive = true;
    s.finished = (len == 0u);
    return s;
}

static inline bool mb_str_split_iter_next(MbStrSplitIter *s, const char **out_ptr, size_t *out_len) {
    size_t i;
    if (s->finished) {
        return false;
    }
    if (!s->rev) {
        for (i = 0u; i < s->len; i += 1u) {
            if ((uint8_t)s->ptr[i] == s->delim) {
                *out_ptr = s->ptr;
                *out_len = s->inclusive ? (i + 1u) : i;
                s->ptr += i + 1u;
                s->len -= i + 1u;
                if (s->inclusive && s->len == 0u) {
                    s->finished = true;
                }
                return true;
            }
        }
        *out_ptr = s->ptr;
        *out_len = s->len;
        s->finished = true;
        return true;
    } else {
        i = s->len;
        while (i > 0u) {
            i -= 1u;
            if ((uint8_t)s->ptr[i] == s->delim) {
                *out_ptr = s->ptr + i + 1u;
                *out_len = s->len - i - 1u;
                s->len = i;
                return true;
            }
        }
        *out_ptr = s->ptr;
        *out_len = s->len;
        s->finished = true;
        return true;
    }
}

static inline bool mb_bytes_eq_ignore_ascii_case(const uint8_t *a, size_t a_len,
                                                 const uint8_t *b, size_t b_len) {
    size_t i;
    if (a_len != b_len) { return false; }
    for (i = 0u; i < a_len; i += 1u) {
        uint8_t ca = a[i];
        uint8_t cb = b[i];
        if (ca >= (uint8_t)'A' && ca <= (uint8_t)'Z') { ca = (uint8_t)(ca + 32u); }
        if (cb >= (uint8_t)'A' && cb <= (uint8_t)'Z') { cb = (uint8_t)(cb + 32u); }
        if (ca != cb) { return false; }
    }
    return true;
}


#ifndef MB_DEF_FLOAT_CORE
#define MB_DEF_FLOAT_CORE
#define MB_DEF_FLOAT_VALUE(F, T, U, SIGN, INF)                                \
    static inline U mb_##F##_to_bits(T x) {                                    \
        U bits;                                                              \
        memcpy(&bits, &x, sizeof(bits));                                       \
        return bits;                                                         \
    }                                                                         \
    static inline T mb_##F##_from_bits(U bits) {                               \
        T x;                                                                  \
        memcpy(&x, &bits, sizeof(x));                                          \
        return x;                                                            \
    }                                                                         \
    static inline T mb_##F##_abs(T x) {                                       \
        return mb_##F##_from_bits(mb_##F##_to_bits(x) & ~(SIGN));               \
    }                                                                         \
    static inline T mb_##F##_min(T a, T b) {                                   \
        U a_bits = mb_##F##_to_bits(a), b_bits = mb_##F##_to_bits(b);            \
        U a_mag = a_bits & ~(SIGN), b_mag = b_bits & ~(SIGN);                  \
        if (a_mag > (INF)) { return b; }                                      \
        if (b_mag > (INF)) { return a; }                                      \
        if ((a_mag | b_mag) == 0u) { return mb_##F##_from_bits(a_bits | b_bits); } \
        return a < b ? a : b;                                                 \
    }                                                                         \
    static inline T mb_##F##_max(T a, T b) {                                   \
        U a_bits = mb_##F##_to_bits(a), b_bits = mb_##F##_to_bits(b);            \
        U a_mag = a_bits & ~(SIGN), b_mag = b_bits & ~(SIGN);                  \
        if (a_mag > (INF)) { return b; }                                      \
        if (b_mag > (INF)) { return a; }                                      \
        if ((a_mag | b_mag) == 0u) { return mb_##F##_from_bits(a_bits & b_bits); } \
        return a > b ? a : b;                                                 \
    }

MB_DEF_FLOAT_VALUE(f32, float, uint32_t, UINT32_C(0x80000000), UINT32_C(0x7f800000))
MB_DEF_FLOAT_VALUE(f64, double, uint64_t, UINT64_C(0x8000000000000000), UINT64_C(0x7ff0000000000000))
#undef MB_DEF_FLOAT_VALUE
#endif /* MB_DEF_FLOAT_CORE */

/* Keep all 128 literal bytes accepted by blaze-consteval on the stack.
 * Parse directly at the destination precision to avoid double rounding. */
#define MB_DEF_PARSE_FLOAT(N, T, PARSE)                                      \
    static inline bool mb_str_parse_##N(const char *ptr, size_t len, T *out) { \
        char local[128u + 1u];                                              \
        char *buf = local;                                                  \
        char *end = NULL;                                                   \
        if (len == 0u || len >= (size_t)PTRDIFF_MAX) { return false; }        \
        /* C also accepts whitespace, hex floats and NaN payloads. */        \
        size_t i = (ptr[0] == '+' || ptr[0] == '-') ? 1u : 0u;              \
        if (i == len || !((ptr[i] >= '0' && ptr[i] <= '9') ||                \
                          ptr[i] == '.' || ptr[i] == 'n' || ptr[i] == 'N' || \
                          ptr[i] == 'i' || ptr[i] == 'I')) { return false; }  \
        if (ptr[len - 1u] == ')' || (len - i >= 2u && ptr[i] == '0' &&      \
            (ptr[i + 1u] == 'x' || ptr[i + 1u] == 'X'))) { return false; }   \
        if (len >= sizeof(local)) {                                         \
            buf = (char *)malloc(len + 1u);                                 \
            if (buf == NULL) { mblaze_panic("float parse allocation failed"); } \
        }                                                                   \
        memcpy(buf, ptr, len);                                              \
        buf[len] = '\0';                                                    \
        T value = PARSE(buf, &end);                                         \
        bool valid = end == buf + len;                                      \
        if (buf != local) { free(buf); }                                    \
        if (valid) { *out = value; }                                        \
        return valid;                                                       \
    }
MB_DEF_PARSE_FLOAT(f64, double, strtod)
MB_DEF_PARSE_FLOAT(f32, float, strtof)
#undef MB_DEF_PARSE_FLOAT

static inline double mb_f64_floor(double a) {
    if (a == 0.0 || a != a || a >= 4503599627370496.0 || a <= -4503599627370496.0) { return a; }
    int64_t i = (int64_t)a;
    double d = (double)i;
    return (a < d) ? (d - 1.0) : d;
}
static inline double mb_f64_round(double a) {
    double mag = mb_f64_abs(a);
    double whole = mb_f64_floor(mag);
    if (a == 0.0 || mag == whole || a != a) { return a; }
    if (mag - whole >= 0.5) { whole += 1.0; }
    return a < 0.0 ? -whole : whole;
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

/* -------------------------------------------------------------------------
 * Canonical slice & str fat pointers (strict ISO C99)
 * ------------------------------------------------------------------------- */

typedef struct MbSlice {
    const uint8_t *ptr;
    size_t len;
} MbSlice;

typedef struct MbSliceMut {
    uint8_t *ptr;
    size_t len;
} MbSliceMut;

typedef struct MbStr {
    const uint8_t *ptr;
    size_t len;
} MbStr;

typedef struct MbStrSplit {
    MbStr left;
    MbStr right;
} MbStrSplit;

static inline MbSlice mb_slice_from_raw(const uint8_t *ptr, size_t len) {
    MbSlice s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static inline MbSlice mb_slice_empty(void) {
    MbSlice s;
    s.ptr = NULL;
    s.len = 0u;
    return s;
}

static inline MbSliceMut mb_slice_mut_from_raw(uint8_t *ptr, size_t len) {
    MbSliceMut s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static inline MbSliceMut mb_slice_mut_empty(void) {
    MbSliceMut s;
    s.ptr = NULL;
    s.len = 0u;
    return s;
}

static inline MbSlice mb_slice_mut_as_const(MbSliceMut s) {
    MbSlice out;
    out.ptr = s.ptr;
    out.len = s.len;
    return out;
}

static inline bool mb_slice_is_empty(MbSlice s) {
    return s.len == 0u;
}

static inline MbStr mb_str_from_raw(const uint8_t *ptr, size_t len) {
    MbStr s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static inline MbStr mb_str_empty(void) {
    MbStr s;
    s.ptr = NULL;
    s.len = 0u;
    return s;
}

static inline MbStr mb_str_from_cstr(const char *cstr) {
    MbStr s;
    if (cstr == NULL) {
        s.ptr = NULL;
        s.len = 0u;
        return s;
    }
    s.ptr = (const uint8_t *)cstr;
    s.len = strlen(cstr);
    return s;
}

static inline MbSlice mb_str_as_bytes(MbStr s) {
    MbSlice out;
    out.ptr = s.ptr;
    out.len = s.len;
    return out;
}

static inline bool mb_str_is_empty(MbStr s) {
    return s.len == 0u;
}

/* -------------------------------------------------------------------------
 * core::ptr & core::mem safe ISO C99 helpers
 * ------------------------------------------------------------------------- */

static inline void mb_mem_swap(void *a, void *b, size_t size) {
    uint8_t *pa = (uint8_t *)a;
    uint8_t *pb = (uint8_t *)b;
    uint8_t tmp[64];
    if (size == 0u || pa == pb) {
        return;
    }
    if (pa == NULL || pb == NULL) {
        mblaze_panic("mb_mem_swap: null pointer with non-zero size");
    }
    while (size > 0u) {
        size_t chunk = (size < sizeof(tmp)) ? size : sizeof(tmp);
        memcpy(tmp, pa, chunk);
        memcpy(pa, pb, chunk);
        memcpy(pb, tmp, chunk);
        pa += chunk;
        pb += chunk;
        size -= chunk;
    }
}

static inline bool mb_align_up_checked(size_t addr, size_t align, size_t *out) {
    size_t mask;
    if (!mb_is_pow2_usize(align)) {
        return false;
    }
    mask = align - 1u;
    if (addr > SIZE_MAX - mask) {
        return false;
    }
    if (out != NULL) {
        *out = (addr + mask) & ~mask;
    }
    return true;
}

static inline size_t mb_align_up(size_t addr, size_t align) {
    size_t out = 0u;
    if (!mb_is_pow2_usize(align)) {
        mblaze_panic("mb_align_up: align is not a power of two");
    }
    if (!mb_align_up_checked(addr, align, &out)) {
        mblaze_panic("mb_align_up: size_t overflow");
    }
    return out;
}

static inline size_t mb_align_offset(const void *ptr, size_t align) {
    uintptr_t addr;
    size_t rem;
    if (!mb_is_pow2_usize(align)) {
        mblaze_panic("mb_align_offset: align is not a power of two");
    }
    addr = (uintptr_t)ptr;
    rem = (size_t)(addr & (uintptr_t)(align - 1u));
    return (rem == 0u) ? 0u : (align - rem);
}

/* -------------------------------------------------------------------------
 * Strict RFC 3629 UTF-8, char, and MbStr runtime
 * ------------------------------------------------------------------------- */

static inline bool mb_char_is_valid(uint32_t cp) {
    return cp <= 0x10FFFFu && (cp < 0xD800u || cp > 0xDFFFu);
}

static inline bool mb_char_is_ascii_uppercase(uint32_t c) {
    return c >= (uint32_t)'A' && c <= (uint32_t)'Z';
}

static inline bool mb_char_is_ascii_lowercase(uint32_t c) {
    return c >= (uint32_t)'a' && c <= (uint32_t)'z';
}

static inline bool mb_char_is_ascii_graphic(uint32_t c) {
    return c >= 0x21u && c <= 0x7Eu;
}

static inline bool mb_char_is_ascii_punctuation(uint32_t c) {
    return (c >= 0x21u && c <= 0x2Fu) ||
           (c >= 0x3Au && c <= 0x40u) ||
           (c >= 0x5Bu && c <= 0x60u) ||
           (c >= 0x7Bu && c <= 0x7Eu);
}

static inline uint32_t mb_char_to_ascii_lowercase(uint32_t c) {
    return mb_char_is_ascii_uppercase(c) ? (c + 32u) : c;
}

static inline uint32_t mb_char_to_ascii_uppercase(uint32_t c) {
    return mb_char_is_ascii_lowercase(c) ? (c - 32u) : c;
}

static inline size_t mb_char_encode_utf8(uint32_t cp, uint8_t out[4]) {
    if (!mb_char_is_valid(cp) || out == NULL) {
        return 0u;
    }
    if (cp < 0x80u) {
        out[0] = (uint8_t)cp;
        return 1u;
    }
    if (cp < 0x800u) {
        out[0] = (uint8_t)(0xC0u | (cp >> 6u));
        out[1] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 2u;
    }
    if (cp < 0x10000u) {
        out[0] = (uint8_t)(0xE0u | (cp >> 12u));
        out[1] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
        out[2] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 3u;
    }
    out[0] = (uint8_t)(0xF0u | (cp >> 18u));
    out[1] = (uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu));
    out[2] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
    out[3] = (uint8_t)(0x80u | (cp & 0x3Fu));
    return 4u;
}

static inline bool mb_utf8_is_cont(uint8_t b) {
    return (b & 0xC0u) == 0x80u;
}

static inline bool mb_utf8_decode_next(const uint8_t *ptr,
                                       size_t len,
                                       uint32_t *out_cp,
                                       size_t *out_bytes) {
    uint8_t b0;
    if (len == 0u || ptr == NULL) {
        return false;
    }
    b0 = ptr[0];
    if (b0 < 0x80u) {
        if (out_cp != NULL) { *out_cp = (uint32_t)b0; }
        if (out_bytes != NULL) { *out_bytes = 1u; }
        return true;
    }
    if (b0 >= 0xC2u && b0 <= 0xDFu) {
        uint8_t b1;
        if (len < 2u) { return false; }
        b1 = ptr[1];
        if (!mb_utf8_is_cont(b1)) { return false; }
        if (out_cp != NULL) {
            *out_cp = ((uint32_t)(b0 & 0x1Fu) << 6u) | (uint32_t)(b1 & 0x3Fu);
        }
        if (out_bytes != NULL) { *out_bytes = 2u; }
        return true;
    }
    if (b0 >= 0xE0u && b0 <= 0xEFu) {
        uint8_t b1;
        uint8_t b2;
        if (len < 3u) { return false; }
        b1 = ptr[1];
        b2 = ptr[2];
        if (b0 == 0xE0u) {
            if (b1 < 0xA0u || b1 > 0xBFu) { return false; }
        } else if (b0 == 0xEDu) {
            if (b1 < 0x80u || b1 > 0x9Fu) { return false; }
        } else {
            if (!mb_utf8_is_cont(b1)) { return false; }
        }
        if (!mb_utf8_is_cont(b2)) { return false; }
        if (out_cp != NULL) {
            *out_cp = ((uint32_t)(b0 & 0x0Fu) << 12u) |
                      ((uint32_t)(b1 & 0x3Fu) << 6u) |
                      (uint32_t)(b2 & 0x3Fu);
        }
        if (out_bytes != NULL) { *out_bytes = 3u; }
        return true;
    }
    if (b0 >= 0xF0u && b0 <= 0xF4u) {
        uint8_t b1;
        uint8_t b2;
        uint8_t b3;
        if (len < 4u) { return false; }
        b1 = ptr[1];
        b2 = ptr[2];
        b3 = ptr[3];
        if (b0 == 0xF0u) {
            if (b1 < 0x90u || b1 > 0xBFu) { return false; }
        } else if (b0 == 0xF4u) {
            if (b1 < 0x80u || b1 > 0x8Fu) { return false; }
        } else {
            if (!mb_utf8_is_cont(b1)) { return false; }
        }
        if (!mb_utf8_is_cont(b2) || !mb_utf8_is_cont(b3)) { return false; }
        if (out_cp != NULL) {
            *out_cp = ((uint32_t)(b0 & 0x07u) << 18u) |
                      ((uint32_t)(b1 & 0x3Fu) << 12u) |
                      ((uint32_t)(b2 & 0x3Fu) << 6u) |
                      (uint32_t)(b3 & 0x3Fu);
        }
        if (out_bytes != NULL) { *out_bytes = 4u; }
        return true;
    }
    return false;
}

/*
 * Strict RFC 3629 UTF-8 validator with Rust-compatible error reporting:
 *   - Returns true iff ptr[0..len] is valid UTF-8 (len == 0 is always valid, even if ptr == NULL).
 *   - On failure, writes the byte index of the first invalid sequence to *out_valid_up_to,
 *     and *out_error_len = 0 for unexpected EOF (truncated valid prefix) or 1..3 for invalid byte.
 */
static inline bool mb_utf8_validate_ex(const uint8_t *ptr,
                                       size_t len,
                                       size_t *out_valid_up_to,
                                       size_t *out_error_len) {
    size_t i = 0u;
    if (len == 0u) {
        if (out_valid_up_to != NULL) { *out_valid_up_to = 0u; }
        if (out_error_len != NULL) { *out_error_len = 0u; }
        return true;
    }
    if (ptr == NULL) {
        if (out_valid_up_to != NULL) { *out_valid_up_to = 0u; }
        if (out_error_len != NULL) { *out_error_len = 1u; }
        return false;
    }
    while (i < len) {
        uint8_t b0 = ptr[i];
        if (b0 < 0x80u) {
            i += 1u;
            continue;
        }
        if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (len - i < 2u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            if (!mb_utf8_is_cont(ptr[i + 1u])) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 1u; }
                return false;
            }
            i += 2u;
            continue;
        }
        if (b0 >= 0xE0u && b0 <= 0xEFu) {
            uint8_t b1;
            bool b1_ok;
            if (len - i < 2u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            b1 = ptr[i + 1u];
            if (b0 == 0xE0u) {
                b1_ok = (b1 >= 0xA0u && b1 <= 0xBFu);
            } else if (b0 == 0xEDu) {
                b1_ok = (b1 >= 0x80u && b1 <= 0x9Fu);
            } else {
                b1_ok = mb_utf8_is_cont(b1);
            }
            if (!b1_ok) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 1u; }
                return false;
            }
            if (len - i < 3u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            if (!mb_utf8_is_cont(ptr[i + 2u])) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 2u; }
                return false;
            }
            i += 3u;
            continue;
        }
        if (b0 >= 0xF0u && b0 <= 0xF4u) {
            uint8_t b1;
            bool b1_ok;
            if (len - i < 2u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            b1 = ptr[i + 1u];
            if (b0 == 0xF0u) {
                b1_ok = (b1 >= 0x90u && b1 <= 0xBFu);
            } else if (b0 == 0xF4u) {
                b1_ok = (b1 >= 0x80u && b1 <= 0x8Fu);
            } else {
                b1_ok = mb_utf8_is_cont(b1);
            }
            if (!b1_ok) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 1u; }
                return false;
            }
            if (len - i < 3u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            if (!mb_utf8_is_cont(ptr[i + 2u])) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 2u; }
                return false;
            }
            if (len - i < 4u) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 0u; }
                return false;
            }
            if (!mb_utf8_is_cont(ptr[i + 3u])) {
                if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
                if (out_error_len != NULL) { *out_error_len = 3u; }
                return false;
            }
            i += 4u;
            continue;
        }
        if (out_valid_up_to != NULL) { *out_valid_up_to = i; }
        if (out_error_len != NULL) { *out_error_len = 1u; }
        return false;
    }
    if (out_valid_up_to != NULL) { *out_valid_up_to = len; }
    if (out_error_len != NULL) { *out_error_len = 0u; }
    return true;
}

typedef struct MbUtf8Error {
    size_t valid_up_to;
    size_t error_len;
} MbUtf8Error;

static inline bool mb_utf8_validate(const uint8_t *ptr, size_t len) {
    return mb_utf8_validate_ex(ptr, len, NULL, NULL);
}

static inline bool mb_str_eq(MbStr a, MbStr b) {
    if (a.len != b.len) {
        return false;
    }
    if (a.len == 0u) {
        return true;
    }
    if (a.ptr == NULL || b.ptr == NULL) {
        mblaze_panic("mb_str_eq: null pointer with non-zero len");
    }
    return memcmp(a.ptr, b.ptr, a.len) == 0;
}

static inline MbOrdering mb_str_cmp(MbStr a, MbStr b) {
    size_t min_len = (a.len < b.len) ? a.len : b.len;
    if (min_len > 0u) {
        int c;
        if (a.ptr == NULL || b.ptr == NULL) {
            mblaze_panic("mb_str_cmp: null pointer with non-zero len");
        }
        c = memcmp(a.ptr, b.ptr, min_len);
        if (c < 0) { return MB_ORD_LESS; }
        if (c > 0) { return MB_ORD_GREATER; }
    }
    if (a.len < b.len) { return MB_ORD_LESS; }
    if (a.len > b.len) { return MB_ORD_GREATER; }
    return MB_ORD_EQUAL;
}

static inline bool mb_str_starts_with(MbStr s, MbStr prefix) {
    if (prefix.len == 0u) {
        return true;
    }
    if (prefix.len > s.len) {
        return false;
    }
    if (s.ptr == NULL || prefix.ptr == NULL) {
        mblaze_panic("mb_str_starts_with: null pointer with non-zero len");
    }
    return memcmp(s.ptr, prefix.ptr, prefix.len) == 0;
}

static inline bool mb_str_ends_with(MbStr s, MbStr suffix) {
    if (suffix.len == 0u) {
        return true;
    }
    if (suffix.len > s.len) {
        return false;
    }
    if (s.ptr == NULL || suffix.ptr == NULL) {
        mblaze_panic("mb_str_ends_with: null pointer with non-zero len");
    }
    return memcmp(s.ptr + (s.len - suffix.len), suffix.ptr, suffix.len) == 0;
}

static inline MbStr mb_str_trim_matches(MbStr text, MbStr pattern, bool front, bool back) {
    if (pattern.len == 0u) {
        return text;
    }
    while (front && mb_str_starts_with(text, pattern)) {
        text.ptr += pattern.len;
        text.len -= pattern.len;
    }
    while (back && mb_str_ends_with(text, pattern)) {
        text.len -= pattern.len;
    }
    return text;
}

static inline bool mb_str_find_byte(MbStr s, uint8_t needle, size_t *out_idx) {
    const void *found;
    if (s.len == 0u) {
        return false;
    }
    if (s.ptr == NULL) {
        mblaze_panic("mb_str_find_byte: null pointer with non-zero len");
    }
    found = memchr(s.ptr, (int)needle, s.len);
    if (found == NULL) {
        return false;
    }
    if (out_idx != NULL) {
        *out_idx = (size_t)((const uint8_t *)found - s.ptr);
    }
    return true;
}

static inline bool mb_str_find_substr(MbStr haystack, MbStr needle, size_t *out_idx) {
    size_t pos;
    size_t last_start;
    uint8_t first;
    if (needle.len == 0u) {
        if (out_idx != NULL) { *out_idx = 0u; }
        return true;
    }
    if (needle.len > haystack.len) {
        return false;
    }
    if (haystack.ptr == NULL || needle.ptr == NULL) {
        mblaze_panic("mb_str_find_substr: null pointer with non-zero len");
    }
    if (needle.len == 1u) {
        return mb_str_find_byte(haystack, needle.ptr[0], out_idx);
    }
    first = needle.ptr[0];
    last_start = haystack.len - needle.len;
    pos = 0u;
    while (pos <= last_start) {
        const void *hit = memchr(haystack.ptr + pos, (int)first, (last_start - pos) + 1u);
        size_t idx;
        if (hit == NULL) {
            return false;
        }
        idx = (size_t)((const uint8_t *)hit - haystack.ptr);
        if (memcmp(haystack.ptr + idx + 1u, needle.ptr + 1u, needle.len - 1u) == 0) {
            if (out_idx != NULL) { *out_idx = idx; }
            return true;
        }
        pos = idx + 1u;
    }
    return false;
}

static inline MbStr mb_str_trim_ascii(MbStr s) {
    size_t start = 0u;
    size_t end = s.len;
    if (s.len == 0u) {
        return mb_str_empty();
    }
    if (s.ptr == NULL) {
        mblaze_panic("mb_str_trim_ascii: null pointer with non-zero len");
    }
    while (start < end && mb_char_is_ascii_whitespace((uint32_t)s.ptr[start])) {
        start += 1u;
    }
    while (end > start && mb_char_is_ascii_whitespace((uint32_t)s.ptr[end - 1u])) {
        end -= 1u;
    }
    if (start == end) {
        return mb_str_empty();
    }
    return mb_str_from_raw(s.ptr + start, end - start);
}

static inline bool mb_str_is_char_boundary(MbStr s, size_t idx) {
    if (idx == 0u) {
        return true;
    }
    if (idx > s.len) {
        return false;
    }
    if (idx == s.len) {
        return true;
    }
    if (s.ptr == NULL) {
        mblaze_panic("mb_str_is_char_boundary: null pointer with non-zero len");
    }
    return !mb_utf8_is_cont(s.ptr[idx]);
}

static inline MbStrSplit mb_str_split_at(MbStr s, size_t mid) {
    MbStrSplit out;
    if (mid > s.len) {
        mblaze_panic_bounds(mid, s.len);
    }
    if (!mb_str_is_char_boundary(s, mid)) {
        mblaze_panic("mb_str_split_at: byte index is not a UTF-8 char boundary");
    }
    out.left.ptr = s.ptr;
    out.left.len = mid;
    out.right.ptr = (mid == 0u) ? s.ptr : (s.ptr + mid);
    out.right.len = s.len - mid;
    return out;
}

/* -------------------------------------------------------------------------
 * String split iterators
 * ------------------------------------------------------------------------- */

typedef struct MbStrSplitAsciiWhitespace {
    const uint8_t *ptr;
    size_t len;
} MbStrSplitAsciiWhitespace;

typedef MbStrSplitAsciiWhitespace MbSplitAsciiWhitespace;

static inline MbStrSplitAsciiWhitespace mb_str_split_ascii_whitespace(const uint8_t *ptr, size_t len) {
    MbStrSplitAsciiWhitespace s;
    if (ptr == NULL && len != 0u) {
        mblaze_panic("mb_str_split_ascii_whitespace: null pointer with non-zero len");
    }
    s.ptr = ptr;
    s.len = len;
    return s;
}

static inline MbStrSplitAsciiWhitespace mb_str_split_ascii_whitespace_str(MbStr str) {
    return mb_str_split_ascii_whitespace(str.ptr, str.len);
}

static inline bool mb_str_split_ascii_whitespace_next(MbStrSplitAsciiWhitespace *s, MbStr *out) {
    size_t start = 0u;
    size_t end;
    size_t consumed;
    if (s == NULL) { mblaze_panic("mb_str_split_ascii_whitespace_next: null iterator"); }
    if (s->ptr == NULL && s->len != 0u) {
        mblaze_panic("mb_str_split_ascii_whitespace_next: null pointer with non-zero len");
    }
    while (start < s->len && mb_char_is_ascii_whitespace(s->ptr[start])) { start += 1u; }
    end = start;
    while (end < s->len && !mb_char_is_ascii_whitespace(s->ptr[end])) { end += 1u; }
    if (out != NULL && start != end) { *out = mb_str_from_raw(s->ptr + start, end - start); }
    consumed = (end < s->len) ? end + 1u : end;
    if (consumed != 0u) { s->ptr += consumed; }
    s->len -= consumed;
    return start != end;
}

static inline bool mb_str_split_ascii_whitespace_next_back(MbStrSplitAsciiWhitespace *s, MbStr *out) {
    size_t end;
    size_t start;
    if (s == NULL) { mblaze_panic("mb_str_split_ascii_whitespace_next_back: null iterator"); }
    if (s->ptr == NULL && s->len != 0u) {
        mblaze_panic("mb_str_split_ascii_whitespace_next_back: null pointer with non-zero len");
    }
    end = s->len;
    while (end != 0u && mb_char_is_ascii_whitespace(s->ptr[end - 1u])) { end -= 1u; }
    start = end;
    while (start != 0u && !mb_char_is_ascii_whitespace(s->ptr[start - 1u])) { start -= 1u; }
    if (out != NULL && start != end) { *out = mb_str_from_raw(s->ptr + start, end - start); }
    s->len = (start == 0u) ? 0u : start - 1u;
    return start != end;
}

static inline MbStr mb_str_split_ascii_whitespace_as_str(const MbStrSplitAsciiWhitespace *s) {
    if (s == NULL) { mblaze_panic("mb_str_split_ascii_whitespace_as_str: null iterator"); }
    return mb_str_from_raw(s->ptr, s->len);
}

typedef struct MbStrSplitStrIter {
    const uint8_t *ptr;
    size_t len;
    const uint8_t *pat;
    size_t pat_len;
    bool finished;
} MbStrSplitStrIter;

static inline MbStrSplitStrIter mb_str_split_str_iter(MbStr haystack, MbStr pat) {
    MbStrSplitStrIter s;
    if ((haystack.ptr == NULL && haystack.len != 0u) || (pat.ptr == NULL && pat.len != 0u)) {
        mblaze_panic("mb_str_split_str_iter: null pointer with non-zero len");
    }
    s.ptr = haystack.ptr;
    s.len = haystack.len;
    /* For an empty pattern, a non-null pat marks the pending empty prefix. */
    s.pat = (pat.len == 0u) ? (const uint8_t *)"" : pat.ptr;
    s.pat_len = pat.len;
    s.finished = false;
    return s;
}

static inline bool mb_str_split_str_iter_next(MbStrSplitStrIter *s, MbStr *out) {
    MbStr part;
    size_t pos;
    if (s == NULL) { mblaze_panic("mb_str_split_str_iter_next: null iterator"); }
    if (s->finished) { return false; }
    if (s->ptr == NULL && s->len != 0u) {
        mblaze_panic("mb_str_split_str_iter_next: null pointer with non-zero len");
    }
    part = mb_str_from_raw(s->ptr, 0u);
    if (s->pat_len == 0u) {
        if (s->pat != NULL) {
            s->pat = NULL;
        } else if (s->len != 0u) {
            size_t bytes = 0u;
            if (!mb_utf8_decode_next(s->ptr, s->len, NULL, &bytes)) {
                mblaze_panic("mb_str_split_str_iter_next: invalid UTF-8");
            }
            part.len = bytes;
            s->ptr += bytes;
            s->len -= bytes;
        } else {
            s->finished = true;
        }
    } else if (mb_str_find_substr(mb_str_from_raw(s->ptr, s->len),
                                  mb_str_from_raw(s->pat, s->pat_len), &pos)) {
        size_t consumed = pos + s->pat_len;
        part.len = pos;
        s->ptr += consumed;
        s->len -= consumed;
    } else {
        part.len = s->len;
        s->finished = true;
    }
    if (out != NULL) { *out = part; }
    return true;
}

/* -------------------------------------------------------------------------
 * OnceCell and local-key storage (externally synchronized)
 * ------------------------------------------------------------------------- */

typedef struct MbOnceCell {
    bool initialized;
    void *value;
} MbOnceCell;

static inline MbOnceCell mb_once_cell_new(void) {
    MbOnceCell cell = { false, NULL };
    return cell;
}

static inline bool mb_once_cell_is_init(const MbOnceCell *cell) {
    return cell != NULL && cell->initialized;
}

static inline void *mb_once_cell_get(const MbOnceCell *cell) {
    return mb_once_cell_is_init(cell) ? cell->value : NULL;
}

static inline void *mb_once_cell_get_mut(MbOnceCell *cell) {
    return mb_once_cell_get(cell);
}

static inline bool mb_once_cell_set(MbOnceCell *cell, void *value) {
    if (cell == NULL) { mblaze_panic("mb_once_cell_set: null cell"); }
    if (cell->initialized) { return false; }
    cell->value = value;
    cell->initialized = true;
    return true;
}

static inline void *mb_once_cell_get_or_init(MbOnceCell *cell, void *(*init)(void *ctx), void *ctx) {
    void *value;
    if (cell == NULL) { mblaze_panic("mb_once_cell_get_or_init: null cell"); }
    if (cell->initialized) { return cell->value; }
    if (init == NULL) { mblaze_panic("mb_once_cell_get_or_init: null initializer"); }
    value = init(ctx);
    if (!mb_once_cell_set(cell, value)) { mblaze_panic("mb_once_cell_get_or_init: reentrant initialization"); }
    return cell->value;
}

static inline bool mb_once_cell_get_or_try_init(MbOnceCell *cell,
                                                bool (*init)(void *ctx, void **out_val),
                                                void *ctx, void **out_ptr) {
    void *value = NULL;
    if (cell == NULL) { mblaze_panic("mb_once_cell_get_or_try_init: null cell"); }
    if (!cell->initialized) {
        if (init == NULL) { mblaze_panic("mb_once_cell_get_or_try_init: null initializer"); }
        if (!init(ctx, &value)) {
            if (cell->initialized) {
                mblaze_panic("mb_once_cell_get_or_try_init: reentrant initialization");
            }
            return false;
        }
        if (!mb_once_cell_set(cell, value)) {
            mblaze_panic("mb_once_cell_get_or_try_init: reentrant initialization");
        }
    }
    if (out_ptr != NULL) { *out_ptr = cell->value; }
    return true;
}

static inline void *mb_once_cell_take(MbOnceCell *cell) {
    void *value;
    if (cell == NULL) { mblaze_panic("mb_once_cell_take: null cell"); }
    value = mb_once_cell_get(cell);
    cell->initialized = false;
    cell->value = NULL;
    return value;
}

static inline void *mb_once_cell_into_inner(MbOnceCell cell) { return mb_once_cell_get(&cell); }
static inline MbOnceCell MbOnceCell__new(void) { return mb_once_cell_new(); }
static inline void *MbOnceCell__get(const MbOnceCell *cell) { return mb_once_cell_get(cell); }
static inline void *MbOnceCell__get_mut(MbOnceCell *cell) { return mb_once_cell_get_mut(cell); }
static inline bool MbOnceCell__set(MbOnceCell *cell, void *value) { return mb_once_cell_set(cell, value); }
static inline void *MbOnceCell__take(MbOnceCell *cell) { return mb_once_cell_take(cell); }
static inline void *MbOnceCell__into_inner(MbOnceCell cell) { return mb_once_cell_into_inner(cell); }

typedef struct MbAccessError { uint8_t _unused; } MbAccessError;

typedef struct MbLocalKey {
    bool initialized;
    bool destroyed;
    void *slot;
    void *(*init_fn)(void *ctx);
    void (*drop_fn)(void *val);
    void *init_ctx;
} MbLocalKey;

static inline MbLocalKey mb_local_key_new(void *(*init)(void *ctx), void (*drop)(void *val), void *ctx) {
    MbLocalKey key;
    key.initialized = false;
    key.destroyed = false;
    key.slot = NULL;
    key.init_fn = init;
    key.drop_fn = drop;
    key.init_ctx = ctx;
    return key;
}

static inline bool mb_local_key_try_with(MbLocalKey *key, void (*cb)(void *val, void *cb_ctx), void *cb_ctx) {
    if (key == NULL || key->destroyed) { return false; }
    if (cb == NULL) { mblaze_panic("mb_local_key_try_with: null callback"); }
    if (!key->initialized) {
        void *value;
        if (key->init_fn == NULL) { mblaze_panic("mb_local_key_try_with: null initializer"); }
        value = key->init_fn(key->init_ctx);
        if (key->destroyed) {
            if (key->drop_fn != NULL) { key->drop_fn(value); }
            return false;
        }
        if (key->initialized) { mblaze_panic("mb_local_key_try_with: reentrant initialization"); }
        key->slot = value;
        key->initialized = true;
    }
    cb(key->slot, cb_ctx);
    return true;
}

static inline void mb_local_key_with(MbLocalKey *key, void (*cb)(void *val, void *cb_ctx), void *cb_ctx) {
    if (!mb_local_key_try_with(key, cb, cb_ctx)) { mblaze_panic("mb_local_key_with: inaccessible local key"); }
}

static inline void mb_local_key_destroy(MbLocalKey *key) {
    bool initialized;
    void *value;
    if (key == NULL || key->destroyed) { return; }
    initialized = key->initialized;
    value = key->slot;
    key->destroyed = true;
    key->initialized = false;
    key->slot = NULL;
    if (initialized && key->drop_fn != NULL) { key->drop_fn(value); }
}

static inline bool MbLocalKey__try_with(MbLocalKey *key, void (*cb)(void *val, void *cb_ctx), void *cb_ctx) {
    return mb_local_key_try_with(key, cb, cb_ctx);
}

static inline void MbLocalKey__with(MbLocalKey *key, void (*cb)(void *val, void *cb_ctx), void *cb_ctx) {
    mb_local_key_with(key, cb, cb_ctx);
}

/* -------------------------------------------------------------------------
 * IPv4 addresses (network-order bits and strict dotted-decimal parsing)
 * ------------------------------------------------------------------------- */

typedef struct MbIpv4Addr { uint8_t octets[4]; } MbIpv4Addr;
typedef struct MbIpv6Addr { uint8_t octets[16]; } MbIpv6Addr;

/* In sharded programs only shard_main.c expands the definitions. Preserve
 * address identity even for immutable objects exposed through the runtime. */
#define MBLAZE_IPV4_CONSTANTS(linkage)                                          \
    linkage const MbIpv4Addr MB_IPV4_LOCALHOST = { { 127u, 0u, 0u, 1u } };     \
    linkage const MbIpv4Addr MB_IPV4_UNSPECIFIED = { { 0u, 0u, 0u, 0u } };    \
    linkage const MbIpv4Addr MB_IPV4_BROADCAST = { { 255u, 255u, 255u, 255u } };
#ifdef MBLAZE_SHARDED
extern const MbIpv4Addr MB_IPV4_LOCALHOST, MB_IPV4_UNSPECIFIED, MB_IPV4_BROADCAST;
extern const MbLocation mb_default_caller;
#ifndef MBLAZE_TEST_CATCH_PANIC
#define MBLAZE_DEFINE_PANIC_STATE
#endif
#define MBLAZE_DEFINE_CORE_STATE                                              \
    MBLAZE_DEFINE_PANIC_STATE                                                 \
    MBLAZE_IPV4_CONSTANTS()                                                   \
    const MbLocation mb_default_caller = { "<caller>", 8u, 1u, 1u };
#else
MBLAZE_IPV4_CONSTANTS(static)
#undef MBLAZE_IPV4_CONSTANTS
#endif

static inline MbIpv4Addr mb_ipv4_addr_new(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    MbIpv4Addr addr = { { a, b, c, d } };
    return addr;
}

static inline MbIpv4Addr mb_ipv4_addr_localhost(void) { return MB_IPV4_LOCALHOST; }
static inline MbIpv4Addr mb_ipv4_addr_unspecified(void) { return MB_IPV4_UNSPECIFIED; }
static inline MbIpv4Addr mb_ipv4_addr_broadcast(void) { return MB_IPV4_BROADCAST; }

static inline MbIpv4Addr mb_ipv4_addr_from_bits(uint32_t bits) {
    return mb_ipv4_addr_new((uint8_t)(bits >> 24u), (uint8_t)(bits >> 16u),
                            (uint8_t)(bits >> 8u), (uint8_t)bits);
}

static inline uint32_t mb_ipv4_addr_to_bits(MbIpv4Addr addr) {
    return ((uint32_t)addr.octets[0] << 24u) | ((uint32_t)addr.octets[1] << 16u) |
           ((uint32_t)addr.octets[2] << 8u) | (uint32_t)addr.octets[3];
}

static inline bool mb_ipv4_addr_is_unspecified(MbIpv4Addr addr) { return mb_ipv4_addr_to_bits(addr) == 0u; }
static inline bool mb_ipv4_addr_is_loopback(MbIpv4Addr addr) { return addr.octets[0] == 127u; }
static inline bool mb_ipv4_addr_is_private(MbIpv4Addr addr) {
    return addr.octets[0] == 10u || (addr.octets[0] == 172u && addr.octets[1] >= 16u && addr.octets[1] <= 31u) ||
           (addr.octets[0] == 192u && addr.octets[1] == 168u);
}
static inline bool mb_ipv4_addr_is_link_local(MbIpv4Addr addr) { return addr.octets[0] == 169u && addr.octets[1] == 254u; }
static inline bool mb_ipv4_addr_is_broadcast(MbIpv4Addr addr) { return mb_ipv4_addr_to_bits(addr) == UINT32_MAX; }
static inline bool mb_ipv4_addr_is_multicast(MbIpv4Addr addr) { return addr.octets[0] >= 224u && addr.octets[0] <= 239u; }
static inline bool mb_ipv4_addr_is_documentation(MbIpv4Addr addr) {
    return (addr.octets[0] == 192u && addr.octets[1] == 0u && addr.octets[2] == 2u) ||
           (addr.octets[0] == 198u && addr.octets[1] == 51u && addr.octets[2] == 100u) ||
           (addr.octets[0] == 203u && addr.octets[1] == 0u && addr.octets[2] == 113u);
}
static inline bool mb_ipv4_addr_eq(MbIpv4Addr a, MbIpv4Addr b) { return mb_ipv4_addr_to_bits(a) == mb_ipv4_addr_to_bits(b); }
static inline MbOrdering mb_ipv4_addr_cmp(MbIpv4Addr a, MbIpv4Addr b) {
    uint32_t lhs = mb_ipv4_addr_to_bits(a);
    uint32_t rhs = mb_ipv4_addr_to_bits(b);
    return (lhs < rhs) ? MB_ORD_LESS : ((lhs > rhs) ? MB_ORD_GREATER : MB_ORD_EQUAL);
}

static inline bool mb_ipv4_addr_parse(MbStr str, MbIpv4Addr *out) {
    MbIpv4Addr addr;
    size_t pos = 0u;
    size_t part;
    if (str.ptr == NULL || str.len == 0u) { return false; }
    for (part = 0u; part < 4u; part += 1u) {
        uint32_t value = 0u;
        size_t start = pos;
        while (pos < str.len && str.ptr[pos] >= (uint8_t)'0' && str.ptr[pos] <= (uint8_t)'9') {
            if (pos - start >= 3u || (pos > start && str.ptr[start] == (uint8_t)'0')) { return false; }
            value = value * 10u + (uint32_t)(str.ptr[pos] - (uint8_t)'0');
            if (value > 255u) { return false; }
            pos += 1u;
        }
        if (pos == start) { return false; }
        addr.octets[part] = (uint8_t)value;
        if (part != 3u) {
            if (pos == str.len || str.ptr[pos] != (uint8_t)'.') { return false; }
            pos += 1u;
        }
    }
    if (pos != str.len) { return false; }
    if (out != NULL) { *out = addr; }
    return true;
}

static inline MbIpv4Addr MbIpv4Addr__new(uint8_t a, uint8_t b, uint8_t c, uint8_t d) { return mb_ipv4_addr_new(a, b, c, d); }
static inline bool mb_str_parse_ipv4(const char *ptr, size_t len, MbIpv4Addr *out) {
    return mb_ipv4_addr_parse(mb_str_from_raw((const uint8_t *)ptr, len), out);
}
static inline MbIpv4Addr MbIpv4Addr__from_bits(uint32_t bits) { return mb_ipv4_addr_from_bits(bits); }
static inline uint32_t MbIpv4Addr__to_bits(MbIpv4Addr addr) { return mb_ipv4_addr_to_bits(addr); }
static inline void MbIpv4Addr__octets(MbIpv4Addr addr, uint8_t out[4]) {
    memcpy(out, addr.octets, sizeof(addr.octets));
}
static inline bool MbIpv4Addr__is_unspecified(MbIpv4Addr addr) { return mb_ipv4_addr_is_unspecified(addr); }
static inline bool MbIpv4Addr__is_loopback(MbIpv4Addr addr) { return mb_ipv4_addr_is_loopback(addr); }
static inline bool MbIpv4Addr__is_private(MbIpv4Addr addr) { return mb_ipv4_addr_is_private(addr); }
static inline bool MbIpv4Addr__is_link_local(MbIpv4Addr addr) { return mb_ipv4_addr_is_link_local(addr); }
static inline bool MbIpv4Addr__is_broadcast(MbIpv4Addr addr) { return mb_ipv4_addr_is_broadcast(addr); }
static inline bool MbIpv4Addr__is_multicast(MbIpv4Addr addr) { return mb_ipv4_addr_is_multicast(addr); }
static inline bool MbIpv4Addr__is_documentation(MbIpv4Addr addr) { return mb_ipv4_addr_is_documentation(addr); }
static inline bool MbIpv4Addr__eq(MbIpv4Addr a, MbIpv4Addr b) { return mb_ipv4_addr_eq(a, b); }
static inline MbOrdering MbIpv4Addr__cmp(MbIpv4Addr a, MbIpv4Addr b) { return mb_ipv4_addr_cmp(a, b); }
static inline bool MbIpv4Addr__parse(MbStr str, MbIpv4Addr *out) { return mb_ipv4_addr_parse(str, out); }
static inline MbIpv4Addr MbIpv4Addr__localhost(void) { return mb_ipv4_addr_new(127u, 0u, 0u, 1u); }
static inline MbIpv4Addr MbIpv4Addr__unspecified(void) { return mb_ipv4_addr_new(0u, 0u, 0u, 0u); }
static inline MbIpv4Addr MbIpv4Addr__broadcast(void) { return mb_ipv4_addr_new(255u, 255u, 255u, 255u); }

/* -------------------------------------------------------------------------
 * Caller locations, pointer identity, options, and fixed-size slice copies
 * ------------------------------------------------------------------------- */

static inline MbStr MbLocation__file(const MbLocation *self) {
    return (self == NULL) ? mb_str_empty() : mb_str_from_raw((const uint8_t *)self->file, self->file_len);
}

static inline MbLocation mb_location_caller(const char *file, uint32_t line, uint32_t column) {
    return MbLocation__new(file, (file == NULL) ? 0u : strlen(file), line, column);
}

static inline const MbLocation *MbLocation__caller(void) {
#ifdef MBLAZE_SHARDED
    return &mb_default_caller;
#else
    static const MbLocation caller = { "<caller>", 8u, 1u, 1u };
    return &caller;
#endif
}

/* Address-only pointers must not be dereferenced without valid storage. */
static inline void *mb_nonnull_without_provenance(size_t addr) {
    if (addr == 0u || addr > UINTPTR_MAX) { mblaze_panic("mb_nonnull_without_provenance: invalid address"); }
    return (void *)(uintptr_t)addr;
}
static inline void *MbNonNull__without_provenance(size_t addr) { return mb_nonnull_without_provenance(addr); }
static inline void *mb_nonnull_dangling(size_t align) {
    if (align == 0u || align > UINTPTR_MAX) { mblaze_panic("mb_nonnull_dangling: invalid alignment"); }
    return (void *)(uintptr_t)align;
}
static inline void *mb_nonnull_new(void *ptr) { return ptr; }

typedef struct MbOptU32 {
    uint32_t val;
    bool is_some;
} MbOptU32;

static inline bool mb_char_to_digit(uint32_t c, uint32_t radix, uint32_t *out) {
    uint32_t digit;
    if (radix < 2u || radix > 36u) { mblaze_panic("mb_char_to_digit: radix must be in 2..36"); }
    if (c >= (uint32_t)'0' && c <= (uint32_t)'9') { digit = c - (uint32_t)'0'; }
    else if (c >= (uint32_t)'a' && c <= (uint32_t)'z') { digit = c - (uint32_t)'a' + 10u; }
    else if (c >= (uint32_t)'A' && c <= (uint32_t)'Z') { digit = c - (uint32_t)'A' + 10u; }
    else { return false; }
    if (digit >= radix) { return false; }
    if (out != NULL) { *out = digit; }
    return true;
}

static inline MbOptU32 mb_char_to_digit_opt(uint32_t c, uint32_t radix) {
    MbOptU32 out = { 0u, false };
    out.is_some = mb_char_to_digit(c, radix, &out.val);
    return out;
}

static inline const void *mb_opt_as_deref_ptr(bool is_some, const void *ptr) { return is_some ? ptr : NULL; }
static inline void *mb_opt_as_deref_mut_ptr(bool is_some, void *ptr) { return is_some ? ptr : NULL; }
static inline bool mb_opt_as_deref_str(bool is_some, MbStr str, MbStr *out) {
    if (!is_some) { return false; }
    if (out != NULL) { *out = str; }
    return true;
}

static inline void *mb_opt_unwrap_or_else_ptr(bool is_some, void *val, void *(*fallback)(void *ctx), void *ctx) {
    if (is_some) { return val; }
    if (fallback == NULL) { mblaze_panic("mb_opt_unwrap_or_else_ptr: null fallback"); }
    return fallback(ctx);
}

/* Source and output must name non-overlapping storage, as for memcpy. */
static inline bool mb_slice_try_into(const void *ptr, size_t len, size_t expected_len, size_t elem_size, void *out) {
    size_t bytes;
    if (len != expected_len) { return false; }
    if (len == 0u || elem_size == 0u) { return true; }
    if (len > SIZE_MAX / elem_size) { return false; }
    bytes = len * elem_size;
    if (ptr == NULL || out == NULL) { return false; }
    if (ptr != out) { memcpy(out, ptr, bytes); }
    return true;
}

/* -------------------------------------------------------------------------
 * Generic slice algorithms (strict ISO C99, zero UB on len == 0 / NULL)
 * ------------------------------------------------------------------------- */

typedef int (*MbCmpFn)(const void *a, const void *b, void *ctx);

typedef struct MbBinarySearchResult {
    bool found;
    size_t index;
} MbBinarySearchResult;

static inline void mb_slice_copy(MbSliceMut dst, MbSlice src) {
    if (dst.len != src.len) {
        mblaze_panic("mb_slice_copy: source and destination slice lengths differ");
    }
    if (src.len == 0u) {
        return;
    }
    if (dst.ptr == NULL || src.ptr == NULL) {
        mblaze_panic("mb_slice_copy: null pointer with non-zero len");
    }
    memmove(dst.ptr, src.ptr, src.len);
}

static inline void mb_slice_copy_within(MbSliceMut slice,
                                        size_t src_start,
                                        size_t src_end,
                                        size_t dst_start) {
    size_t count;
    if (src_start > src_end) {
        mblaze_panic("mb_slice_copy_within: src_start > src_end");
    }
    if (src_end > slice.len) {
        mblaze_panic_bounds(src_end, slice.len);
    }
    count = src_end - src_start;
    if (dst_start > slice.len || count > slice.len - dst_start) {
        mblaze_panic("mb_slice_copy_within: destination range out of bounds");
    }
    if (count == 0u) {
        return;
    }
    if (slice.ptr == NULL) {
        mblaze_panic("mb_slice_copy_within: null pointer with non-zero len");
    }
    memmove(slice.ptr + dst_start, slice.ptr + src_start, count);
}

static inline bool mb_slice_eq(MbSlice a, MbSlice b) {
    if (a.len != b.len) {
        return false;
    }
    if (a.len == 0u) {
        return true;
    }
    if (a.ptr == NULL || b.ptr == NULL) {
        mblaze_panic("mb_slice_eq: null pointer with non-zero len");
    }
    return memcmp(a.ptr, b.ptr, a.len) == 0;
}

static inline MbOrdering mb_slice_cmp(MbSlice a, MbSlice b) {
    size_t min_len = (a.len < b.len) ? a.len : b.len;
    if (min_len > 0u) {
        int c;
        if (a.ptr == NULL || b.ptr == NULL) {
            mblaze_panic("mb_slice_cmp: null pointer with non-zero len");
        }
        c = memcmp(a.ptr, b.ptr, min_len);
        if (c < 0) { return MB_ORD_LESS; }
        if (c > 0) { return MB_ORD_GREATER; }
    }
    if (a.len < b.len) { return MB_ORD_LESS; }
    if (a.len > b.len) { return MB_ORD_GREATER; }
    return MB_ORD_EQUAL;
}

static inline void mb_slice_reverse(void *ptr, size_t count, size_t elem_size) {
    uint8_t *base = (uint8_t *)ptr;
    size_t lo = 0u;
    size_t hi;
    if (count <= 1u || elem_size == 0u) {
        return;
    }
    if (base == NULL) {
        mblaze_panic("mb_slice_reverse: null pointer with non-zero count");
    }
    if (count > SIZE_MAX / elem_size) {
        mblaze_panic("mb_slice_reverse: byte size overflow");
    }
    hi = count - 1u;
    while (lo < hi) {
        mb_mem_swap(base + lo * elem_size, base + hi * elem_size, elem_size);
        lo += 1u;
        hi -= 1u;
    }
}

static inline void mb_slice_rotate(void *ptr, size_t count, size_t elem_size,
                                   size_t mid, bool right) {
    uint8_t *base = (uint8_t *)ptr;
    if (mid > count) {
        mblaze_panic("mb_slice_rotate: rotation exceeds slice length");
    }
    if (mid == 0u || mid == count || elem_size == 0u) {
        return;
    }
    if (base == NULL || count > SIZE_MAX / elem_size) {
        mblaze_panic("mb_slice_rotate: invalid slice");
    }
    if (right) {
        mid = count - mid;
    }
    mb_slice_reverse(base, mid, elem_size);
    mb_slice_reverse(base + mid * elem_size, count - mid, elem_size);
    mb_slice_reverse(base, count, elem_size);
}

static inline void mb_slice_swap_with_slice(void *left, size_t left_count,
                                            void *right, size_t right_count,
                                            size_t elem_size) {
    if (left_count != right_count) {
        mblaze_panic("mb_slice_swap_with_slice: length mismatch");
    }
    if (elem_size != 0u && left_count > SIZE_MAX / elem_size) {
        mblaze_panic("mb_slice_swap_with_slice: byte size overflow");
    }
    mb_mem_swap(left, right, left_count * elem_size);
}

static inline MbBinarySearchResult mb_slice_binary_search(const void *ptr,
                                                          size_t count,
                                                          size_t elem_size,
                                                          const void *key,
                                                          MbCmpFn cmp,
                                                          void *ctx) {
    MbBinarySearchResult res;
    const uint8_t *base = (const uint8_t *)ptr;
    size_t lo = 0u;
    size_t hi = count;
    res.found = false;
    res.index = 0u;
    if (count == 0u) {
        return res;
    }
    if (cmp == NULL) {
        mblaze_panic("mb_slice_binary_search: null comparator");
    }
    if (elem_size > 0u) {
        if (base == NULL) {
            mblaze_panic("mb_slice_binary_search: null pointer with non-zero count");
        }
        if (count > SIZE_MAX / elem_size) {
            mblaze_panic("mb_slice_binary_search: byte size overflow");
        }
    }
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        const void *elem = (elem_size == 0u) ? (const void *)base : (const void *)(base + mid * elem_size);
        int c = cmp(elem, key, ctx);
        if (c < 0) {
            lo = mid + 1u;
        } else if (c > 0) {
            hi = mid;
        } else {
            res.found = true;
            res.index = mid;
            return res;
        }
    }
    res.found = false;
    res.index = lo;
    return res;
}

static inline void mb_sort_insertion_range(uint8_t *base,
                                           size_t lo,
                                           size_t hi,
                                           size_t elem_size,
                                           MbCmpFn cmp,
                                           void *ctx) {
    size_t i;
    uint8_t stack_tmp[64];
    for (i = lo + 1u; i < hi; i += 1u) {
        if (elem_size <= sizeof(stack_tmp)) {
            size_t j = i;
            if (cmp(base + (j - 1u) * elem_size, base + j * elem_size, ctx) <= 0) {
                continue;
            }
            /* Comparators may dereference typed objects. Compare in-place
             * before staging the bytes in an untyped, unaligned buffer. */
            --j;
            while (j > lo && cmp(base + (j - 1u) * elem_size, base + i * elem_size, ctx) > 0) {
                j -= 1u;
            }
            memcpy(stack_tmp, base + i * elem_size, elem_size);
            memmove(base + (j + 1u) * elem_size,
                    base + j * elem_size,
                    (i - j) * elem_size);
            memcpy(base + j * elem_size, stack_tmp, elem_size);
        } else {
            size_t j = i;
            while (j > lo && cmp(base + (j - 1u) * elem_size, base + j * elem_size, ctx) > 0) {
                mb_mem_swap(base + (j - 1u) * elem_size, base + j * elem_size, elem_size);
                j -= 1u;
            }
        }
    }
}

static inline void mb_sort_sift_down(uint8_t *base,
                                     size_t root,
                                     size_t n,
                                     size_t elem_size,
                                     MbCmpFn cmp,
                                     void *ctx) {
    for (;;) {
        size_t left;
        size_t best;
        if (root > (n - 1u) / 2u) {
            break;
        }
        left = root * 2u + 1u;
        if (left >= n) {
            break;
        }
        best = root;
        if (cmp(base + left * elem_size, base + best * elem_size, ctx) > 0) {
            best = left;
        }
        if (left + 1u < n &&
            cmp(base + (left + 1u) * elem_size, base + best * elem_size, ctx) > 0) {
            best = left + 1u;
        }
        if (best == root) {
            break;
        }
        mb_mem_swap(base + root * elem_size, base + best * elem_size, elem_size);
        root = best;
    }
}

static inline void mb_sort_heapsort_range(uint8_t *base,
                                          size_t lo,
                                          size_t hi,
                                          size_t elem_size,
                                          MbCmpFn cmp,
                                          void *ctx) {
    size_t n = hi - lo;
    uint8_t *sub = base + lo * elem_size;
    size_t start;
    size_t end;
    if (n <= 1u) {
        return;
    }
    start = n / 2u;
    while (start > 0u) {
        start -= 1u;
        mb_sort_sift_down(sub, start, n, elem_size, cmp, ctx);
    }
    end = n;
    while (end > 1u) {
        end -= 1u;
        mb_mem_swap(sub, sub + end * elem_size, elem_size);
        mb_sort_sift_down(sub, 0u, end, elem_size, cmp, ctx);
    }
}

/*
 * Deterministic in-place 3-way introsort (median-of-3 quicksort + heapsort fallback +
 * insertion sort for <= 16 elements). Zero heap allocation, O(n log n) worst case,
 * O(n) on all-equal inputs, identical output across all platforms.
 */
static inline void mb_slice_sort_unstable(void *ptr,
                                          size_t count,
                                          size_t elem_size,
                                          MbCmpFn cmp,
                                          void *ctx) {
    typedef struct MbSortFrame {
        size_t lo;
        size_t hi;
        uint32_t depth;
    } MbSortFrame;

    uint8_t *base = (uint8_t *)ptr;
    MbSortFrame stack[128];
    size_t sp = 0u;
    uint32_t max_depth = 0u;
    size_t tmp_n;

    if (count <= 1u || elem_size == 0u) {
        return;
    }
    if (base == NULL) {
        mblaze_panic("mb_slice_sort_unstable: null pointer with non-zero count");
    }
    if (cmp == NULL) {
        mblaze_panic("mb_slice_sort_unstable: null comparator");
    }
    if (count > SIZE_MAX / elem_size) {
        mblaze_panic("mb_slice_sort_unstable: byte size overflow");
    }

    tmp_n = count;
    while (tmp_n > 1u) {
        tmp_n >>= 1u;
        max_depth += 2u;
    }

    stack[sp].lo = 0u;
    stack[sp].hi = count;
    stack[sp].depth = max_depth;
    sp += 1u;

    while (sp > 0u) {
        MbSortFrame f;
        size_t lo;
        size_t hi;
        uint32_t depth;

        sp -= 1u;
        f = stack[sp];
        lo = f.lo;
        hi = f.hi;
        depth = f.depth;

        for (;;) {
            size_t len = hi - lo;
            size_t mid;
            size_t last;
            size_t lt;
            size_t i;
            size_t gt;
            size_t left_len;
            size_t right_len;

            if (len <= 16u) {
                mb_sort_insertion_range(base, lo, hi, elem_size, cmp, ctx);
                break;
            }
            if (depth == 0u) {
                mb_sort_heapsort_range(base, lo, hi, elem_size, cmp, ctx);
                break;
            }
            depth -= 1u;

            /* Median-of-three pivot selection placed at base[lo] */
            mid = lo + len / 2u;
            last = hi - 1u;
            if (cmp(base + mid * elem_size, base + lo * elem_size, ctx) < 0) {
                mb_mem_swap(base + mid * elem_size, base + lo * elem_size, elem_size);
            }
            if (cmp(base + last * elem_size, base + lo * elem_size, ctx) < 0) {
                mb_mem_swap(base + last * elem_size, base + lo * elem_size, elem_size);
            }
            if (cmp(base + last * elem_size, base + mid * elem_size, ctx) < 0) {
                mb_mem_swap(base + last * elem_size, base + mid * elem_size, elem_size);
            }
            mb_mem_swap(base + lo * elem_size, base + mid * elem_size, elem_size);

            /* 3-way Dutch National Flag partition around pivot at base[lt] */
            lt = lo;
            i = lo + 1u;
            gt = hi;
            while (i < gt) {
                int c = cmp(base + i * elem_size, base + lt * elem_size, ctx);
                if (c < 0) {
                    mb_mem_swap(base + lt * elem_size, base + i * elem_size, elem_size);
                    lt += 1u;
                    i += 1u;
                } else if (c > 0) {
                    gt -= 1u;
                    mb_mem_swap(base + i * elem_size, base + gt * elem_size, elem_size);
                } else {
                    i += 1u;
                }
            }

            left_len = lt - lo;
            right_len = hi - gt;
            if (left_len <= 1u && right_len <= 1u) {
                break;
            }
            /* Push larger partition to keep explicit stack <= log2(count) */
            if (left_len > right_len) {
                if (left_len > 1u) {
                    stack[sp].lo = lo;
                    stack[sp].hi = lt;
                    stack[sp].depth = depth;
                    sp += 1u;
                }
                if (right_len <= 1u) {
                    break;
                }
                lo = gt;
            } else {
                if (right_len > 1u) {
                    stack[sp].lo = gt;
                    stack[sp].hi = hi;
                    stack[sp].depth = depth;
                    sp += 1u;
                }
                if (left_len <= 1u) {
                    break;
                }
                hi = lt;
            }
        }
    }
}

static inline int mb_cmp_byte_arrays(const void *a, const void *b, void *ctx) {
    return memcmp(a, b, *(const size_t *)ctx);
}

/* Equal [u8; N] values have identical storage, so this also implements stable sort. */
static inline void mb_slice_sort_byte_arrays(void *ptr, size_t count, size_t width) {
    mb_slice_sort_unstable(ptr, count, width, mb_cmp_byte_arrays, &width);
}

/*
 * Deterministic stable bottom-up merge sort with insertion-sort base runs (size 16).
 * Preserves relative order of equal elements (cmp == 0), O(n log n) worst case.
 */
static inline void mb_slice_sort_stable(void *ptr,
                                        size_t count,
                                        size_t elem_size,
                                        MbCmpFn cmp,
                                        void *ctx) {
    uint8_t *base = (uint8_t *)ptr;
    uint8_t *tmp;
    uint8_t *src;
    uint8_t *dst;
    size_t total_bytes;
    size_t run = 16u;
    size_t i;
    size_t width;

    if (count <= 1u || elem_size == 0u) {
        return;
    }
    if (base == NULL) {
        mblaze_panic("mb_slice_sort_stable: null pointer with non-zero count");
    }
    if (cmp == NULL) {
        mblaze_panic("mb_slice_sort_stable: null comparator");
    }
    if (count > SIZE_MAX / elem_size) {
        mblaze_panic("mb_slice_sort_stable: byte size overflow");
    }

    for (i = 0u; i < count; ) {
        size_t end = (count - i > run) ? (i + run) : count;
        mb_sort_insertion_range(base, i, end, elem_size, cmp, ctx);
        i = end;
    }
    if (count <= run) {
        return;
    }

    total_bytes = count * elem_size;
    tmp = (uint8_t *)malloc(total_bytes);
    if (tmp == NULL) {
        mblaze_panic("mb_slice_sort_stable: out of memory");
    }

    src = base;
    dst = tmp;
    width = run;
    while (width < count) {
        for (i = 0u; i < count; ) {
            size_t mid = (count - i > width) ? (i + width) : count;
            size_t end = (count - mid > width) ? (mid + width) : count;
            size_t l = i;
            size_t r = mid;
            size_t out = i;

            while (l < mid && r < end) {
                if (cmp(src + l * elem_size, src + r * elem_size, ctx) <= 0) {
                    memcpy(dst + out * elem_size, src + l * elem_size, elem_size);
                    l += 1u;
                } else {
                    memcpy(dst + out * elem_size, src + r * elem_size, elem_size);
                    r += 1u;
                }
                out += 1u;
            }
            if (l < mid) {
                memcpy(dst + out * elem_size, src + l * elem_size, (mid - l) * elem_size);
            } else if (r < end) {
                memcpy(dst + out * elem_size, src + r * elem_size, (end - r) * elem_size);
            }
            i = end;
        }
        {
            uint8_t *swap_p = src;
            src = dst;
            dst = swap_p;
        }
        if (width > count / 2u) {
            break;
        }
        width *= 2u;
    }

    if (src != base) {
        memcpy(base, src, total_bytes);
    }
    free(tmp);
}

/* -------------------------------------------------------------------------
 * Deterministic locale-independent core::fmt & integer/parse helpers
 * ------------------------------------------------------------------------- */

typedef struct MbFmtBuf {
    uint8_t *ptr;
    size_t cap;
    size_t len;
    bool overflowed;
} MbFmtBuf;

static inline MbFmtBuf mb_fmt_buf_init(uint8_t *ptr, size_t cap) {
    MbFmtBuf b;
    b.ptr = ptr;
    b.cap = cap;
    b.len = 0u;
    b.overflowed = false;
    return b;
}

static inline void mb_fmt_buf_reset(MbFmtBuf *b) {
    if (b != NULL) {
        b->len = 0u;
        b->overflowed = false;
    }
}

static inline MbStr mb_fmt_buf_as_str(const MbFmtBuf *b) {
    if (b == NULL || b->len == 0u) {
        return mb_str_empty();
    }
    return mb_str_from_raw(b->ptr, b->len);
}

static inline bool mb_fmt_write_bytes(MbFmtBuf *b, const uint8_t *data, size_t len) {
    if (b == NULL) {
        return false;
    }
    if (len == 0u) {
        return !b->overflowed;
    }
    if (data == NULL || b->ptr == NULL || b->overflowed ||
        b->len > b->cap || len > b->cap - b->len) {
        b->overflowed = true;
        return false;
    }
    memmove(b->ptr + b->len, data, len);
    b->len += len;
    return true;
}

static inline bool mb_fmt_u64(MbFmtBuf *b, uint64_t val) {
    uint8_t digits[20];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(val % UINT64_C(10)));
        val /= UINT64_C(10);
    } while (val != UINT64_C(0));
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_i64(MbFmtBuf *b, int64_t val) {
    uint8_t digits[21];
    size_t pos = sizeof(digits);
    bool neg = (val < 0);
    uint64_t mag = neg ? ((uint64_t)0u - (uint64_t)val) : (uint64_t)val;
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(mag % UINT64_C(10)));
        mag /= UINT64_C(10);
    } while (mag != UINT64_C(0));
    if (neg) {
        pos -= 1u;
        digits[pos] = (uint8_t)'-';
    }
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline MbU128 mb_u128_divmod_u32(MbU128 val, uint32_t d, uint32_t *out_rem) {
    uint64_t rem = 0u;
    uint32_t limbs[4];
    uint32_t q[4];
    size_t k;
    MbU128 out;

    if (d == 0u) { mblaze_panic("u128 division by zero"); }
    limbs[0] = (uint32_t)(val.hi >> 32u);
    limbs[1] = (uint32_t)(val.hi & UINT64_C(0xFFFFFFFF));
    limbs[2] = (uint32_t)(val.lo >> 32u);
    limbs[3] = (uint32_t)(val.lo & UINT64_C(0xFFFFFFFF));

    for (k = 0u; k < 4u; k += 1u) {
        uint64_t cur = (rem << 32u) | (uint64_t)limbs[k];
        q[k] = (uint32_t)(cur / (uint64_t)d);
        rem = cur % (uint64_t)d;
    }

    out.hi = ((uint64_t)q[0] << 32u) | (uint64_t)q[1];
    out.lo = ((uint64_t)q[2] << 32u) | (uint64_t)q[3];
    if (out_rem != NULL) {
        *out_rem = (uint32_t)rem;
    }
    return out;
}

static inline bool mb_fmt_u128(MbFmtBuf *b, MbU128 val) {
    uint8_t digits[40];
    size_t pos = sizeof(digits);
    do {
        uint32_t rem = 0u;
        val = mb_u128_divmod_u32(val, 10u, &rem);
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + rem);
    } while (val.hi != UINT64_C(0) || val.lo != UINT64_C(0));
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_i128(MbFmtBuf *b, MbI128 val) {
    uint8_t digits[41];
    size_t pos = sizeof(digits);
    bool neg = (val.hi < 0);
    MbU128 mag;
    if (neg) {
        MbU128 zero = { 0u, 0u };
        mag = mb_u128_sub(zero, mb_u128_from_i128(val));
    } else {
        mag = mb_u128_from_i128(val);
    }
    do {
        uint32_t rem = 0u;
        mag = mb_u128_divmod_u32(mag, 10u, &rem);
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + rem);
    } while (mag.hi != UINT64_C(0) || mag.lo != UINT64_C(0));
    if (neg) {
        pos -= 1u;
        digits[pos] = (uint8_t)'-';
    }
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_hex_impl(MbFmtBuf *b, uint64_t val, const char *alphabet) {
    uint8_t digits[16];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)alphabet[val & 0xFu];
        val >>= 4u;
    } while (val != UINT64_C(0));
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_hex_lower(MbFmtBuf *b, uint64_t val) {
    return mb_fmt_hex_impl(b, val, "0123456789abcdef");
}

static inline bool mb_fmt_hex_upper(MbFmtBuf *b, uint64_t val) {
    return mb_fmt_hex_impl(b, val, "0123456789ABCDEF");
}

static inline bool mb_fmt_hex128(MbFmtBuf *b, MbU128 val, bool upper) {
    const char *alphabet = upper ? "0123456789ABCDEF" : "0123456789abcdef";
    uint8_t digits[32];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)alphabet[val.lo & UINT64_C(15)];
        val.lo = (val.lo >> 4u) | (val.hi << 60u);
        val.hi >>= 4u;
    } while (val.lo != UINT64_C(0) || val.hi != UINT64_C(0));
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_bin(MbFmtBuf *b, uint64_t val) {
    uint8_t digits[64];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(val & UINT64_C(1)));
        val >>= 1u;
    } while (val != UINT64_C(0));
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_str(MbFmtBuf *b, MbStr s) {
    return mb_fmt_write_bytes(b, s.ptr, s.len);
}

static inline bool mb_fmt_char(MbFmtBuf *b, uint32_t cp) {
    uint8_t enc[4];
    size_t n = mb_char_encode_utf8(cp, enc);
    if (n == 0u) {
        return false;
    }
    return mb_fmt_write_bytes(b, enc, n);
}

static inline bool mb_fmt_escaped_str(MbFmtBuf *b, MbStr s) {
    static const char hex_lo[16] = {
        '0', '1', '2', '3', '4', '5', '6', '7',
        '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
    };
    size_t i = 0u;
    if (b == NULL) {
        return false;
    }
    if (s.len == 0u) {
        return !b->overflowed;
    }
    if (s.ptr == NULL) {
        b->overflowed = true;
        return false;
    }
    while (i < s.len) {
        uint8_t ch = s.ptr[i];
        if (ch < 0x80u) {
            uint8_t esc[4];
            size_t esc_len = 0u;
            switch (ch) {
                case '\t': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'t';  esc_len = 2u; break;
                case '\r': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'r';  esc_len = 2u; break;
                case '\n': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'n';  esc_len = 2u; break;
                case '\\': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'\\'; esc_len = 2u; break;
                case '\'': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'\''; esc_len = 2u; break;
                case '\"': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'\"'; esc_len = 2u; break;
                case '\0': esc[0] = (uint8_t)'\\'; esc[1] = (uint8_t)'0';  esc_len = 2u; break;
                default:
                    if (ch < 0x20u || ch == 0x7Fu) {
                        esc[0] = (uint8_t)'\\';
                        esc[1] = (uint8_t)'x';
                        esc[2] = (uint8_t)hex_lo[(ch >> 4u) & 0xFu];
                        esc[3] = (uint8_t)hex_lo[ch & 0xFu];
                        esc_len = 4u;
                    } else {
                        esc[0] = ch;
                        esc_len = 1u;
                    }
                    break;
            }
            if (!mb_fmt_write_bytes(b, esc, esc_len)) {
                return false;
            }
            i += 1u;
        } else {
            uint32_t cp = 0u;
            size_t n = 0u;
            if (mb_utf8_decode_next(s.ptr + i, s.len - i, &cp, &n)) {
                uint8_t ubuf[12];
                uint8_t rev[6];
                size_t rlen = 0u;
                size_t out_len = 0u;
                size_t k;
                ubuf[out_len++] = (uint8_t)'\\';
                ubuf[out_len++] = (uint8_t)'u';
                ubuf[out_len++] = (uint8_t)'{';
                do {
                    rev[rlen++] = (uint8_t)hex_lo[cp & 0xFu];
                    cp >>= 4u;
                } while (cp != 0u);
                for (k = 0u; k < rlen; k += 1u) {
                    ubuf[out_len++] = rev[rlen - 1u - k];
                }
                ubuf[out_len++] = (uint8_t)'}';
                if (!mb_fmt_write_bytes(b, ubuf, out_len)) {
                    return false;
                }
                i += n;
            } else {
                uint8_t xbuf[4];
                xbuf[0] = (uint8_t)'\\';
                xbuf[1] = (uint8_t)'x';
                xbuf[2] = (uint8_t)hex_lo[(ch >> 4u) & 0xFu];
                xbuf[3] = (uint8_t)hex_lo[ch & 0xFu];
                if (!mb_fmt_write_bytes(b, xbuf, 4u)) {
                    return false;
                }
                i += 1u;
            }
        }
    }
    return true;
}

static inline bool mb_parse_digit_radix(uint8_t c, uint32_t radix, uint32_t *out_digit) {
    uint32_t d;
    if (c >= (uint8_t)'0' && c <= (uint8_t)'9') {
        d = (uint32_t)(c - (uint8_t)'0');
    } else if (c >= (uint8_t)'a' && c <= (uint8_t)'z') {
        d = 10u + (uint32_t)(c - (uint8_t)'a');
    } else if (c >= (uint8_t)'A' && c <= (uint8_t)'Z') {
        d = 10u + (uint32_t)(c - (uint8_t)'A');
    } else {
        return false;
    }
    if (d >= radix) {
        return false;
    }
    *out_digit = d;
    return true;
}

/* Store groups in network order. Expand the single optional :: only after
 * counting all groups, including an IPv4 tail (two groups). */
static inline bool mb_str_parse_ipv6(const char *ptr, size_t len, MbIpv6Addr *out) {
    MbIpv6Addr addr = {{0}};
    size_t pos = 0u, used = 0u, gap = SIZE_MAX;
    if (ptr == NULL || len == 0u) { return false; }
    if (ptr[0] == ':') {
        if (len < 2u || ptr[1] != ':') { return false; }
        gap = 0u;
        pos = 2u;
    }
    while (pos < len) {
        uint32_t value = 0u, digit;
        size_t start = pos;
        if (used >= sizeof(addr.octets)) { return false; }
        while (pos < len && mb_parse_digit_radix((uint8_t)ptr[pos], 16u, &digit)) {
            if (pos - start >= 4u) { return false; }
            value = (value << 4u) | digit;
            ++pos;
        }
        if (pos == start) { return false; }
        if (pos < len && ptr[pos] == '.') {
            MbIpv4Addr tail;
            if (used > 12u || !mb_str_parse_ipv4(ptr + start, len - start, &tail)) { return false; }
            memcpy(addr.octets + used, tail.octets, sizeof(tail.octets));
            used += sizeof(tail.octets);
            break;
        }
        addr.octets[used++] = (uint8_t)(value >> 8u);
        addr.octets[used++] = (uint8_t)value;
        if (pos == len) { break; }
        if (ptr[pos++] != ':' || pos == len) { return false; }
        if (ptr[pos] == ':') {
            if (gap != SIZE_MAX) { return false; }
            gap = used;
            ++pos;
        }
    }
    if (gap != SIZE_MAX) {
        size_t padding = sizeof(addr.octets) - used;
        if (padding == 0u) { return false; }
        memmove(addr.octets + gap + padding, addr.octets + gap, used - gap);
        memset(addr.octets + gap, 0, padding);
    } else if (used != sizeof(addr.octets)) { return false; }
    if (out != NULL) { *out = addr; }
    return true;
}

static inline bool mb_parse_u64_radix(MbStr s, uint32_t radix, uint64_t *out) {
    size_t i = 0u;
    uint64_t acc = 0u;
    if (radix < 2u || radix > 36u || s.len == 0u || s.ptr == NULL) {
        return false;
    }
    if (s.ptr[0] == (uint8_t)'+') {
        i = 1u;
        if (i == s.len) {
            return false;
        }
    }
    for (; i < s.len; i += 1u) {
        uint32_t d = 0u;
        if (!mb_parse_digit_radix(s.ptr[i], radix, &d)) {
            return false;
        }
        if (acc > (UINT64_MAX - (uint64_t)d) / (uint64_t)radix) {
            return false;
        }
        acc = acc * (uint64_t)radix + (uint64_t)d;
    }
    if (out != NULL) {
        *out = acc;
    }
    return true;
}

static inline bool mb_parse_i64_radix(MbStr s, uint32_t radix, int64_t *out) {
    size_t i = 0u;
    bool neg = false;
    uint64_t limit;
    uint64_t mag = 0u;
    if (radix < 2u || radix > 36u || s.len == 0u || s.ptr == NULL) {
        return false;
    }
    if (s.ptr[0] == (uint8_t)'-') {
        neg = true;
        i = 1u;
    } else if (s.ptr[0] == (uint8_t)'+') {
        i = 1u;
    }
    if (i == s.len) {
        return false;
    }
    limit = neg ? ((uint64_t)INT64_MAX + UINT64_C(1)) : (uint64_t)INT64_MAX;
    for (; i < s.len; i += 1u) {
        uint32_t d = 0u;
        if (!mb_parse_digit_radix(s.ptr[i], radix, &d)) {
            return false;
        }
        if (mag > (limit - (uint64_t)d) / (uint64_t)radix) {
            return false;
        }
        mag = mag * (uint64_t)radix + (uint64_t)d;
    }
    if (out != NULL) {
        if (neg) {
            uint64_t twos = (uint64_t)0u - mag;
            int64_t signed_val = 0;
            memcpy(&signed_val, &twos, sizeof(signed_val));
            *out = signed_val;
        } else {
            *out = (int64_t)mag;
        }
    }
    return true;
}

static inline bool mb_parse_u128_radix(MbStr s, uint32_t radix, MbU128 *out) {
    size_t i = 0u;
    MbU128 acc = { 0u, 0u };
    if (radix < 2u || radix > 36u || s.len == 0u || s.ptr == NULL) {
        return false;
    }
    if (s.ptr[0] == (uint8_t)'+') {
        i = 1u;
        if (i == s.len) {
            return false;
        }
    }
    for (; i < s.len; i += 1u) {
        uint32_t d = 0u;
        MbU128 p;
        uint64_t hi_mul;
        uint64_t new_lo;
        uint64_t carry;
        if (!mb_parse_digit_radix(s.ptr[i], radix, &d)) {
            return false;
        }
        if (acc.hi > UINT64_MAX / (uint64_t)radix) {
            return false;
        }
        p = mb_u128_mul_u64(acc.lo, (uint64_t)radix);
        hi_mul = acc.hi * (uint64_t)radix;
        if (p.hi > UINT64_MAX - hi_mul) {
            return false;
        }
        p.hi += hi_mul;
        new_lo = p.lo + (uint64_t)d;
        carry = (new_lo < p.lo) ? 1u : 0u;
        if (carry != 0u && p.hi == UINT64_MAX) {
            return false;
        }
        acc.lo = new_lo;
        acc.hi = p.hi + carry;
    }
    if (out != NULL) {
        *out = acc;
    }
    return true;
}

static inline bool mb_str_parse_bool(const char *ptr, size_t len, bool *out) {
    if (len == 4u && memcmp(ptr, "true", 4u) == 0) {
        *out = true;
        return true;
    }
    if (len == 5u && memcmp(ptr, "false", 5u) == 0) {
        *out = false;
        return true;
    }
    return false;
}

#define MB_DEF_PARSE_INT(T, N, WIDE, PARSE, MIN, MAX)                         \
    static inline bool mb_str_parse_##N##_radix(const char *ptr, size_t len,  \
                                                 uint32_t radix, T *out) {   \
        MbStr s = { (const uint8_t *)ptr, len };                             \
        WIDE v;                                                             \
        if (radix < 2u || radix > 36u) { mblaze_panic("invalid radix"); }    \
        const WIDE lower = (MIN), upper = (MAX);                            \
        if (!PARSE(s, radix, &v) || v < lower || v > upper) { return false; }\
        *out = (T)v;                                                        \
        return true;                                                       \
    }                                                                       \
    static inline bool mb_str_parse_##N(const char *ptr, size_t len, T *out) { \
        return mb_str_parse_##N##_radix(ptr, len, 10u, out);                \
    }
MB_DEF_PARSE_INT(uint8_t, u8, uint64_t, mb_parse_u64_radix, 0u, UINT8_MAX)
MB_DEF_PARSE_INT(uint16_t, u16, uint64_t, mb_parse_u64_radix, 0u, UINT16_MAX)
MB_DEF_PARSE_INT(uint32_t, u32, uint64_t, mb_parse_u64_radix, 0u, UINT32_MAX)
MB_DEF_PARSE_INT(uint64_t, u64, uint64_t, mb_parse_u64_radix, 0u, UINT64_MAX)
MB_DEF_PARSE_INT(size_t, usize, uint64_t, mb_parse_u64_radix, 0u, SIZE_MAX)
MB_DEF_PARSE_INT(int8_t, i8, int64_t, mb_parse_i64_radix, INT8_MIN, INT8_MAX)
MB_DEF_PARSE_INT(int16_t, i16, int64_t, mb_parse_i64_radix, INT16_MIN, INT16_MAX)
MB_DEF_PARSE_INT(int32_t, i32, int64_t, mb_parse_i64_radix, INT32_MIN, INT32_MAX)
MB_DEF_PARSE_INT(int64_t, i64, int64_t, mb_parse_i64_radix, INT64_MIN, INT64_MAX)
MB_DEF_PARSE_INT(ptrdiff_t, isize, int64_t, mb_parse_i64_radix, PTRDIFF_MIN, PTRDIFF_MAX)
#undef MB_DEF_PARSE_INT

static inline bool mb_str_parse_u128_radix(const char *ptr, size_t len, uint32_t radix, MbU128 *out) {
    MbStr s = { (const uint8_t *)ptr, len };
    if (radix < 2u || radix > 36u) { mblaze_panic("invalid radix"); }
    return mb_parse_u128_radix(s, radix, out);
}

static inline bool mb_str_parse_u128(const char *ptr, size_t len, MbU128 *out) {
    return mb_str_parse_u128_radix(ptr, len, 10u, out);
}

static inline bool mb_str_parse_i128_radix(const char *ptr, size_t len, uint32_t radix, MbI128 *out) {
    bool negative = len != 0u && ptr[0] == '-';
    const MbU128 limit = negative ? mb_u128_from_i128(mb_i128_min())
                                 : mb_u128_from_i128(mb_i128_max());
    MbU128 mag;
    if (radix < 2u || radix > 36u) { mblaze_panic("invalid radix"); }
    if (negative) {
        ptr += 1;
        len -= 1u;
        if (len != 0u && ptr[0] == '+') { return false; }
    }
    if (!mb_str_parse_u128_radix(ptr, len, radix, &mag) || mb_u128_cmp(mag, limit) > 0) { return false; }
    if (negative) { mag = mb_u128_sub(mb_u128_from_u64(0u), mag); }
    *out = mb_i128_from_u128(mag);
    return true;
}

static inline bool mb_str_parse_i128(const char *ptr, size_t len, MbI128 *out) {
    return mb_str_parse_i128_radix(ptr, len, 10u, out);
}

static inline double mb_f64_ceil(double x) {
    return -mb_f64_floor(-x);
}

static inline double mb_f64_sqrt(double x) {
    if (x < 0.0) { return mb_f64_from_bits(UINT64_C(0x7ff8000000000000)); }
    if (x == 0.0 || x != x || mb_f64_to_bits(x) == UINT64_C(0x7ff0000000000000)) { return x; }
    {
        uint64_t u = mb_f64_to_bits(x);
        bool subnormal = u < UINT64_C(0x0010000000000000);
        double g;
        int k;
        if (subnormal) {
            x *= 18014398509481984.0; /* 2^54 */
            u = mb_f64_to_bits(x);
        }
        u = (u >> 1) + UINT64_C(0x1FF8000000000000);
        memcpy(&g, &u, sizeof(g));
        for (k = 0; k < 6; k += 1) {
            g = 0.5 * (g + x / g);
        }
        return subnormal ? g * 7.450580596923828125e-9 : g; /* 2^-27 */
    }
}

static inline double mb_f64_ln(double x) {
    if (x == 0.0) { return mb_f64_from_bits(UINT64_C(0xfff0000000000000)); }
    if (x < 0.0) { return mb_f64_from_bits(UINT64_C(0x7ff8000000000000)); }
    if (x != x || mb_f64_to_bits(x) == UINT64_C(0x7ff0000000000000)) { return x; }
    {
        uint64_t u = mb_f64_to_bits(x);
        int exp_i = -1023;
        double m;
        double y;
        double y2;
        double term;
        double sum;
        int k;
        if (u < UINT64_C(0x0010000000000000)) {
            u = mb_f64_to_bits(x * 18014398509481984.0); /* 2^54 */
            exp_i -= 54;
        }
        exp_i += (int)((u >> 52) & UINT64_C(0x7FF));
        u = (u & UINT64_C(0x000FFFFFFFFFFFFF)) | UINT64_C(0x3FF0000000000000);
        memcpy(&m, &u, sizeof(m));
        if (m > 1.4142135623730951) {
            m *= 0.5;
            exp_i += 1;
        }
        y = (m - 1.0) / (m + 1.0);
        y2 = y * y;
        term = y;
        sum = y;
        for (k = 3; k <= 19; k += 2) {
            term *= y2;
            sum += term / (double)k;
        }
        return 2.0 * sum + (double)exp_i * 0.69314718055994530942;
    }
}

#endif /* MBLAZE_CORE_H */
