#ifndef MBLAZE_CORE_H
#define MBLAZE_CORE_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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

static MbTestPanicState mb_test_panic_state;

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
    out->lo = au.lo + b.lo;
    out->hi = (int64_t)(au.hi + b.hi + (out->lo < au.lo ? UINT64_C(1) : UINT64_C(0)));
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
    d.secs = secs + (uint64_t)(nanos / UINT32_C(1000000000));
    d.nanos = nanos % UINT32_C(1000000000);
    return d;
}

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

static inline MbEscapeDebug mb_char_escape_debug(uint32_t c) {
    MbEscapeDebug e;
    e.pos = 0u;
    e.len = 0u;
    if (c == (uint32_t)'\t') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'t'; e.len = 2u; }
    else if (c == (uint32_t)'\r') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'r'; e.len = 2u; }
    else if (c == (uint32_t)'\n') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'n'; e.len = 2u; }
    else if (c == (uint32_t)'\\') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'\\'; e.len = 2u; }
    else if (c == (uint32_t)'\'') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'\''; e.len = 2u; }
    else if (c == (uint32_t)'"') { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'"'; e.len = 2u; }
    else if (c == 0u) { e.buf[0] = (uint32_t)'\\'; e.buf[1] = (uint32_t)'0'; e.len = 2u; }
    else if (c >= 0x20u && c <= 0x7Eu) { e.buf[0] = c; e.len = 1u; }
    else if (c > 0x7Fu && (c < 0x80u || c > 0x9Fu)) { e.buf[0] = c; e.len = 1u; }
    else {
        static const char HEX[17] = "0123456789abcdef";
        uint32_t digits[8];
        size_t nd = 0u;
        uint32_t v = c;
        size_t di;
        e.buf[e.len++] = (uint32_t)'\\';
        e.buf[e.len++] = (uint32_t)'u';
        e.buf[e.len++] = (uint32_t)'{';
        do { digits[nd++] = v & 0xFu; v >>= 4u; } while (v != 0u);
        for (di = nd; di > 0u; di -= 1u) {
            e.buf[e.len++] = (uint32_t)(unsigned char)HEX[digits[di - 1u]];
        }
        e.buf[e.len++] = (uint32_t)'}';
    }
    return e;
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
typedef struct MbFmtArguments { uint8_t _zst; } MbFmtArguments;
typedef struct MbRangeFull { uint8_t _zst; } MbRangeFull;
typedef struct MbTryFromIntError { uint8_t _zst; } MbTryFromIntError;
typedef struct MbTypeId { uint64_t hash; } MbTypeId;
static inline MbTypeId MbTypeId__from_hash(uint64_t h) { MbTypeId t; t.hash = h; return t; }
typedef struct MbCStr { const char *ptr; size_t len; } MbCStr;
static inline const char *MbCStr__as_ptr(MbCStr s) { return s.ptr; }
typedef struct MbSimdMask { uint64_t bits; } MbSimdMask;
static inline uint64_t MbSimdMask__to_bitmask(MbSimdMask m) { return m.bits; }
typedef struct MbString {
    char *ptr;
    size_t len;
    size_t cap;
} MbString;
typedef struct MbUtf8Chunks {
    const uint8_t *ptr;
    size_t len;
} MbUtf8Chunks;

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
typedef struct MbAtomicIsize { ptrdiff_t val; } MbAtomicIsize;
typedef struct MbAtomicBool { bool val; } MbAtomicBool;

static inline MbAtomicU8 MbAtomicU8__new(uint8_t v) { MbAtomicU8 a; a.val = v; return a; }
static inline uint8_t MbAtomicU8__load(const MbAtomicU8 *a) { return a->val; }
static inline void MbAtomicU8__store(const MbAtomicU8 *a, uint8_t v) { ((MbAtomicU8 *)(uintptr_t)a)->val = v; }
static inline uint8_t MbAtomicU8__fetch_add(const MbAtomicU8 *a, uint8_t v) { MbAtomicU8 *m = (MbAtomicU8 *)(uintptr_t)a; uint8_t o = m->val; m->val = (uint8_t)(o + v); return o; }
static inline uint8_t MbAtomicU8__fetch_sub(const MbAtomicU8 *a, uint8_t v) { MbAtomicU8 *m = (MbAtomicU8 *)(uintptr_t)a; uint8_t o = m->val; m->val = (uint8_t)(o - v); return o; }
static inline uint8_t MbAtomicU8__swap(const MbAtomicU8 *a, uint8_t v) { MbAtomicU8 *m = (MbAtomicU8 *)(uintptr_t)a; uint8_t o = m->val; m->val = v; return o; }

static inline MbAtomicU32 MbAtomicU32__new(uint32_t v) { MbAtomicU32 a; a.val = v; return a; }
static inline uint32_t MbAtomicU32__load(const MbAtomicU32 *a) { return a->val; }
static inline void MbAtomicU32__store(const MbAtomicU32 *a, uint32_t v) { ((MbAtomicU32 *)(uintptr_t)a)->val = v; }
static inline uint32_t MbAtomicU32__fetch_add(const MbAtomicU32 *a, uint32_t v) { MbAtomicU32 *m = (MbAtomicU32 *)(uintptr_t)a; uint32_t o = m->val; m->val = o + v; return o; }
static inline uint32_t MbAtomicU32__fetch_sub(const MbAtomicU32 *a, uint32_t v) { MbAtomicU32 *m = (MbAtomicU32 *)(uintptr_t)a; uint32_t o = m->val; m->val = o - v; return o; }
static inline uint32_t MbAtomicU32__swap(const MbAtomicU32 *a, uint32_t v) { MbAtomicU32 *m = (MbAtomicU32 *)(uintptr_t)a; uint32_t o = m->val; m->val = v; return o; }

static inline MbAtomicU64 MbAtomicU64__new(uint64_t v) { MbAtomicU64 a; a.val = v; return a; }
static inline uint64_t MbAtomicU64__load(const MbAtomicU64 *a) { return a->val; }
static inline void MbAtomicU64__store(const MbAtomicU64 *a, uint64_t v) { ((MbAtomicU64 *)(uintptr_t)a)->val = v; }
static inline uint64_t MbAtomicU64__fetch_add(const MbAtomicU64 *a, uint64_t v) { MbAtomicU64 *m = (MbAtomicU64 *)(uintptr_t)a; uint64_t o = m->val; m->val = o + v; return o; }
static inline uint64_t MbAtomicU64__fetch_sub(const MbAtomicU64 *a, uint64_t v) { MbAtomicU64 *m = (MbAtomicU64 *)(uintptr_t)a; uint64_t o = m->val; m->val = o - v; return o; }
static inline uint64_t MbAtomicU64__swap(const MbAtomicU64 *a, uint64_t v) { MbAtomicU64 *m = (MbAtomicU64 *)(uintptr_t)a; uint64_t o = m->val; m->val = v; return o; }

static inline MbAtomicUsize MbAtomicUsize__new(size_t v) { MbAtomicUsize a; a.val = v; return a; }
static inline size_t MbAtomicUsize__load(const MbAtomicUsize *a) { return a->val; }
static inline void MbAtomicUsize__store(const MbAtomicUsize *a, size_t v) { ((MbAtomicUsize *)(uintptr_t)a)->val = v; }
static inline size_t MbAtomicUsize__fetch_add(const MbAtomicUsize *a, size_t v) { MbAtomicUsize *m = (MbAtomicUsize *)(uintptr_t)a; size_t o = m->val; m->val = o + v; return o; }
static inline size_t MbAtomicUsize__fetch_sub(const MbAtomicUsize *a, size_t v) { MbAtomicUsize *m = (MbAtomicUsize *)(uintptr_t)a; size_t o = m->val; m->val = o - v; return o; }
static inline size_t MbAtomicUsize__swap(const MbAtomicUsize *a, size_t v) { MbAtomicUsize *m = (MbAtomicUsize *)(uintptr_t)a; size_t o = m->val; m->val = v; return o; }

static inline MbAtomicIsize MbAtomicIsize__new(ptrdiff_t v) { MbAtomicIsize a; a.val = v; return a; }
static inline ptrdiff_t MbAtomicIsize__load(const MbAtomicIsize *a) { return a->val; }
static inline void MbAtomicIsize__store(const MbAtomicIsize *a, ptrdiff_t v) { ((MbAtomicIsize *)(uintptr_t)a)->val = v; }
static inline ptrdiff_t MbAtomicIsize__fetch_add(const MbAtomicIsize *a, ptrdiff_t v) { MbAtomicIsize *m = (MbAtomicIsize *)(uintptr_t)a; ptrdiff_t o = m->val; m->val = o + v; return o; }
static inline ptrdiff_t MbAtomicIsize__fetch_sub(const MbAtomicIsize *a, ptrdiff_t v) { MbAtomicIsize *m = (MbAtomicIsize *)(uintptr_t)a; ptrdiff_t o = m->val; m->val = o - v; return o; }
static inline ptrdiff_t MbAtomicIsize__swap(const MbAtomicIsize *a, ptrdiff_t v) { MbAtomicIsize *m = (MbAtomicIsize *)(uintptr_t)a; ptrdiff_t o = m->val; m->val = v; return o; }

static inline MbAtomicBool MbAtomicBool__new(bool v) { MbAtomicBool a; a.val = v; return a; }
static inline bool MbAtomicBool__load(const MbAtomicBool *a) { return a->val; }
static inline void MbAtomicBool__store(const MbAtomicBool *a, bool v) { ((MbAtomicBool *)(uintptr_t)a)->val = v; }
static inline bool MbAtomicBool__swap(const MbAtomicBool *a, bool v) { MbAtomicBool *m = (MbAtomicBool *)(uintptr_t)a; bool o = m->val; m->val = v; return o; }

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

static inline double mb_f64_min(double a, double b) { return a < b ? a : b; }
static inline double mb_f64_max(double a, double b) { return a > b ? a : b; }
static inline double mb_f64_abs(double a) { return a < 0.0 ? -a : a; }

static inline bool mb_str_parse_f64(const char *ptr, size_t len, double *out) {
    char buf[128];
    char *end = NULL;
    double v;
    if (len == 0u || len >= sizeof(buf)) { return false; }
    memcpy(buf, ptr, len);
    buf[len] = '\0';
    v = strtod(buf, &end);
    if (end != buf + len) { return false; }
    *out = v;
    return true;
}

static inline bool mb_str_parse_f32(const char *ptr, size_t len, float *out) {
    double v = 0.0;
    if (!mb_str_parse_f64(ptr, len, &v)) { return false; }
    *out = (float)v;
    return true;
}

static inline bool mb_str_parse_u64(const char *ptr, size_t len, uint64_t *out) {
    uint64_t acc = 0u;
    size_t i;
    if (len == 0u) { return false; }
    for (i = 0u; i < len; i += 1u) {
        uint8_t c = (uint8_t)ptr[i];
        uint64_t d;
        if (c < (uint8_t)'0' || c > (uint8_t)'9') { return false; }
        d = (uint64_t)(c - (uint8_t)'0');
        if (acc > (UINT64_MAX - d) / UINT64_C(10)) { return false; }
        acc = acc * UINT64_C(10) + d;
    }
    *out = acc;
    return true;
}

static inline bool mb_str_parse_i64(const char *ptr, size_t len, int64_t *out) {
    bool neg = false;
    size_t i = 0u;
    uint64_t acc = 0u;
    if (len == 0u) { return false; }
    if (ptr[0] == '-') { neg = true; i = 1u; }
    else if (ptr[0] == '+') { i = 1u; }
    if (i >= len) { return false; }
    if (!mb_str_parse_u64(ptr + i, len - i, &acc)) { return false; }
    if (neg) {
        if (acc > (UINT64_C(1) << 63)) { return false; }
        *out = (acc == (UINT64_C(1) << 63)) ? INT64_MIN : -(int64_t)acc;
    } else {
        if (acc > (uint64_t)INT64_MAX) { return false; }
        *out = (int64_t)acc;
    }
    return true;
}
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

#if !defined(MBLAZE_INTRINSICS_H) && !defined(MBLAZE_CORE_NO_SIGNED_UNALIGNED)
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
#endif /* !MBLAZE_INTRINSICS_H && !MBLAZE_CORE_NO_SIGNED_UNALIGNED */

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
            memcpy(stack_tmp, base + i * elem_size, elem_size);
            while (j > lo && cmp(base + (j - 1u) * elem_size, stack_tmp, ctx) > 0) {
                j -= 1u;
            }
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
    memcpy(b->ptr + b->len, data, len);
    b->len += len;
    return true;
}

static inline bool mb_fmt_u64(MbFmtBuf *b, uint64_t val) {
    uint8_t digits[20];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(val % 10ULL));
        val /= 10ULL;
    } while (val != 0ULL);
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_i64(MbFmtBuf *b, int64_t val) {
    uint8_t digits[21];
    size_t pos = sizeof(digits);
    bool neg = (val < 0);
    uint64_t mag = neg ? ((uint64_t)0u - (uint64_t)val) : (uint64_t)val;
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(mag % 10ULL));
        mag /= 10ULL;
    } while (mag != 0ULL);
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

    limbs[0] = (uint32_t)(val.hi >> 32u);
    limbs[1] = (uint32_t)(val.hi & 0xFFFFFFFFULL);
    limbs[2] = (uint32_t)(val.lo >> 32u);
    limbs[3] = (uint32_t)(val.lo & 0xFFFFFFFFULL);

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
    } while (val.hi != 0ULL || val.lo != 0ULL);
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
    } while (mag.hi != 0ULL || mag.lo != 0ULL);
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
    } while (val != 0ULL);
    return mb_fmt_write_bytes(b, digits + pos, sizeof(digits) - pos);
}

static inline bool mb_fmt_hex_lower(MbFmtBuf *b, uint64_t val) {
    return mb_fmt_hex_impl(b, val, "0123456789abcdef");
}

static inline bool mb_fmt_hex_upper(MbFmtBuf *b, uint64_t val) {
    return mb_fmt_hex_impl(b, val, "0123456789ABCDEF");
}

static inline bool mb_fmt_bin(MbFmtBuf *b, uint64_t val) {
    uint8_t digits[64];
    size_t pos = sizeof(digits);
    do {
        pos -= 1u;
        digits[pos] = (uint8_t)((uint32_t)'0' + (uint32_t)(val & 1ULL));
        val >>= 1u;
    } while (val != 0ULL);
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

static inline double mb_f64_ceil(double x) {
    if (x != x || x >= 4503599627370496.0 || x <= -4503599627370496.0) { return x; }
    {
        int64_t i = (int64_t)x;
        double d = (double)i;
        return (x > d) ? (d + 1.0) : d;
    }
}

static inline double mb_f64_sqrt(double x) {
    if (x <= 0.0 || x != x) { return (x == 0.0) ? 0.0 : (0.0 / 0.0); }
    {
        uint64_t u = 0u;
        double g;
        int k;
        memcpy(&u, &x, sizeof(u));
        u = (u >> 1) + UINT64_C(0x1FF8000000000000);
        memcpy(&g, &u, sizeof(g));
        for (k = 0; k < 6; k += 1) {
            g = 0.5 * (g + x / g);
        }
        return g;
    }
}

static inline double mb_f64_ln(double x) {
    if (x <= 0.0 || x != x) { return (x == 0.0) ? (-1.0 / 0.0) : (0.0 / 0.0); }
    {
        uint64_t u = 0u;
        int exp_i;
        double m;
        double y;
        double y2;
        double term;
        double sum;
        int k;
        memcpy(&u, &x, sizeof(u));
        exp_i = (int)((u >> 52) & UINT64_C(0x7FF)) - 1023;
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
