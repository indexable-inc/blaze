/*
 * Real-crate Rung-1 C99 runtime harness for mblaze.
 *
 * Links directly against object files produced by `mblaze --lib` from REAL
 * unmodified Blaze source files:
 *   - crates/blaze-mem/src/align.rs
 *   - crates/blaze-mem/src/racy.rs
 *   - crates/blaze-own/src/disjoint_ranges.rs
 *   - crates/blaze-own/src/xxhash.rs
 *   - crates/parser/src/line_break.rs
 *
 * Compiled with:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/tests/harness_rung1.c align.o disjoint_ranges.o xxhash.o -o harness_rung1
 */
#include "mblaze_rt.h"

/* ---- External ABI from crates/blaze-mem/src/align.rs ---- */
typedef struct Range__usize {
    size_t start;
    size_t end;
} Range__usize;

typedef struct Option__usize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} Option__usize;

extern size_t mb_fn_align_up(size_t x, size_t align);
extern Option__usize mb_fn_checked_align_up(size_t x, size_t align);
extern size_t mb_fn_align_down(size_t x, size_t align);
extern bool mb_fn_is_aligned(size_t x, size_t align);
extern size_t mb_fn_padding_for(size_t x, size_t align);
extern Range__usize mb_fn_align_range(Range__usize range, size_t align);
extern uint32_t mb_fn_align_up_u32(uint32_t x, uint32_t align);
extern uint64_t mb_fn_align_up_u64(uint64_t x, uint64_t align);

/* ---- External ABI from crates/blaze-own/src/disjoint_ranges.rs ---- */
typedef struct MbTuple2__u32__u32 {
    uint32_t _0;
    uint32_t _1;
} MbTuple2__u32__u32;

typedef struct MbSliceConst_MbTuple2__u32__u32 {
    const MbTuple2__u32__u32 *ptr;
    size_t len;
} MbSliceConst_MbTuple2__u32__u32;

typedef struct DisjointRanges {
    MbSliceConst_MbTuple2__u32__u32 _0;
} DisjointRanges;

typedef struct Option__DisjointRanges {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            DisjointRanges _0;
        } Some;
    } data;
} Option__DisjointRanges;

extern DisjointRanges DisjointRanges__empty(void);
extern Option__DisjointRanges DisjointRanges__try_from_sorted_disjoint(
    MbSliceConst_MbTuple2__u32__u32 slice
);
extern size_t DisjointRanges__len(DisjointRanges self);
extern bool DisjointRanges__is_empty(DisjointRanges self);
extern bool DisjointRanges__contains_point(DisjointRanges self, uint32_t point);
extern bool DisjointRanges__overlaps(DisjointRanges self, DisjointRanges other);

/* ---- External ABI from crates/blaze-own/src/xxhash.rs ---- */
typedef struct Xxh64 {
    uint64_t seed;
    uint64_t total_len;
    uint64_t v[4];
    uint8_t buf[32];
    size_t buf_len;
} Xxh64;

extern uint64_t mb_fn_xxhash64_slice(MbSliceConst_u8 data, uint64_t seed);
extern uint64_t mb_fn_xxh64(MbSliceConst_u8 bytes, uint64_t seed);
extern Xxh64 Xxh64__new(uint64_t seed);
extern Xxh64 *Xxh64__update(Xxh64 *self, MbSliceConst_u8 bytes);
extern uint64_t Xxh64__finish(const Xxh64 *self);

/* ---- External ABI from crates/blaze-mem/src/racy.rs ---- */
extern void mb_fn_copy_out(const uint8_t *from, MbSlice_u8 out);
extern void mb_fn_copy_in(uint8_t *to, MbSliceConst_u8 bytes);
extern void mb_fn_zero(uint8_t *to, size_t len);

/* ---- External ABI from crates/parser/src/line_break.rs ---- */
typedef struct Option__str {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbStrSlice _0;
        } Some;
    } data;
} Option__str;

typedef struct MbClosure_2 {
    Option__str rest;
} MbClosure_2;

typedef struct Option__MbClosure_2 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            MbClosure_2 _0;
        } Some;
    } data;
} Option__MbClosure_2;

extern Option__usize mb_fn_line_break__line_break_len(MbSliceConst_u8 rest);
extern bool mb_fn_line_break__is_bare_cr(MbSliceConst_u8 rest);
extern bool mb_fn_line_break__has_bare_cr(MbSliceConst_u8 text, Range__usize range);
extern bool mb_fn_line_break__has_cr(MbSliceConst_u8 text);
extern MbClosure_2 mb_fn_line_break__without_break_crs(MbStrSlice text);
extern MbStrSlice mb_fn_line_break__line_comment_text(MbStrSlice token, bool followed_by_lf);
extern Option__MbClosure_2 mb_fn_line_break__doc_comment_value(MbStrSlice token, bool followed_by_lf);

#define CHECK(cond, msg)                                                           \
    do {                                                                           \
        if (!(cond)) {                                                             \
            fprintf(stderr, "HARNESS FAIL at %s:%d: %s\n", __FILE__, __LINE__, msg); \
            return 1;                                                              \
        }                                                                          \
    } while (0)

static MbSliceConst_u8 make_u8_slice(const uint8_t *p, size_t n) {
    MbSliceConst_u8 s;
    s.ptr = p;
    s.len = n;
    return s;
}

static uint64_t stream_xxh64(const uint8_t *data, size_t len, uint64_t seed, size_t chunk) {
    Xxh64 h = Xxh64__new(seed);
    size_t pos = 0u;
    size_t step = (chunk > 0u) ? chunk : 1u;
    while (pos < len) {
        size_t rem = len - pos;
        size_t take = (rem < step) ? rem : step;
        (void)Xxh64__update(&h, make_u8_slice(data + pos, take));
        pos += take;
    }
    return Xxh64__finish(&h);
}

static int test_align(void) {
    Option__usize opt;
    Range__usize r_in;
    Range__usize r_out;

    CHECK(mb_fn_align_up(0u, 8u) == 0u, "align_up(0, 8)");
    CHECK(mb_fn_align_up(1u, 8u) == 8u, "align_up(1, 8)");
    CHECK(mb_fn_align_up(8u, 8u) == 8u, "align_up(8, 8)");
    CHECK(mb_fn_align_up(13u, 16u) == 16u, "align_up(13, 16)");
    CHECK(mb_fn_align_up(4097u, 4096u) == 8192u, "align_up(4097, 4096)");

    opt = mb_fn_checked_align_up(17u, 16u);
    CHECK(opt.tag == 1u && opt.data.Some._0 == 32u, "checked_align_up(17, 16)");
    opt = mb_fn_checked_align_up((size_t)(~(size_t)0u), 16u);
    CHECK(opt.tag == 0u, "checked_align_up overflow -> None");

    CHECK(mb_fn_align_down(15u, 8u) == 8u, "align_down(15, 8)");
    CHECK(mb_fn_align_down(16u, 8u) == 16u, "align_down(16, 8)");
    CHECK(mb_fn_is_aligned(64u, 16u), "is_aligned(64, 16)");
    CHECK(!mb_fn_is_aligned(65u, 16u), "!is_aligned(65, 16)");
    CHECK(mb_fn_padding_for(13u, 16u) == 3u, "padding_for(13, 16)");
    CHECK(mb_fn_padding_for(16u, 16u) == 0u, "padding_for(16, 16)");

    r_in.start = 13u;
    r_in.end = 35u;
    r_out = mb_fn_align_range(r_in, 16u);
    CHECK(r_out.start == 0u && r_out.end == 48u, "align_range(13..35, 16) == 0..48");

    CHECK(mb_fn_align_up_u32(9u, 8u) == 16u, "align_up_u32(9, 8)");
    CHECK(mb_fn_align_up_u64(100ULL, 64ULL) == 128ULL, "align_up_u64(100, 64)");
    return 0;
}

static int test_disjoint_ranges(void) {
    MbTuple2__u32__u32 valid_a[3] = { { 10u, 20u }, { 30u, 40u }, { 100u, 120u } };
    MbTuple2__u32__u32 valid_b[2] = { { 21u, 29u }, { 41u, 99u } };
    MbTuple2__u32__u32 valid_c[2] = { { 1u, 5u }, { 35u, 50u } };
    MbTuple2__u32__u32 invalid_overlap[2] = { { 10u, 25u }, { 20u, 30u } };
    MbTuple2__u32__u32 invalid_empty[1] = { { 5u, 4u } };
    MbSliceConst_MbTuple2__u32__u32 sl;
    Option__DisjointRanges opt_a;
    Option__DisjointRanges opt_b;
    Option__DisjointRanges opt_c;
    Option__DisjointRanges opt_bad;
    DisjointRanges empty_r = DisjointRanges__empty();
    DisjointRanges a;
    DisjointRanges b;
    DisjointRanges c;

    CHECK(DisjointRanges__is_empty(empty_r), "empty is_empty");
    CHECK(DisjointRanges__len(empty_r) == 0u, "empty len == 0");

    sl.ptr = valid_a;
    sl.len = 3u;
    opt_a = DisjointRanges__try_from_sorted_disjoint(sl);
    CHECK(opt_a.tag == 1u, "valid_a accepted");
    a = opt_a.data.Some._0;
    CHECK(DisjointRanges__len(a) == 3u, "valid_a len == 3");
    CHECK(DisjointRanges__contains_point(a, 10u), "contains 10");
    CHECK(DisjointRanges__contains_point(a, 20u), "contains 20 (inclusive)");
    CHECK(!DisjointRanges__contains_point(a, 25u), "!contains 25");
    CHECK(DisjointRanges__contains_point(a, 115u), "contains 115");

    sl.ptr = valid_b;
    sl.len = 2u;
    opt_b = DisjointRanges__try_from_sorted_disjoint(sl);
    CHECK(opt_b.tag == 1u, "valid_b accepted");
    b = opt_b.data.Some._0;
    CHECK(!DisjointRanges__overlaps(a, b), "a and b are disjoint");

    sl.ptr = valid_c;
    sl.len = 2u;
    opt_c = DisjointRanges__try_from_sorted_disjoint(sl);
    CHECK(opt_c.tag == 1u, "valid_c accepted");
    c = opt_c.data.Some._0;
    CHECK(DisjointRanges__overlaps(a, c), "a and c overlap at [35,40]");

    sl.ptr = invalid_overlap;
    sl.len = 2u;
    opt_bad = DisjointRanges__try_from_sorted_disjoint(sl);
    CHECK(opt_bad.tag == 0u, "overlapping input rejected");

    sl.ptr = invalid_empty;
    sl.len = 1u;
    opt_bad = DisjointRanges__try_from_sorted_disjoint(sl);
    CHECK(opt_bad.tag == 0u, "inverted range rejected");

    return 0;
}

static int test_xxhash64(void) {
    static const uint64_t PRIME64_1 = 0x9E3779B185EBCA87ULL;
    const uint8_t empty_buf[1] = { 0u };
    const uint8_t a_buf[1] = { (uint8_t)'a' };
    const uint8_t hello_buf[5] = { (uint8_t)'h', (uint8_t)'e', (uint8_t)'l', (uint8_t)'l', (uint8_t)'o' };
    const uint8_t zstd_buf[17] = {
        'h','e','l','l','o',' ','z','s','t','d',' ','w','o','r','l','d','!'
    };
    uint8_t rle_4k[4096];
    uint8_t pat[1008];
    size_t i;
    const size_t chunks[5] = { 1u, 7u, 31u, 32u, 64u };
    const size_t lens[6] = { 0u, 7u, 31u, 32u, 33u, 1000u };
    size_t li;
    size_t ci;

    memset(rle_4k, (int)'A', sizeof(rle_4k));
    for (i = 0u; i < sizeof(pat); i += 1u) {
        pat[i] = (uint8_t)((i * 31u + 7u) & 0xFFu);
    }

    CHECK(mb_fn_xxhash64_slice(make_u8_slice(empty_buf, 0u), 0ULL) == 0xEF46DB3751D8E999ULL, "xxh64('', 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(empty_buf, 0u), 2654435761ULL) == 0xAC75FDA2929B17EFULL, "xxh64('', seed)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(a_buf, 1u), 0ULL) == 0xD24EC4F1A98C6E5BULL, "xxh64('a', 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(hello_buf, 5u), 0ULL) == 0x26C7827D889F6DA3ULL, "xxh64('hello', 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(hello_buf, 5u), 0x123456789ABCDEF0ULL) == 0xF9D3F0970DAB1E3EULL, "xxh64('hello', seed)");

    /* RFC 8878 zstd content checksum cross-checks */
    CHECK((mb_fn_xxhash64_slice(make_u8_slice(zstd_buf, 17u), 0ULL) & 0xFFFFFFFFULL) == 0xB60C1CA5ULL, "RFC 8878 hello zstd world!");
    CHECK((mb_fn_xxhash64_slice(make_u8_slice(rle_4k, 4096u), 0ULL) & 0xFFFFFFFFULL) == 0x6D2B58C3ULL, "RFC 8878 4K RLE");

    /* Exact stripe boundary vectors: 31B, 32B, 33B, 64B, 1000B */
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 31u), 0ULL) == 0x4A74F3A1A39AD4A1ULL, "xxh64(pat[..31], 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 31u), PRIME64_1) == 0x659EC2B1252D56F5ULL, "xxh64(pat[..31], P1)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 32u), 0ULL) == 0x8D57D6A4671CC43DULL, "xxh64(pat[..32], 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 32u), PRIME64_1) == 0xF113D2457128CF6DULL, "xxh64(pat[..32], P1)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 33u), 0ULL) == 0x62C9FD21ED857664ULL, "xxh64(pat[..33], 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 33u), PRIME64_1) == 0x84575B860242FE41ULL, "xxh64(pat[..33], P1)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 64u), 0ULL) == 0x7BBABBC45729D17EULL, "xxh64(pat[..64], 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 64u), PRIME64_1) == 0xEA2D5E8A98BEC153ULL, "xxh64(pat[..64], P1)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 1000u), 0ULL) == 0x99594F4828043D35ULL, "xxh64(pat[..1000], 0)");
    CHECK(mb_fn_xxhash64_slice(make_u8_slice(pat, 1000u), PRIME64_1) == 0xD79C60B94F81CBF0ULL, "xxh64(pat[..1000], P1)");

    /* Streaming agreement across unaligned offsets and chunk sizes */
    for (li = 0u; li < 6u; li += 1u) {
        size_t len = lens[li];
        size_t align_off;
        for (align_off = 0u; align_off < 8u; align_off += 1u) {
            uint64_t oneshot = mb_fn_xxhash64_slice(make_u8_slice(pat + align_off, len), PRIME64_1);
            CHECK(mb_fn_xxh64(make_u8_slice(pat + align_off, len), PRIME64_1) == oneshot, "xxh64 == xxhash64_slice");
            for (ci = 0u; ci < 5u; ci += 1u) {
                uint64_t streamed = stream_xxh64(pat + align_off, len, PRIME64_1, chunks[ci]);
                CHECK(streamed == oneshot, "streaming Xxh64 matches oneshot");
            }
        }
    }
    return 0;
}

static int test_racy(void) {
    uint8_t src[96];
    uint8_t mid[96];
    uint8_t dst[96];
    const size_t lens[9] = { 0u, 1u, 7u, 8u, 9u, 15u, 16u, 33u, 73u };
    size_t li;
    size_t off;
    size_t i;

    for (i = 0u; i < sizeof(src); i += 1u) {
        src[i] = (uint8_t)((i * 17u + 3u) & 0xFFu);
    }

    for (li = 0u; li < 9u; li += 1u) {
        size_t len = lens[li];
        for (off = 0u; off < 8u; off += 1u) {
            MbSlice_u8 out_sl;
            memset(mid, 0xAA, sizeof(mid));
            memset(dst, 0x55, sizeof(dst));

            mb_fn_copy_in(mid + off, make_u8_slice(src + off, len));
            out_sl.ptr = dst + off;
            out_sl.len = len;
            mb_fn_copy_out(mid + off, out_sl);
            if (len > 0u) {
                CHECK(memcmp(src + off, dst + off, len) == 0, "racy copy_in + copy_out roundtrip");
            }
            CHECK(mid[off + len] == 0xAAu, "racy copy_in no right-edge overwrite");
            if (off > 0u) {
                CHECK(mid[off - 1u] == 0xAAu, "racy copy_in no left-edge overwrite");
            }

            mb_fn_zero(mid + off, len);
            for (i = 0u; i < len; i += 1u) {
                CHECK(mid[off + i] == 0u, "racy zero cleared byte");
            }
            CHECK(mid[off + len] == 0xAAu, "racy zero no right-edge overwrite");
        }
    }
    return 0;
}

static MbStrSlice make_str_slice(const char *s) {
    MbStrSlice sl;
    sl.ptr = s;
    sl.len = strlen(s);
    return sl;
}

static int test_line_break(void) {
    const uint8_t lf[2] = { (uint8_t)'\n', (uint8_t)'x' };
    const uint8_t crlf[3] = { (uint8_t)'\r', (uint8_t)'\n', (uint8_t)'x' };
    const uint8_t bare_cr[2] = { (uint8_t)'\r', (uint8_t)'x' };
    const uint8_t single_cr[1] = { (uint8_t)'\r' };
    const uint8_t plain[4] = { (uint8_t)'a', (uint8_t)'b', (uint8_t)'c', (uint8_t)'d' };
    const uint8_t mixed[6] = { (uint8_t)'a', (uint8_t)'\r', (uint8_t)'\n', (uint8_t)'b', (uint8_t)'\r', (uint8_t)'c' };
    Option__usize opt;
    Range__usize rng;
    MbStrSlice comm;
    Option__MbClosure_2 doc_opt;

    opt = mb_fn_line_break__line_break_len(make_u8_slice(lf, 2u));
    CHECK(opt.tag == 1u && opt.data.Some._0 == 1u, "line_break_len(LF) == Some(1)");
    opt = mb_fn_line_break__line_break_len(make_u8_slice(crlf, 3u));
    CHECK(opt.tag == 1u && opt.data.Some._0 == 2u, "line_break_len(CRLF) == Some(2)");
    opt = mb_fn_line_break__line_break_len(make_u8_slice(bare_cr, 2u));
    CHECK(opt.tag == 0u, "line_break_len(bare CR) == None");
    opt = mb_fn_line_break__line_break_len(make_u8_slice(plain, 0u));
    CHECK(opt.tag == 0u, "line_break_len(empty) == None");

    CHECK(mb_fn_line_break__is_bare_cr(make_u8_slice(bare_cr, 2u)), "is_bare_cr('\\rx') == true");
    CHECK(mb_fn_line_break__is_bare_cr(make_u8_slice(single_cr, 1u)), "is_bare_cr('\\r') == true");
    CHECK(!mb_fn_line_break__is_bare_cr(make_u8_slice(crlf, 3u)), "is_bare_cr('\\r\\nx') == false");
    CHECK(!mb_fn_line_break__is_bare_cr(make_u8_slice(plain, 4u)), "is_bare_cr('abcd') == false");

    CHECK(mb_fn_line_break__has_cr(make_u8_slice(crlf, 3u)), "has_cr(crlf) == true");
    CHECK(!mb_fn_line_break__has_cr(make_u8_slice(plain, 4u)), "has_cr(plain) == false");

    rng.start = 0u;
    rng.end = 3u;
    CHECK(!mb_fn_line_break__has_bare_cr(make_u8_slice(mixed, 6u), rng), "has_bare_cr(a\\r\\n) == false");
    rng.start = 0u;
    rng.end = 2u;
    CHECK(!mb_fn_line_break__has_bare_cr(make_u8_slice(mixed, 6u), rng), "has_bare_cr(a\\r before \\n) == false");
    rng.start = 0u;
    rng.end = 6u;
    CHECK(mb_fn_line_break__has_bare_cr(make_u8_slice(mixed, 6u), rng), "has_bare_cr(mixed with bare \\r) == true");

    comm = mb_fn_line_break__line_comment_text(make_str_slice("// hi\r"), true);
    CHECK(comm.len == 5u && memcmp(comm.ptr, "// hi", 5u) == 0, "line_comment_text strips CR before LF");
    comm = mb_fn_line_break__line_comment_text(make_str_slice("// hi\r"), false);
    CHECK(comm.len == 6u && memcmp(comm.ptr, "// hi\r", 6u) == 0, "line_comment_text keeps bare CR");

    doc_opt = mb_fn_line_break__doc_comment_value(make_str_slice("/// hello\r"), true);
    CHECK(doc_opt.tag == 1u && doc_opt.data.Some._0.rest.tag == 1u &&
          doc_opt.data.Some._0.rest.data.Some._0.len == 6u &&
          memcmp(doc_opt.data.Some._0.rest.data.Some._0.ptr, " hello", 6u) == 0,
          "doc_comment_value('/// hello\\r', true)");
    doc_opt = mb_fn_line_break__doc_comment_value(make_str_slice("/** hi */"), false);
    CHECK(doc_opt.tag == 1u && doc_opt.data.Some._0.rest.tag == 1u &&
          doc_opt.data.Some._0.rest.data.Some._0.len == 4u &&
          memcmp(doc_opt.data.Some._0.rest.data.Some._0.ptr, " hi ", 4u) == 0,
          "doc_comment_value('/** hi */', false)");
    doc_opt = mb_fn_line_break__doc_comment_value(make_str_slice("/*"), false);
    CHECK(doc_opt.tag == 0u, "doc_comment_value('/*', false) == None");
    return 0;
}

int main(void) {
    if (test_align() != 0) {
        return 1;
    }
    if (test_disjoint_ranges() != 0) {
        return 1;
    }
    if (test_xxhash64() != 0) {
        return 1;
    }
    if (test_racy() != 0) {
        return 1;
    }
    if (test_line_break() != 0) {
        return 1;
    }
    printf("RUNG1_HARNESS_OK: align + racy + disjoint_ranges + xxhash64 (RFC 8878 + streaming) + parser/line_break\n");
    return 0;
}
