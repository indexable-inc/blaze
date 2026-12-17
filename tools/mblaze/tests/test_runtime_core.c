/*
 * test_runtime_core.c — Comprehensive strict ISO C99 + ASan/UBSan test suite
 * for tools/mblaze/runtime/mblaze_core.h.
 *
 * Build & run (both -O2 and -O0):
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/tests/test_runtime_core.c -o /tmp/test_runtime_core && /tmp/test_runtime_core
 *   cc -std=c99 -O0 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/tests/test_runtime_core.c -o /tmp/test_runtime_core && /tmp/test_runtime_core
 */

#define MBLAZE_TEST_CATCH_PANIC
#include "mblaze_core.h"

static uint64_t g_checks = 0ULL;

static void check_fail(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "FAIL: %s at %s:%d\n", expr, file, line);
    abort();
}

#define CHECK(cond)                                                            \
    do {                                                                       \
        g_checks += 1ULL;                                                      \
        if (!(cond)) {                                                         \
            check_fail(#cond, __FILE__, __LINE__);                             \
        }                                                                      \
    } while (0)

#define CHECK_PANICS(code_block)                                               \
    do {                                                                       \
        bool mb_did_panic_ = false;                                            \
        MBLAZE_TEST_EXPECT_PANIC(&mb_did_panic_, code_block);                  \
        CHECK(mb_did_panic_);                                                  \
    } while (0)

static bool str_eq_cstr(MbStr s, const char *lit) {
    return mb_str_eq(s, mb_str_from_cstr(lit));
}

/* -------------------------------------------------------------------------
 * 1. Canonical slice & str fat pointers + MbOrdering + panic hooks
 * ------------------------------------------------------------------------- */

static void test_fat_pointers_and_panics(void) {
    uint8_t buf[4] = { 10u, 20u, 30u, 40u };
    MbSlice s_empty = mb_slice_empty();
    MbSliceMut sm_empty = mb_slice_mut_empty();
    MbSliceMut sm = mb_slice_mut_from_raw(buf, 4u);
    MbSlice s = mb_slice_mut_as_const(sm);
    MbStr st_empty = mb_str_empty();
    MbStr st_null = mb_str_from_cstr(NULL);
    MbStr st_hi = mb_str_from_cstr("hello");

    CHECK(s_empty.ptr == NULL && s_empty.len == 0u && mb_slice_is_empty(s_empty));
    CHECK(sm_empty.ptr == NULL && sm_empty.len == 0u);
    CHECK(s.ptr == buf && s.len == 4u && !mb_slice_is_empty(s));
    CHECK(st_empty.ptr == NULL && st_empty.len == 0u && mb_str_is_empty(st_empty));
    CHECK(st_null.ptr == NULL && st_null.len == 0u && mb_str_is_empty(st_null));
    CHECK(st_hi.len == 5u && !mb_str_is_empty(st_hi));
    CHECK(mb_str_as_bytes(st_hi).ptr == st_hi.ptr && mb_str_as_bytes(st_hi).len == 5u);

    CHECK((int)MB_ORD_LESS == -1);
    CHECK((int)MB_ORD_EQUAL == 0);
    CHECK((int)MB_ORD_GREATER == 1);

    /* Non-panicking assert */
    mblaze_assert(1 + 1 == 2, "math broken");

    /* Panic hook catches mblaze_panic, mblaze_panic_bounds, mblaze_assert, mblaze_unreachable */
    CHECK_PANICS({ mblaze_panic("custom panic message"); });
    CHECK(strcmp(mb_test_panic_state.msg, "custom panic message") == 0);
    CHECK(mb_test_panic_state.line > 0u);

    CHECK_PANICS({ mblaze_panic_bounds(9u, 4u); });
    CHECK(strstr(mb_test_panic_state.msg, "index 9 >= len 4") != NULL);

    CHECK_PANICS({ mblaze_assert(false, "assert triggered"); });
    CHECK(strcmp(mb_test_panic_state.msg, "assert triggered") == 0);

    CHECK_PANICS({ mblaze_unreachable(); });
    CHECK(strstr(mb_test_panic_state.msg, "unreachable") != NULL);

    CHECK_PANICS({ mb_panic_cstr("legacy panic", __FILE__, (uint32_t)__LINE__); });
    CHECK(strcmp(mb_test_panic_state.msg, "legacy panic") == 0);
}

/* -------------------------------------------------------------------------
 * 2. Strict RFC 3629 UTF-8 & char / str runtime
 * ------------------------------------------------------------------------- */

static void test_utf8_and_char(void) {
    /* Empty & NULL cases */
    size_t valid_up_to = 999u;
    size_t err_len = 999u;
    CHECK(mb_utf8_validate(NULL, 0u));
    CHECK(mb_utf8_validate_ex(NULL, 0u, &valid_up_to, &err_len));
    CHECK(valid_up_to == 0u && err_len == 0u);
    CHECK(!mb_utf8_validate(NULL, 1u));
    CHECK(!mb_utf8_decode_next(NULL, 0u, NULL, NULL));
    CHECK(!mb_utf8_decode_next(NULL, 4u, NULL, NULL));

    /* Boundary scalar values: encode -> len -> validate -> decode round-trip */
    {
        static const uint32_t boundaries[] = {
            0x0000u, 0x0001u, 0x0024u, 0x007Fu,
            0x0080u, 0x00A2u, 0x00E9u, 0x07FFu,
            0x0800u, 0x20ACu, 0xD7FFu, 0xE000u, 0xFFFDu, 0xFFFFu,
            0x10000u, 0x1F980u, 0x10FFFEu, 0x10FFFFu
        };
        size_t i;
        for (i = 0u; i < sizeof(boundaries) / sizeof(boundaries[0]); i += 1u) {
            uint32_t cp = boundaries[i];
            uint8_t enc[4];
            size_t n = mb_char_encode_utf8(cp, enc);
            uint32_t dec_cp = 0xFFFFFFFFu;
            size_t dec_n = 0u;
            CHECK(mb_char_is_valid(cp));
            CHECK(n == mb_char_len_utf8(cp));
            CHECK(n >= 1u && n <= 4u);
            CHECK(mb_utf8_validate(enc, n));
            CHECK(mb_utf8_decode_next(enc, n, &dec_cp, &dec_n));
            CHECK(dec_cp == cp);
            CHECK(dec_n == n);
            /* Truncating any multi-byte valid sequence MUST fail with error_len == 0 */
            if (n > 1u) {
                size_t t;
                for (t = 1u; t < n; t += 1u) {
                    size_t vut = 99u;
                    size_t el = 99u;
                    CHECK(!mb_utf8_validate_ex(enc, t, &vut, &el));
                    CHECK(vut == 0u && el == 0u);
                    CHECK(!mb_utf8_decode_next(enc, t, NULL, NULL));
                }
            }
        }
    }

    /* Invalid scalar values for mb_char_is_valid / mb_char_encode_utf8 */
    {
        uint8_t enc[4];
        uint32_t s;
        for (s = 0xD800u; s <= 0xDFFFu; s += 1u) {
            CHECK(!mb_char_is_valid(s));
            CHECK(mb_char_encode_utf8(s, enc) == 0u);
        }
        CHECK(!mb_char_is_valid(0x110000u));
        CHECK(!mb_char_is_valid(0xFFFFFFFFu));
        CHECK(mb_char_encode_utf8(0x110000u, enc) == 0u);
        CHECK(mb_char_encode_utf8((uint32_t)'A', NULL) == 0u);
    }

    /* Exhaustive invalid UTF-8 byte-sequence matrix */
    {
        typedef struct BadCase {
            uint8_t bytes[8];
            size_t len;
            size_t expected_valid_up_to;
            size_t expected_err_len;
        } BadCase;

        static const BadCase bad_cases[] = {
            /* Stray continuation bytes */
            { { 0x80u }, 1u, 0u, 1u },
            { { 0xBFu }, 1u, 0u, 1u },
            { { 'a', 'b', 0x80u, 'c' }, 4u, 2u, 1u },
            /* Forbidden lead bytes 0xC0, 0xC1, 0xF5..0xFF */
            { { 0xC0u, 0x80u }, 2u, 0u, 1u }, /* overlong NUL */
            { { 0xC0u, 0xAFu }, 2u, 0u, 1u }, /* overlong '/' */
            { { 0xC1u, 0xBFu }, 2u, 0u, 1u }, /* overlong U+007F */
            { { 0xF5u, 0x80u, 0x80u, 0x80u }, 4u, 0u, 1u },
            { { 0xFEu }, 1u, 0u, 1u },
            { { 0xFFu }, 1u, 0u, 1u },
            /* Overlong 3-byte sequences (< U+0800) */
            { { 0xE0u, 0x80u, 0x80u }, 3u, 0u, 1u },
            { { 0xE0u, 0x9Fu, 0xBFu }, 3u, 0u, 1u },
            /* Overlong 4-byte sequences (< U+10000) */
            { { 0xF0u, 0x80u, 0x80u, 0x80u }, 4u, 0u, 1u },
            { { 0xF0u, 0x8Fu, 0xBFu, 0xBFu }, 4u, 0u, 1u },
            /* UTF-16 surrogates U+D800..U+DFFF */
            { { 0xEDu, 0xA0u, 0x80u }, 3u, 0u, 1u }, /* U+D800 */
            { { 0xEDu, 0xADu, 0xBFu }, 3u, 0u, 1u }, /* U+DB7F */
            { { 0xEDu, 0xAEu, 0x80u }, 3u, 0u, 1u }, /* U+DB80 */
            { { 0xEDu, 0xAFu, 0xBFu }, 3u, 0u, 1u }, /* U+DBFF */
            { { 0xEDu, 0xB0u, 0x80u }, 3u, 0u, 1u }, /* U+DC00 */
            { { 0xEDu, 0xBFu, 0xBFu }, 3u, 0u, 1u }, /* U+DFFF */
            /* Above U+10FFFF */
            { { 0xF4u, 0x90u, 0x80u, 0x80u }, 4u, 0u, 1u }, /* U+110000 */
            { { 0xF4u, 0xBFu, 0xBFu, 0xBFu }, 4u, 0u, 1u }, /* U+13FFFF */
            /* Bad continuation bytes at position 1, 2, 3 */
            { { 0xC2u, 0x20u }, 2u, 0u, 1u },
            { { 0xE2u, 0x82u, 0x20u }, 3u, 0u, 2u },
            { { 0xF0u, 0x9Fu, 0xA6u, 0x20u }, 4u, 0u, 3u },
            /* Valid prefix followed by truncated 4-byte sequence */
            { { 'o', 'k', 0xF0u, 0x9Fu, 0xA6u }, 5u, 2u, 0u },
            /* Valid prefix followed by surrogate */
            { { 'o', 'k', 0xEDu, 0xA0u, 0x80u }, 5u, 2u, 1u }
        };
        size_t i;
        for (i = 0u; i < sizeof(bad_cases) / sizeof(bad_cases[0]); i += 1u) {
            size_t vut = 999u;
            size_t el = 999u;
            CHECK(!mb_utf8_validate(bad_cases[i].bytes, bad_cases[i].len));
            CHECK(!mb_utf8_validate_ex(bad_cases[i].bytes, bad_cases[i].len, &vut, &el));
            CHECK(vut == bad_cases[i].expected_valid_up_to);
            CHECK(el == bad_cases[i].expected_err_len);
            if (bad_cases[i].expected_valid_up_to == 0u) {
                CHECK(!mb_utf8_decode_next(bad_cases[i].bytes, bad_cases[i].len, NULL, NULL));
            }
        }
    }

    /* Multi-codepoint UTF-8 stream decode */
    {
        /* "A" + U+00E9 (2B) + U+20AC (3B) + U+1F980 (4B) = 10 bytes */
        static const uint8_t stream[10] = {
            'A',
            0xC3u, 0xA9u,
            0xE2u, 0x82u, 0xACu,
            0xF0u, 0x9Fu, 0xA6u, 0x80u
        };
        static const uint32_t expected_cps[4] = { 0x41u, 0x00E9u, 0x20ACu, 0x1F980u };
        static const size_t expected_lens[4] = { 1u, 2u, 3u, 4u };
        size_t off = 0u;
        size_t idx = 0u;
        CHECK(mb_utf8_validate(stream, sizeof(stream)));
        while (off < sizeof(stream)) {
            uint32_t cp = 0u;
            size_t step = 0u;
            CHECK(mb_utf8_decode_next(stream + off, sizeof(stream) - off, &cp, &step));
            CHECK(idx < 4u);
            CHECK(cp == expected_cps[idx]);
            CHECK(step == expected_lens[idx]);
            off += step;
            idx += 1u;
        }
        CHECK(idx == 4u && off == sizeof(stream));
    }

    /* ASCII char helpers */
    {
        uint32_t c;
        for (c = 0u; c < 256u; c += 1u) {
            CHECK(mb_char_is_ascii(c) == (c <= 0x7Fu));
            CHECK(mb_char_is_ascii_uppercase(c) == (c >= 'A' && c <= 'Z'));
            CHECK(mb_char_is_ascii_lowercase(c) == (c >= 'a' && c <= 'z'));
            CHECK(mb_char_is_ascii_alphabetic(c) ==
                  (mb_char_is_ascii_uppercase(c) || mb_char_is_ascii_lowercase(c)));
            CHECK(mb_char_is_ascii_digit(c) == (c >= '0' && c <= '9'));
            CHECK(mb_char_is_ascii_alphanumeric(c) ==
                  (mb_char_is_ascii_alphabetic(c) || mb_char_is_ascii_digit(c)));
            CHECK(mb_char_is_ascii_graphic(c) == (c >= 0x21u && c <= 0x7Eu));
            CHECK(mb_char_is_ascii_control(c) == (c <= 0x1Fu || c == 0x7Fu));
            CHECK(mb_char_is_ascii_whitespace(c) ==
                  (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f'));
        }
        CHECK(mb_char_is_ascii_punctuation((uint32_t)'!'));
        CHECK(mb_char_is_ascii_punctuation((uint32_t)'~'));
        CHECK(!mb_char_is_ascii_punctuation((uint32_t)'A'));
        CHECK(!mb_char_is_ascii_punctuation((uint32_t)' '));
        CHECK(mb_char_to_ascii_lowercase((uint32_t)'Z') == (uint32_t)'z');
        CHECK(mb_char_to_ascii_lowercase((uint32_t)'9') == (uint32_t)'9');
        CHECK(mb_char_to_ascii_uppercase((uint32_t)'a') == (uint32_t)'A');
        CHECK(mb_char_to_ascii_uppercase((uint32_t)'!') == (uint32_t)'!');
        CHECK(!mb_char_is_ascii(0x1F980u));
    }
}

static void test_str_operations(void) {
    MbStr empty = mb_str_empty();
    MbStr a = mb_str_from_cstr("blaze");
    MbStr b = mb_str_from_cstr("blaze-core");
    MbStr c = mb_str_from_cstr("blazf");
    size_t idx = 999u;

    /* eq & cmp including NULL empty and high bytes */
    CHECK(mb_str_eq(empty, empty));
    CHECK(mb_str_eq(empty, mb_str_from_cstr("")));
    CHECK(!mb_str_eq(empty, a));
    CHECK(mb_str_eq(a, mb_str_from_cstr("blaze")));
    CHECK(mb_str_cmp(empty, empty) == MB_ORD_EQUAL);
    CHECK(mb_str_cmp(empty, a) == MB_ORD_LESS);
    CHECK(mb_str_cmp(a, empty) == MB_ORD_GREATER);
    CHECK(mb_str_cmp(a, b) == MB_ORD_LESS);
    CHECK(mb_str_cmp(b, a) == MB_ORD_GREATER);
    CHECK(mb_str_cmp(b, c) == MB_ORD_LESS);
    {
        static const uint8_t lo[1] = { 0x7Fu };
        static const uint8_t hi[1] = { 0x80u };
        CHECK(mb_str_cmp(mb_str_from_raw(lo, 1u), mb_str_from_raw(hi, 1u)) == MB_ORD_LESS);
    }

    /* starts_with & ends_with */
    CHECK(mb_str_starts_with(empty, empty));
    CHECK(mb_str_ends_with(empty, empty));
    CHECK(!mb_str_starts_with(empty, a));
    CHECK(!mb_str_ends_with(empty, a));
    CHECK(mb_str_starts_with(b, empty));
    CHECK(mb_str_ends_with(b, empty));
    CHECK(mb_str_starts_with(b, a));
    CHECK(!mb_str_starts_with(a, b));
    CHECK(mb_str_ends_with(b, mb_str_from_cstr("-core")));
    CHECK(!mb_str_ends_with(b, mb_str_from_cstr("-corx")));

    /* find_byte */
    CHECK(!mb_str_find_byte(empty, (uint8_t)'a', &idx));
    CHECK(mb_str_find_byte(b, (uint8_t)'b', &idx) && idx == 0u);
    CHECK(mb_str_find_byte(b, (uint8_t)'-', &idx) && idx == 5u);
    CHECK(mb_str_find_byte(b, (uint8_t)'e', &idx) && idx == 4u);
    CHECK(!mb_str_find_byte(b, (uint8_t)'q', &idx));

    /* find_substr */
    CHECK(mb_str_find_substr(empty, empty, &idx) && idx == 0u);
    CHECK(mb_str_find_substr(b, empty, &idx) && idx == 0u);
    CHECK(!mb_str_find_substr(empty, a, &idx));
    CHECK(!mb_str_find_substr(a, b, &idx));
    CHECK(mb_str_find_substr(b, mb_str_from_cstr("core"), &idx) && idx == 6u);
    CHECK(mb_str_find_substr(b, mb_str_from_cstr("z"), &idx) && idx == 3u);
    CHECK(mb_str_find_substr(mb_str_from_cstr("aaaaaab"), mb_str_from_cstr("aaab"), &idx) && idx == 3u);
    CHECK(!mb_str_find_substr(mb_str_from_cstr("aaaaaab"), mb_str_from_cstr("aaac"), &idx));

    /* Only CRLF and LF terminate lines. */
    {
        const char text[] = "a\r\n\nb\r";
        MbLines lines = mb_str_lines(text, sizeof(text) - 1u);
        const char *line;
        size_t len;
        CHECK(mb_lines_next(&lines, &line, &len) && len == 1u && line[0] == 'a');
        CHECK(mb_lines_next(&lines, &line, &len) && len == 0u);
        CHECK(mb_lines_next(&lines, &line, &len) && len == 2u && memcmp(line, "b\r", len) == 0);
        CHECK(!mb_lines_next(&lines, &line, &len));
    }

    /* trim_ascii */
    CHECK(mb_str_is_empty(mb_str_trim_ascii(empty)));
    CHECK(mb_str_is_empty(mb_str_trim_ascii(mb_str_from_cstr(" \t\r\n\f "))));
    CHECK(str_eq_cstr(mb_str_trim_ascii(mb_str_from_cstr(" \t\nhello world\r\f ")), "hello world"));
    /* Vertical tab 0x0B is NOT ASCII whitespace in Rust str::trim_ascii */
    {
        static const uint8_t vtab[3] = { 0x0Bu, 'x', 0x0Bu };
        MbStr trimmed = mb_str_trim_ascii(mb_str_from_raw(vtab, 3u));
        CHECK(trimmed.len == 3u && trimmed.ptr[0] == 0x0Bu && trimmed.ptr[2] == 0x0Bu);
    }

    /* split_at & UTF-8 char boundary panics */
    {
        /* "A" (0..1) + "é" (1..3) + "€" (3..6) + "🦀" (6..10) */
        static const uint8_t multi[10] = {
            'A',
            0xC3u, 0xA9u,
            0xE2u, 0x82u, 0xACu,
            0xF0u, 0x9Fu, 0xA6u, 0x80u
        };
        MbStr ms = mb_str_from_raw(multi, sizeof(multi));
        MbStrSplit sp;

        CHECK(mb_str_is_char_boundary(empty, 0u));
        CHECK(!mb_str_is_char_boundary(empty, 1u));
        sp = mb_str_split_at(empty, 0u);
        CHECK(sp.left.len == 0u && sp.right.len == 0u);

        CHECK(mb_str_is_char_boundary(ms, 0u));
        CHECK(mb_str_is_char_boundary(ms, 1u));
        CHECK(!mb_str_is_char_boundary(ms, 2u));
        CHECK(mb_str_is_char_boundary(ms, 3u));
        CHECK(!mb_str_is_char_boundary(ms, 4u));
        CHECK(!mb_str_is_char_boundary(ms, 5u));
        CHECK(mb_str_is_char_boundary(ms, 6u));
        CHECK(!mb_str_is_char_boundary(ms, 7u));
        CHECK(!mb_str_is_char_boundary(ms, 8u));
        CHECK(!mb_str_is_char_boundary(ms, 9u));
        CHECK(mb_str_is_char_boundary(ms, 10u));
        CHECK(!mb_str_is_char_boundary(ms, 11u));

        sp = mb_str_split_at(ms, 3u);
        CHECK(sp.left.len == 3u && sp.right.len == 7u);
        CHECK(mb_utf8_validate(sp.left.ptr, sp.left.len));
        CHECK(mb_utf8_validate(sp.right.ptr, sp.right.len));

        sp = mb_str_split_at(ms, 6u);
        CHECK(sp.left.len == 6u && sp.right.len == 4u);
        CHECK(mb_utf8_validate(sp.left.ptr, sp.left.len));
        CHECK(mb_utf8_validate(sp.right.ptr, sp.right.len));

        sp = mb_str_split_at(ms, 10u);
        CHECK(sp.left.len == 10u && sp.right.len == 0u);

        /* Interior UTF-8 continuation bytes MUST panic */
        CHECK_PANICS({ (void)mb_str_split_at(ms, 2u); });
        CHECK_PANICS({ (void)mb_str_split_at(ms, 4u); });
        CHECK_PANICS({ (void)mb_str_split_at(ms, 5u); });
        CHECK_PANICS({ (void)mb_str_split_at(ms, 7u); });
        CHECK_PANICS({ (void)mb_str_split_at(ms, 8u); });
        CHECK_PANICS({ (void)mb_str_split_at(ms, 9u); });
        /* Out of bounds MUST panic */
        CHECK_PANICS({ (void)mb_str_split_at(ms, 11u); });
    }
}

/* -------------------------------------------------------------------------
 * 3. Generic slice algorithms (UBSan NULL/0-len safety, binary_search, sorts)
 * ------------------------------------------------------------------------- */

static int cmp_i32_ctx(const void *a, const void *b, void *ctx) {
    int32_t va = *(const int32_t *)a;
    int32_t vb = *(const int32_t *)b;
    int dir = (ctx != NULL) ? *(const int *)ctx : 1;
    int ord = (va < vb) ? -1 : ((va > vb) ? 1 : 0);
    return ord * dir;
}

typedef struct KeySeq {
    uint32_t key;
    uint32_t seq;
} KeySeq;

static int cmp_keyseq_by_key(const void *a, const void *b, void *ctx) {
    const KeySeq *ka = (const KeySeq *)a;
    const KeySeq *kb = (const KeySeq *)b;
    (void)ctx;
    if (ka->key < kb->key) { return -1; }
    if (ka->key > kb->key) { return 1; }
    return 0;
}

typedef struct BigElem {
    uint32_t key;
    uint32_t seq;
    uint8_t payload[88]; /* 96 bytes total > 64-byte stack swap/insertion tmp */
} BigElem;

static int cmp_bigelem_by_key(const void *a, const void *b, void *ctx) {
    const BigElem *ba = (const BigElem *)a;
    const BigElem *bb = (const BigElem *)b;
    (void)ctx;
    if (ba->key < bb->key) { return -1; }
    if (ba->key > bb->key) { return 1; }
    return 0;
}

static uint64_t next_xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13u;
    x ^= x >> 7u;
    x ^= x << 17u;
    *state = x;
    return x;
}

static void test_slice_null_and_basic(void) {
    uint8_t buf[8] = { 0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u };
    uint8_t dst[8] = { 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
    int32_t key = 42;
    MbBinarySearchResult bs;

    /* Zero-len NULL slice safety under UBSan */
    mb_slice_copy(mb_slice_mut_empty(), mb_slice_empty());
    mb_slice_copy_within(mb_slice_mut_empty(), 0u, 0u, 0u);
    CHECK(mb_slice_eq(mb_slice_empty(), mb_slice_empty()));
    CHECK(mb_slice_cmp(mb_slice_empty(), mb_slice_empty()) == MB_ORD_EQUAL);
    mb_slice_reverse(NULL, 0u, sizeof(int32_t));
    mb_slice_reverse(NULL, 5u, 0u);
    bs = mb_slice_binary_search(NULL, 0u, sizeof(int32_t), &key, cmp_i32_ctx, NULL);
    CHECK(!bs.found && bs.index == 0u);
    mb_slice_sort_unstable(NULL, 0u, sizeof(int32_t), cmp_i32_ctx, NULL);
    mb_slice_sort_stable(NULL, 0u, sizeof(int32_t), cmp_i32_ctx, NULL);
    mb_slice_sort_unstable(NULL, 10u, 0u, cmp_i32_ctx, NULL);
    mb_slice_sort_stable(NULL, 10u, 0u, cmp_i32_ctx, NULL);

    /* copy & eq & cmp */
    mb_slice_copy(mb_slice_mut_from_raw(dst, 8u), mb_slice_from_raw(buf, 8u));
    CHECK(mb_slice_eq(mb_slice_from_raw(dst, 8u), mb_slice_from_raw(buf, 8u)));
    CHECK(mb_slice_cmp(mb_slice_from_raw(dst, 8u), mb_slice_from_raw(buf, 8u)) == MB_ORD_EQUAL);
    dst[7] = 250u;
    CHECK(!mb_slice_eq(mb_slice_from_raw(dst, 8u), mb_slice_from_raw(buf, 8u)));
    CHECK(mb_slice_cmp(mb_slice_from_raw(buf, 8u), mb_slice_from_raw(dst, 8u)) == MB_ORD_LESS);
    CHECK(mb_slice_cmp(mb_slice_from_raw(dst, 8u), mb_slice_from_raw(buf, 8u)) == MB_ORD_GREATER);

    /* copy length mismatch panics */
    CHECK_PANICS({
        mb_slice_copy(mb_slice_mut_from_raw(dst, 4u), mb_slice_from_raw(buf, 8u));
    });

    /* copy_within overlapping forward & backward */
    {
        uint8_t arr[8] = { 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h' };
        mb_slice_copy_within(mb_slice_mut_from_raw(arr, 8u), 1u, 5u, 3u);
        /* arr should be: a b c b c d e h */
        CHECK(memcmp(arr, "abcbcdeh", 8u) == 0);
        mb_slice_copy_within(mb_slice_mut_from_raw(arr, 8u), 3u, 7u, 1u);
        /* arr should be: a b c d e d e h */
        CHECK(memcmp(arr, "abcdedeh", 8u) == 0);
        CHECK_PANICS({ mb_slice_copy_within(mb_slice_mut_from_raw(arr, 8u), 5u, 3u, 0u); });
        CHECK_PANICS({ mb_slice_copy_within(mb_slice_mut_from_raw(arr, 8u), 0u, 9u, 0u); });
        CHECK_PANICS({ mb_slice_copy_within(mb_slice_mut_from_raw(arr, 8u), 0u, 5u, 4u); });
    }

    /* reverse (odd, even, large > 64B struct) */
    {
        int32_t a5[5] = { 1, 2, 3, 4, 5 };
        int32_t a4[4] = { 10, 20, 30, 40 };
        BigElem big[3];
        size_t i;
        mb_slice_reverse(a5, 5u, sizeof(int32_t));
        CHECK(a5[0] == 5 && a5[1] == 4 && a5[2] == 3 && a5[3] == 2 && a5[4] == 1);
        mb_slice_reverse(a4, 4u, sizeof(int32_t));
        CHECK(a4[0] == 40 && a4[1] == 30 && a4[2] == 20 && a4[3] == 10);
        for (i = 0u; i < 3u; i += 1u) {
            big[i].key = (uint32_t)(i + 1u);
            big[i].seq = (uint32_t)(100u + i);
            memset(big[i].payload, (int)(0xA0u + i), sizeof(big[i].payload));
        }
        mb_slice_reverse(big, 3u, sizeof(BigElem));
        CHECK(big[0].key == 3u && big[0].payload[87] == 0xA2u);
        CHECK(big[1].key == 2u && big[1].payload[87] == 0xA1u);
        CHECK(big[2].key == 1u && big[2].payload[87] == 0xA0u);
    }

    /* binary_search hits and exact insertion points */
    {
        static const int32_t sorted[6] = { -10, 0, 5, 12, 20, 100 };
        int32_t q;
        size_t i;
        int desc = -1;
        static const int32_t rev[4] = { 50, 30, 10, -5 };

        for (i = 0u; i < 6u; i += 1u) {
            q = sorted[i];
            bs = mb_slice_binary_search(sorted, 6u, sizeof(int32_t), &q, cmp_i32_ctx, NULL);
            CHECK(bs.found && bs.index == i);
        }
        q = -11;
        bs = mb_slice_binary_search(sorted, 6u, sizeof(int32_t), &q, cmp_i32_ctx, NULL);
        CHECK(!bs.found && bs.index == 0u);
        q = -5;
        bs = mb_slice_binary_search(sorted, 6u, sizeof(int32_t), &q, cmp_i32_ctx, NULL);
        CHECK(!bs.found && bs.index == 1u);
        q = 6;
        bs = mb_slice_binary_search(sorted, 6u, sizeof(int32_t), &q, cmp_i32_ctx, NULL);
        CHECK(!bs.found && bs.index == 3u);
        q = 101;
        bs = mb_slice_binary_search(sorted, 6u, sizeof(int32_t), &q, cmp_i32_ctx, NULL);
        CHECK(!bs.found && bs.index == 6u);

        /* Context-carrying descending search */
        q = 10;
        bs = mb_slice_binary_search(rev, 4u, sizeof(int32_t), &q, cmp_i32_ctx, &desc);
        CHECK(bs.found && bs.index == 2u);
        q = 25;
        bs = mb_slice_binary_search(rev, 4u, sizeof(int32_t), &q, cmp_i32_ctx, &desc);
        CHECK(!bs.found && bs.index == 2u);
    }
}

static void verify_sort_adversarial_case(const KeySeq *orig, size_t n) {
    KeySeq *u1 = (KeySeq *)malloc(n * sizeof(KeySeq));
    KeySeq *u2 = (KeySeq *)malloc(n * sizeof(KeySeq));
    KeySeq *st = (KeySeq *)malloc(n * sizeof(KeySeq));
    uint8_t *seen_u = (uint8_t *)calloc(n, 1u);
    uint8_t *seen_s = (uint8_t *)calloc(n, 1u);
    size_t i;

    CHECK(u1 != NULL && u2 != NULL && st != NULL && seen_u != NULL && seen_s != NULL);
    memcpy(u1, orig, n * sizeof(KeySeq));
    memcpy(u2, orig, n * sizeof(KeySeq));
    memcpy(st, orig, n * sizeof(KeySeq));

    mb_slice_sort_unstable(u1, n, sizeof(KeySeq), cmp_keyseq_by_key, NULL);
    mb_slice_sort_unstable(u2, n, sizeof(KeySeq), cmp_keyseq_by_key, NULL);
    mb_slice_sort_stable(st, n, sizeof(KeySeq), cmp_keyseq_by_key, NULL);

    /* Determinism: two unstable runs produce bit-for-bit identical output */
    CHECK(memcmp(u1, u2, n * sizeof(KeySeq)) == 0);

    for (i = 0u; i < n; i += 1u) {
        /* Sorted key order + identical key multiset between unstable & stable */
        CHECK(u1[i].key == st[i].key);
        if (i + 1u < n) {
            CHECK(u1[i].key <= u1[i + 1u].key);
            CHECK(st[i].key <= st[i + 1u].key);
            /* Strict stability invariant for sort_stable */
            if (st[i].key == st[i + 1u].key) {
                CHECK(st[i].seq < st[i + 1u].seq);
            }
        }
        /* Exact permutation proof (every original seq 0..n-1 present once) */
        CHECK(u1[i].seq < (uint32_t)n);
        CHECK(st[i].seq < (uint32_t)n);
        CHECK(seen_u[u1[i].seq] == 0u);
        CHECK(seen_s[st[i].seq] == 0u);
        seen_u[u1[i].seq] = 1u;
        seen_s[st[i].seq] = 1u;
    }

    free(seen_s);
    free(seen_u);
    free(st);
    free(u2);
    free(u1);
}

static void test_sorts_adversarial_and_stability(void) {
    enum { N = 1000 };
    KeySeq input[N];
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    size_t i;

    /* Pattern 1: Pseudo-random with heavy duplicates (keys in 0..16) */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)(next_xorshift64(&rng) % 17ULL);
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 2: Wide pseudo-random */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)(next_xorshift64(&rng) & 0xFFFFFFFFULL);
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 3: Already sorted */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)(i / 5u);
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 4: Reverse sorted */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)((N - 1u - i) / 4u);
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 5: All equal */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = 777u;
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 6: Organ pipe (ascending then descending) */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)(i < (size_t)(N / 2) ? i : ((size_t)N - 1u - i));
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 7: Binary keys (0/1 alternating) */
    for (i = 0u; i < (size_t)N; i += 1u) {
        input[i].key = (uint32_t)(i & 1u);
        input[i].seq = (uint32_t)i;
    }
    verify_sort_adversarial_case(input, (size_t)N);

    /* Pattern 8: Small boundary sizes 1, 2, 15, 16, 17, 32, 33 */
    {
        static const size_t sizes[] = { 1u, 2u, 3u, 15u, 16u, 17u, 32u, 33u };
        size_t s;
        for (s = 0u; s < sizeof(sizes) / sizeof(sizes[0]); s += 1u) {
            size_t m = sizes[s];
            for (i = 0u; i < m; i += 1u) {
                input[i].key = (uint32_t)((m - i) % 5u);
                input[i].seq = (uint32_t)i;
            }
            verify_sort_adversarial_case(input, m);
        }
    }

    /* Pattern 9: Large elements (> 64 bytes) for both sorts + stability check */
    {
        BigElem big_u[64];
        BigElem big_s[64];
        for (i = 0u; i < 64u; i += 1u) {
            uint32_t k = (uint32_t)((63u - i) % 8u);
            big_u[i].key = k;
            big_u[i].seq = (uint32_t)i;
            memset(big_u[i].payload, (int)(i & 0xFFu), sizeof(big_u[i].payload));
            big_s[i] = big_u[i];
        }
        mb_slice_sort_unstable(big_u, 64u, sizeof(BigElem), cmp_bigelem_by_key, NULL);
        mb_slice_sort_stable(big_s, 64u, sizeof(BigElem), cmp_bigelem_by_key, NULL);
        for (i = 0u; i < 64u; i += 1u) {
            CHECK(big_u[i].key == big_s[i].key);
            CHECK(big_u[i].payload[0] == (uint8_t)(big_u[i].seq & 0xFFu));
            CHECK(big_s[i].payload[87] == (uint8_t)(big_s[i].seq & 0xFFu));
            if (i + 1u < 64u) {
                CHECK(big_s[i].key <= big_s[i + 1u].key);
                if (big_s[i].key == big_s[i + 1u].key) {
                    CHECK(big_s[i].seq < big_s[i + 1u].seq);
                }
            }
        }
    }

    /* Context-carrying descending sort */
    {
        int32_t vals[10] = { 3, -5, 9, 1, 0, -100, 42, 42, 7, -1 };
        int desc = -1;
        mb_slice_sort_unstable(vals, 10u, sizeof(int32_t), cmp_i32_ctx, &desc);
        for (i = 0u; i < 9u; i += 1u) {
            CHECK(vals[i] >= vals[i + 1u]);
        }
        CHECK(vals[0] == 42 && vals[1] == 42 && vals[9] == -100);
    }

    /* Direct heapsort fallback verification on 1,000 elements */
    {
        KeySeq hs[N];
        uint8_t seen_h[N];
        memset(seen_h, 0, sizeof(seen_h));
        for (i = 0u; i < (size_t)N; i += 1u) {
            hs[i].key = (uint32_t)(next_xorshift64(&rng) % 251ULL);
            hs[i].seq = (uint32_t)i;
        }
        mb_sort_heapsort_range((uint8_t *)hs, 0u, (size_t)N, sizeof(KeySeq), cmp_keyseq_by_key, NULL);
        for (i = 0u; i < (size_t)N; i += 1u) {
            if (i + 1u < (size_t)N) {
                CHECK(hs[i].key <= hs[i + 1u].key);
            }
            CHECK(hs[i].seq < (uint32_t)N && seen_h[hs[i].seq] == 0u);
            seen_h[hs[i].seq] = 1u;
        }
    }
}

/* -------------------------------------------------------------------------
 * 4. Deterministic core::fmt & integer/parse helpers
 * ------------------------------------------------------------------------- */

static void test_fmt_and_parse(void) {
    uint8_t raw[128];
    MbFmtBuf b = mb_fmt_buf_init(raw, sizeof(raw));

    {
        char digits[129];
        float f = 0.0f;
        double d = 0.0;
        memset(digits, '0', sizeof(digits));
        digits[0] = '1';
        digits[1] = '.';
        CHECK(mb_str_parse_f32(digits, 128u, &f) && f == 1.0f);
        CHECK(mb_str_parse_f64(digits, 128u, &d) && d == 1.0);
        CHECK(mb_str_parse_f32(digits, sizeof(digits), &f) && f == 1.0f);
        digits[128] = '!';
        CHECK(!mb_str_parse_f64(digits, sizeof(digits), &d) && d == 1.0);
        CHECK(!mb_str_parse_f32(" 1", 2u, &f));
        CHECK(!mb_str_parse_f64("-0x1p2", 6u, &d));
        CHECK(!mb_str_parse_f32("nan(1)", 6u, &f));
        CHECK(mb_str_parse_f64("-.25e1", 6u, &d) && d == -2.5);
    }

    /* u64 */
    CHECK(mb_fmt_u64(&b, 0ULL) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_u64(&b, 1234567890ULL) && str_eq_cstr(mb_fmt_buf_as_str(&b), "1234567890"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_u64(&b, UINT64_MAX) &&
          str_eq_cstr(mb_fmt_buf_as_str(&b), "18446744073709551615"));

    /* i64 including INT64_MIN and INT64_MAX */
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_i64(&b, 0) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_i64(&b, -1) && str_eq_cstr(mb_fmt_buf_as_str(&b), "-1"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_i64(&b, INT64_MAX) &&
          str_eq_cstr(mb_fmt_buf_as_str(&b), "9223372036854775807"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_i64(&b, INT64_MIN) &&
          str_eq_cstr(mb_fmt_buf_as_str(&b), "-9223372036854775808"));

    /* u128 including 0, 2^64, u128::MAX */
    {
        MbU128 zero = { 0u, 0u };
        MbU128 pow64 = { 0u, 1u };
        MbU128 umax = mb_u128_max();

        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_u128(&b, zero) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_u128(&b, pow64) &&
              str_eq_cstr(mb_fmt_buf_as_str(&b), "18446744073709551616"));
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_u128(&b, umax) &&
              str_eq_cstr(mb_fmt_buf_as_str(&b), "340282366920938463463374607431768211455"));
    }

    /* i128 including 0, -1, i128::MAX, i128::MIN */
    {
        MbI128 izero = mb_i128_from_i64(0);
        MbI128 im1 = mb_i128_from_i64(-1);
        MbI128 imax = mb_i128_max();
        MbI128 imin = mb_i128_min();

        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_i128(&b, izero) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_i128(&b, im1) && str_eq_cstr(mb_fmt_buf_as_str(&b), "-1"));
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_i128(&b, imax) &&
              str_eq_cstr(mb_fmt_buf_as_str(&b), "170141183460469231731687303715884105727"));
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_i128(&b, imin) &&
              str_eq_cstr(mb_fmt_buf_as_str(&b), "-170141183460469231731687303715884105728"));
    }

    /* hex lower/upper & bin */
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_hex_lower(&b, 0ULL) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_hex_lower(&b, 0xDEADBEEF0123ULL) &&
          str_eq_cstr(mb_fmt_buf_as_str(&b), "deadbeef0123"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_hex_upper(&b, 0xDEADBEEF0123ULL) &&
          str_eq_cstr(mb_fmt_buf_as_str(&b), "DEADBEEF0123"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_bin(&b, 0ULL) && str_eq_cstr(mb_fmt_buf_as_str(&b), "0"));
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_bin(&b, 0xA5ULL) && str_eq_cstr(mb_fmt_buf_as_str(&b), "10100101"));

    /* str, char, escaped_str */
    mb_fmt_buf_reset(&b);
    CHECK(mb_fmt_str(&b, mb_str_from_cstr("hi ")) &&
          mb_fmt_char(&b, 0x1F980u) &&
          !mb_fmt_char(&b, 0xD800u));
    CHECK(b.len == 7u && mb_utf8_validate(b.ptr, b.len));

    mb_fmt_buf_reset(&b);
    {
        static const uint8_t sample[] = {
            'a', '\t', '\n', '\r', '\\', '\"', '\'', '\0', 0x01u, 0x7Fu,
            0xC3u, 0xA9u, /* U+00E9 */
            0xF0u, 0x9Fu, 0xA6u, 0x80u, /* U+1F980 */
            0xFFu /* invalid raw byte */
        };
        CHECK(mb_fmt_escaped_str(&b, mb_str_from_raw(sample, sizeof(sample))));
        CHECK(str_eq_cstr(mb_fmt_buf_as_str(&b),
                          "a\\t\\n\\r\\\\\\\"\\'\\0\\x01\\x7f\\u{e9}\\u{1f980}\\xff"));
    }

    /* Overflow tracking: exact fit succeeds, 1 byte over sets overflowed and keeps prefix intact */
    {
        uint8_t tiny[5];
        MbFmtBuf tb = mb_fmt_buf_init(tiny, sizeof(tiny));
        CHECK(mb_fmt_str(&tb, mb_str_from_cstr("abc")));
        CHECK(!tb.overflowed && tb.len == 3u);
        CHECK(!mb_fmt_str(&tb, mb_str_from_cstr("def"))); /* needs 3, only 2 left */
        CHECK(tb.overflowed && tb.len == 3u);
        CHECK(str_eq_cstr(mb_fmt_buf_as_str(&tb), "abc"));
        /* Subsequent writes stay failed until reset */
        CHECK(!mb_fmt_str(&tb, mb_str_from_cstr("z")));
        mb_fmt_buf_reset(&tb);
        CHECK(!tb.overflowed && tb.len == 0u);
        CHECK(mb_fmt_str(&tb, mb_str_from_cstr("12345")));
        CHECK(!tb.overflowed && tb.len == 5u);
    }

    /* mb_parse_u64_radix */
    {
        uint64_t v = 0u;
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("0"), 10u, &v) && v == 0ULL);
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("+42"), 10u, &v) && v == 42ULL);
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("18446744073709551615"), 10u, &v) && v == UINT64_MAX);
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("18446744073709551616"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("18446744073709551620"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("99999999999999999999"), 10u, &v));
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("ffffffffffffffff"), 16u, &v) && v == UINT64_MAX);
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("DeAdBeEf"), 16u, &v) && v == 0xDEADBEEFULL);
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("10000000000000000"), 16u, &v));
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("101010"), 2u, &v) && v == 42ULL);
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("102"), 2u, &v));
        CHECK(mb_parse_u64_radix(mb_str_from_cstr("zz"), 36u, &v) && v == 35ULL * 36ULL + 35ULL);
        CHECK(!mb_parse_u64_radix(mb_str_empty(), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("+"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("-1"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr(" 1"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("1_0"), 10u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("10"), 1u, &v));
        CHECK(!mb_parse_u64_radix(mb_str_from_cstr("10"), 37u, &v));
    }

    /* mb_parse_i64_radix */
    {
        int64_t v = 0;
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("0"), 10u, &v) && v == 0);
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("-0"), 10u, &v) && v == 0);
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("+0"), 10u, &v) && v == 0);
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("9223372036854775807"), 10u, &v) && v == INT64_MAX);
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("9223372036854775808"), 10u, &v));
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("-9223372036854775808"), 10u, &v) && v == INT64_MIN);
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("-9223372036854775809"), 10u, &v));
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("-8000000000000000"), 16u, &v) && v == INT64_MIN);
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("-8000000000000001"), 16u, &v));
        CHECK(mb_parse_i64_radix(mb_str_from_cstr("7fffffffffffffff"), 16u, &v) && v == INT64_MAX);
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("8000000000000000"), 16u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_empty(), 10u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("-"), 10u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("+"), 10u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("--1"), 10u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("10"), 0u, &v));
        CHECK(!mb_parse_i64_radix(mb_str_from_cstr("10"), 37u, &v));
    }

    /* mb_parse_u128_radix */
    {
        MbU128 v = { 0u, 0u };
        MbU128 umax = mb_u128_max();
        char bin128[129];
        char bin129[130];

        CHECK(mb_parse_u128_radix(mb_str_from_cstr("0"), 10u, &v) && v.lo == 0u && v.hi == 0u);
        CHECK(mb_parse_u128_radix(mb_str_from_cstr("+18446744073709551616"), 10u, &v) &&
              v.lo == 0u && v.hi == 1u);
        CHECK(mb_parse_u128_radix(
                  mb_str_from_cstr("340282366920938463463374607431768211455"), 10u, &v) &&
              mb_u128_cmp(v, umax) == 0);
        CHECK(!mb_parse_u128_radix(
                   mb_str_from_cstr("340282366920938463463374607431768211456"), 10u, &v));
        CHECK(mb_parse_u128_radix(
                  mb_str_from_cstr("ffffffffffffffffffffffffffffffff"), 16u, &v) &&
              mb_u128_cmp(v, umax) == 0);
        CHECK(!mb_parse_u128_radix(
                   mb_str_from_cstr("100000000000000000000000000000000"), 16u, &v));

        memset(bin128, '1', 128u);
        bin128[128] = '\0';
        memset(bin129, '1', 129u);
        bin129[129] = '\0';
        CHECK(mb_parse_u128_radix(mb_str_from_cstr(bin128), 2u, &v) &&
              mb_u128_cmp(v, umax) == 0);
        CHECK(!mb_parse_u128_radix(mb_str_from_cstr(bin129), 2u, &v));

        /* Round-trip fmt -> parse for u128 */
        mb_fmt_buf_reset(&b);
        CHECK(mb_fmt_u128(&b, umax));
        CHECK(mb_parse_u128_radix(mb_fmt_buf_as_str(&b), 10u, &v) &&
              mb_u128_cmp(v, umax) == 0);

        CHECK(!mb_parse_u128_radix(mb_str_empty(), 10u, &v));
        CHECK(!mb_parse_u128_radix(mb_str_from_cstr("-1"), 10u, &v));
        CHECK(!mb_parse_u128_radix(mb_str_from_cstr("+"), 10u, &v));
        CHECK(!mb_parse_u128_radix(mb_str_from_cstr("10"), 1u, &v));
        CHECK(!mb_parse_u128_radix(mb_str_from_cstr("10"), 37u, &v));
    }
}

/* -------------------------------------------------------------------------
 * 5. core::ptr & core::mem safe C99 helpers
 * ------------------------------------------------------------------------- */

static void test_ptr_and_mem(void) {
    /* Unaligned typed read/write at odd offsets (zero strict-aliasing/alignment UB) */
    {
        uint8_t buf[32];
        memset(buf, 0xCC, sizeof(buf));

        mb_write_unaligned_u16(buf + 1, 0xBEEFu);
        CHECK(mb_read_unaligned_u16(buf + 1) == 0xBEEFu);

        mb_write_unaligned_u32(buf + 3, 0xCAFEBABEu);
        CHECK(mb_read_unaligned_u32(buf + 3) == 0xCAFEBABEu);

        mb_write_unaligned_u64(buf + 5, 0x0123456789ABCDEFULL);
        CHECK(mb_read_unaligned_u64(buf + 5) == 0x0123456789ABCDEFULL);

        mb_write_unaligned_i32(buf + 13, INT32_MIN);
        CHECK(mb_read_unaligned_i32(buf + 13) == INT32_MIN);

        mb_write_unaligned_i64(buf + 17, INT64_MIN);
        CHECK(mb_read_unaligned_i64(buf + 17) == INT64_MIN);
    }

    /* mb_mem_swap (0-len NULL, self-swap, small, exact 64B, >64B) */
    {
        uint8_t x[200];
        uint8_t y[200];
        size_t i;
        for (i = 0u; i < sizeof(x); i += 1u) {
            x[i] = (uint8_t)(i & 0xFFu);
            y[i] = (uint8_t)((255u - i) & 0xFFu);
        }
        mb_mem_swap(NULL, NULL, 0u);
        mb_mem_swap(x, x, sizeof(x));
        CHECK(x[0] == 0u && x[199] == 199u);

        mb_mem_swap(x, y, sizeof(x));
        for (i = 0u; i < sizeof(x); i += 1u) {
            CHECK(x[i] == (uint8_t)((255u - i) & 0xFFu));
            CHECK(y[i] == (uint8_t)(i & 0xFFu));
        }
        CHECK_PANICS({ mb_mem_swap(NULL, y, 4u); });
    }

    /* mb_align_up & mb_align_up_checked */
    {
        size_t out = 0u;
        CHECK(mb_align_up(0u, 1u) == 0u);
        CHECK(mb_align_up(0u, 16u) == 0u);
        CHECK(mb_align_up(1u, 16u) == 16u);
        CHECK(mb_align_up(16u, 16u) == 16u);
        CHECK(mb_align_up(17u, 16u) == 32u);
        CHECK(mb_align_up(4095u, 4096u) == 4096u);
        CHECK(mb_align_up(4096u, 4096u) == 4096u);

        CHECK(!mb_align_up_checked(10u, 0u, &out));
        CHECK(!mb_align_up_checked(10u, 3u, &out));
        CHECK(!mb_align_up_checked(SIZE_MAX, 16u, &out));
        CHECK(mb_align_up_checked(SIZE_MAX - 15u, 16u, &out) && out == SIZE_MAX - 15u);

        CHECK_PANICS({ (void)mb_align_up(10u, 0u); });
        CHECK_PANICS({ (void)mb_align_up(10u, 6u); });
        CHECK_PANICS({ (void)mb_align_up(SIZE_MAX, 8u); });
    }

    /* mb_align_offset */
    {
        uint8_t buf[128];
        static const size_t aligns[] = { 1u, 2u, 4u, 8u, 16u, 32u, 64u };
        size_t a;
        size_t o;
        for (a = 0u; a < sizeof(aligns) / sizeof(aligns[0]); a += 1u) {
            size_t al = aligns[a];
            for (o = 0u; o < 32u; o += 1u) {
                const void *p = (const void *)(buf + o);
                size_t delta = mb_align_offset(p, al);
                CHECK(delta < al);
                CHECK((((uintptr_t)p + (uintptr_t)delta) & (uintptr_t)(al - 1u)) == 0u);
            }
        }
        CHECK_PANICS({ (void)mb_align_offset(buf, 0u); });
        CHECK_PANICS({ (void)mb_align_offset(buf, 3u); });
    }
}

int main(void) {
    test_fat_pointers_and_panics();
    test_utf8_and_char();
    test_str_operations();
    test_slice_null_and_basic();
    test_sorts_adversarial_and_stability();
    test_fmt_and_parse();
    test_ptr_and_mem();

    (void)printf("PASS test_runtime_core (%llu checks, 0 warnings/UB/leaks)\n",
                 (unsigned long long)g_checks);
    return 0;
}
