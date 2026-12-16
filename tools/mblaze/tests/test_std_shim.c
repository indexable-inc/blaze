/*
 * test_std_shim.c — Comprehensive strict ISO C99 + ASan/UBSan test suite for
 * tools/mblaze/runtime/mblaze_std_shim.{h,c}.
 *
 * Verified at both -O2 and -O0 with:
 *   cc -std=c99 -D_POSIX_C_SOURCE=200809L -DMBLAZE_PTHREADS -pthread -O2 \
 *      -Wall -Wextra -Werror -Wpedantic \
 *      -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/runtime/mblaze_std_shim.c tools/mblaze/tests/test_std_shim.c \
 *      -o /tmp/test_std_shim && /tmp/test_std_shim
 */

#include "mblaze_std_shim.h"

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if MBLAZE_OS_POSIX
#include <unistd.h>
#endif
#if defined(MBLAZE_PTHREADS) && MBLAZE_OS_POSIX && MBLAZE_ATOMICS_HW
#include <pthread.h>
#endif

static uint64_t g_checks = UINT64_C(0);

static void test_fail(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "FAIL: %s at %s:%d\n", expr, file, line);
    abort();
}

#define CHECK(cond)                                                            \
    do {                                                                       \
        g_checks += UINT64_C(1);                                               \
        if (!(cond)) {                                                         \
            test_fail(#cond, __FILE__, __LINE__);                              \
        }                                                                      \
    } while (0)

/* -------------------------------------------------------------------------
 * Panic-hook capture harness (cross-TU via mb_std_set_panic_hook)
 * ------------------------------------------------------------------------- */

typedef struct TestPanicCapture {
    jmp_buf env;
    bool armed;
    bool caught;
    char msg[256];
} TestPanicCapture;

static TestPanicCapture g_panic_cap;

static void test_panic_hook(const char *msg, const char *file, uint32_t line, void *ctx) {
    TestPanicCapture *cap = (TestPanicCapture *)ctx;
    (void)file;
    (void)line;
    if (cap != NULL && cap->armed) {
        size_t n = (msg != NULL) ? strlen(msg) : 0u;
        if (n >= sizeof(cap->msg)) {
            n = sizeof(cap->msg) - 1u;
        }
        if (n > 0u) {
            memcpy(cap->msg, msg, n);
        }
        cap->msg[n] = '\0';
        cap->caught = true;
        cap->armed = false;
        longjmp(cap->env, 1);
    }
}

#define EXPECT_STD_PANIC(code_block)                                           \
    do {                                                                       \
        g_panic_cap.armed = true;                                              \
        g_panic_cap.caught = false;                                            \
        g_panic_cap.msg[0] = '\0';                                             \
        mb_std_set_panic_hook(test_panic_hook, &g_panic_cap);                  \
        if (setjmp(g_panic_cap.env) == 0) {                                    \
            code_block;                                                        \
        }                                                                      \
        g_panic_cap.armed = false;                                             \
        mb_std_set_panic_hook(NULL, NULL);                                     \
        CHECK(g_panic_cap.caught);                                             \
    } while (0)

/* -------------------------------------------------------------------------
 * Destructor tracking helper
 * ------------------------------------------------------------------------- */

static size_t g_drop_calls = 0u;
static uint64_t g_drop_sum = UINT64_C(0);

static void test_u64_drop(void *ptr) {
    uint64_t v = UINT64_C(0);
    memcpy(&v, ptr, sizeof(v));
    g_drop_calls += 1u;
    g_drop_sum += v;
}

/* -------------------------------------------------------------------------
 * 1. Aligned allocator, MbGlobalAlloc, MbBumpAlloc, MbBox
 * ------------------------------------------------------------------------- */

static void test_aligned_alloc_and_arena(void) {
    static const size_t aligns[] = {
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u, 256u, 512u, 1024u, 2048u, 4096u
    };
    size_t i;
    size_t base_count = mb_global_alloc_live_count();
    size_t base_bytes = mb_global_alloc_live_bytes();

    /* Invalid alignments & overflow must fail cleanly. */
    CHECK(mb_alloc_aligned(64u, 0u) == NULL);
    CHECK(mb_alloc_aligned(64u, 3u) == NULL);
    CHECK(mb_alloc_aligned(64u, 48u) == NULL);
    CHECK(mb_alloc_aligned(SIZE_MAX, 64u) == NULL);

    /* Zero-size allocations return aligned non-NULL sentinels without leaking. */
    for (i = 0u; i < sizeof(aligns) / sizeof(aligns[0]); ++i) {
        size_t a = aligns[i];
        void *z = mb_alloc_aligned(0u, a);
        CHECK(z != NULL);
        CHECK(((uintptr_t)z & (uintptr_t)(a - 1u)) == 0u);
        mb_dealloc_aligned(z, 0u, a);
    }
    CHECK(mb_global_alloc_live_count() == base_count);

    /* Real aligned allocations up to 128B (Apple Silicon) and 4096B (page). */
    for (i = 0u; i < sizeof(aligns) / sizeof(aligns[0]); ++i) {
        size_t a = aligns[i];
        size_t sz = 137u + i * 29u;
        uint8_t *p = (uint8_t *)mb_alloc_zeroed(sz, a);
        size_t j;
        uint8_t *grown;
        uint8_t *shrunk;

        CHECK(p != NULL);
        CHECK(((uintptr_t)p & (uintptr_t)(a - 1u)) == 0u);
        for (j = 0u; j < sz; ++j) {
            CHECK(p[j] == 0u);
            p[j] = (uint8_t)((j * 17u + i) & 0xFFu);
        }

        /* Realloc grow preserves prefix and alignment. */
        grown = (uint8_t *)mb_realloc_aligned(p, sz, a, sz * 3u);
        CHECK(grown != NULL);
        CHECK(((uintptr_t)grown & (uintptr_t)(a - 1u)) == 0u);
        for (j = 0u; j < sz; ++j) {
            CHECK(grown[j] == (uint8_t)((j * 17u + i) & 0xFFu));
        }

        /* Realloc shrink preserves prefix and alignment. */
        shrunk = (uint8_t *)mb_realloc_aligned(grown, sz * 3u, a, 64u);
        CHECK(shrunk != NULL);
        CHECK(((uintptr_t)shrunk & (uintptr_t)(a - 1u)) == 0u);
        for (j = 0u; j < 64u; ++j) {
            CHECK(shrunk[j] == (uint8_t)((j * 17u + i) & 0xFFu));
        }

        mb_dealloc_aligned(shrunk, 64u, a);
    }

    /* MbGlobalAlloc layout API */
    {
        MbGlobalAlloc g = mb_global_alloc_new();
        MbLayout l = MbLayout__from_size_align_unchecked(256u, 128u);
        uint8_t *buf = (uint8_t *)mb_global_alloc_zeroed(&g, l);
        CHECK(buf != NULL);
        CHECK(((uintptr_t)buf & 127u) == 0u);
        CHECK(buf[0] == 0u && buf[255] == 0u);
        buf[0] = 0xAAu;
        buf[255] = 0x55u;
        buf = (uint8_t *)mb_global_realloc(&g, buf, l, 512u);
        CHECK(buf != NULL);
        CHECK(((uintptr_t)buf & 127u) == 0u);
        CHECK(buf[0] == 0xAAu && buf[255] == 0x55u);
        mb_global_dealloc(&g, buf, MbLayout__from_size_align_unchecked(512u, 128u));
    }

    /* MbBumpAlloc arena extensions */
    {
        MbBumpAlloc arena = mb_bump_with_capacity(8192u);
        void *p1;
        void *p2;
        void *p3;

        CHECK(arena.base != NULL);
        CHECK(mb_bump_remaining(&arena) == 8192u);

        p1 = mb_bump_alloc_aligned(&arena, 13u, 1u);
        CHECK(p1 != NULL);
        p2 = mb_bump_alloc_zeroed(&arena, 64u, 128u);
        CHECK(p2 != NULL);
        CHECK(((uintptr_t)p2 & 127u) == 0u);
        CHECK(((const uint8_t *)p2)[0] == 0u && ((const uint8_t *)p2)[63] == 0u);
        p3 = mb_bump_alloc_aligned(&arena, 128u, 4096u);
        CHECK(p3 != NULL);
        CHECK(((uintptr_t)p3 & 4095u) == 0u);

        /* Oversized request fails cleanly without corrupting state. */
        CHECK(mb_bump_alloc_aligned(&arena, 16384u, 8u) == NULL);

        mb_bump_reset(&arena);
        CHECK(mb_bump_remaining(&arena) == 8192u);
        mb_bump_free(&arena);
        CHECK(arena.base == NULL && arena.cap == 0u && arena.used == 0u);
    }

    /* MbBox with destructor */
    {
        uint64_t val = UINT64_C(0x123456789ABCDEF0);
        MbBox box = mb_box_new(&val, sizeof(val), 64u);
        uint64_t *p = (uint64_t *)mb_box_as_ptr(&box);
        CHECK(p != NULL);
        CHECK(((uintptr_t)p & 63u) == 0u);
        CHECK(*p == val);

        g_drop_calls = 0u;
        g_drop_sum = UINT64_C(0);
        mb_box_free(&box, test_u64_drop);
        CHECK(g_drop_calls == 1u);
        CHECK(g_drop_sum == val);
        CHECK(mb_box_as_ptr(&box) == NULL);
    }

    CHECK(mb_global_alloc_live_count() == base_count);
    CHECK(mb_global_alloc_live_bytes() == base_bytes);
}

/* -------------------------------------------------------------------------
 * 2. MbVec
 * ------------------------------------------------------------------------- */

typedef struct Aligned128Item {
    uint64_t id;
    uint8_t pad[120];
} Aligned128Item;

static void test_vec(void) {
    MbVec v = mb_vec_new(sizeof(uint64_t), sizeof(uint64_t));
    size_t i;
    uint64_t out = UINT64_C(0);

    CHECK(mb_vec_is_empty(&v));
    CHECK(mb_vec_len(&v) == 0u);

    /* Push 100 items and verify deterministic doubling growth. */
    for (i = 0u; i < 100u; ++i) {
        uint64_t x = (uint64_t)i * UINT64_C(10);
        CHECK(mb_vec_push(&v, &x));
    }
    CHECK(mb_vec_len(&v) == 100u);
    CHECK(mb_vec_cap(&v) == 128u);

    /* Self-push across capacity boundary */
    CHECK(mb_vec_shrink_to_fit(&v));
    CHECK(mb_vec_cap(&v) == 100u);
    CHECK(mb_vec_push(&v, mb_vec_get(&v, 7u)));
    CHECK(*(const uint64_t *)mb_vec_get(&v, 100u) == UINT64_C(70));

    /* Pop */
    CHECK(mb_vec_pop(&v, &out));
    CHECK(out == UINT64_C(70));
    CHECK(mb_vec_len(&v) == 100u);

    /* Insert at front, middle, end, and reject out-of-bounds */
    {
        uint64_t a = UINT64_C(9991);
        uint64_t b = UINT64_C(9992);
        uint64_t c = UINT64_C(9993);
        CHECK(mb_vec_insert(&v, 0u, &a));
        CHECK(mb_vec_insert(&v, 50u, &b));
        CHECK(mb_vec_insert(&v, mb_vec_len(&v), &c));
        CHECK(!mb_vec_insert(&v, mb_vec_len(&v) + 1u, &a));
        CHECK(*(const uint64_t *)mb_vec_get(&v, 0u) == a);
        CHECK(*(const uint64_t *)mb_vec_get(&v, 50u) == b);
        CHECK(*(const uint64_t *)mb_vec_get(&v, mb_vec_len(&v) - 1u) == c);
    }

    /* Remove (preserves order) & swap_remove (O(1) swaps last into slot) */
    CHECK(mb_vec_remove(&v, 0u, &out));
    CHECK(out == UINT64_C(9991));
    CHECK(*(const uint64_t *)mb_vec_get(&v, 0u) == UINT64_C(0));

    CHECK(mb_vec_swap_remove(&v, 0u, &out));
    CHECK(out == UINT64_C(0));
    CHECK(*(const uint64_t *)mb_vec_get(&v, 0u) == UINT64_C(9993));
    CHECK(!mb_vec_remove(&v, mb_vec_len(&v), &out));
    CHECK(!mb_vec_swap_remove(&v, mb_vec_len(&v), &out));

    /* Extend from slice, resize, clear */
    {
        uint64_t extra[4] = { UINT64_C(1), UINT64_C(2), UINT64_C(3), UINT64_C(4) };
        uint64_t fill = UINT64_C(42);
        mb_vec_clear(&v);
        CHECK(mb_vec_is_empty(&v));
        CHECK(mb_vec_extend_from_slice(&v, extra, 4u));
        CHECK(mb_vec_len(&v) == 4u);
        CHECK(mb_vec_resize(&v, 8u, &fill));
        CHECK(mb_vec_len(&v) == 8u);
        CHECK(*(const uint64_t *)mb_vec_get(&v, 3u) == UINT64_C(4));
        CHECK(*(const uint64_t *)mb_vec_get(&v, 4u) == UINT64_C(42));
        CHECK(*(const uint64_t *)mb_vec_get(&v, 7u) == UINT64_C(42));
        CHECK(mb_vec_resize(&v, 2u, NULL));
        CHECK(mb_vec_len(&v) == 2u);
        CHECK(!mb_vec_reserve(&v, SIZE_MAX));
    }

    g_drop_calls = 0u;
    g_drop_sum = UINT64_C(0);
    mb_vec_free_with_drop(&v, test_u64_drop);
    CHECK(g_drop_calls == 2u);
    CHECK(g_drop_sum == UINT64_C(3));

    /* Over-aligned 128-byte element vector */
    {
        MbVec av = mb_vec_new(sizeof(Aligned128Item), 128u);
        for (i = 0u; i < 32u; ++i) {
            Aligned128Item item;
            memset(&item, 0, sizeof(item));
            item.id = (uint64_t)i + UINT64_C(100);
            CHECK(mb_vec_push(&av, &item));
            CHECK(((uintptr_t)av.ptr & 127u) == 0u);
        }
        CHECK(((const Aligned128Item *)mb_vec_get(&av, 31u))->id == UINT64_C(131));
        mb_vec_free(&av);
    }

    /* Zero-sized element vector */
    {
        MbVec zv = mb_vec_new(0u, 8u);
        CHECK(mb_vec_push(&zv, NULL));
        CHECK(mb_vec_push(&zv, NULL));
        CHECK(mb_vec_len(&zv) == 2u);
        CHECK(mb_vec_pop(&zv, NULL));
        CHECK(mb_vec_len(&zv) == 1u);
        mb_vec_free(&zv);
    }
}

/* -------------------------------------------------------------------------
 * 3. MbString & UTF-8 validation
 * ------------------------------------------------------------------------- */

static void test_string(void) {
    static const uint8_t valid_utf8[] = {
        'H', 'i', ' ', 0xC3u, 0xA9u, ' ', 0xE2u, 0x98u, 0x83u, ' ', 0xF0u, 0x9Fu, 0x94u, 0xA5u
    };
    static const uint8_t bad_overlong[] = { 0xC0u, 0x80u };
    static const uint8_t bad_surrogate[] = { 0xEDu, 0xA0u, 0x80u };
    static const uint8_t bad_trunc[] = { 0xE2u, 0x98u };
    static const uint8_t bad_range[] = { 0xF4u, 0x90u, 0x80u, 0x80u };

    MbString s = mb_string_new();
    MbString bad = mb_string_new();
    MbString cloned;

    CHECK(mb_utf8_is_valid(valid_utf8, sizeof(valid_utf8)));
    CHECK(!mb_utf8_is_valid(bad_overlong, sizeof(bad_overlong)));
    CHECK(!mb_utf8_is_valid(bad_surrogate, sizeof(bad_surrogate)));
    CHECK(!mb_utf8_is_valid(bad_trunc, sizeof(bad_trunc)));
    CHECK(!mb_utf8_is_valid(bad_range, sizeof(bad_range)));

    CHECK(!mb_string_from_utf8(bad_surrogate, sizeof(bad_surrogate), &bad));
    CHECK(bad.ptr == NULL && bad.len == 0u);

    CHECK(mb_string_from_utf8(valid_utf8, sizeof(valid_utf8), &s));
    CHECK(s.len == sizeof(valid_utf8));
    CHECK(mb_string_as_str(&s).len == sizeof(valid_utf8));

    /* Build identical byte sequence via push_str / push_char */
    {
        MbString built = mb_string_new();
        CHECK(mb_string_push_cstr(&built, "Hi "));
        CHECK(mb_string_push_char(&built, 0x00E9u));   /* é (2 bytes) */
        CHECK(mb_string_push_char(&built, (uint32_t)' '));
        CHECK(mb_string_push_char(&built, 0x2603u));   /* ☃ (3 bytes) */
        CHECK(mb_string_push_char(&built, (uint32_t)' '));
        CHECK(mb_string_push_char(&built, 0x1F525u));  /* 🔥 (4 bytes) */
        CHECK(!mb_string_push_char(&built, 0xD800u));  /* invalid surrogate */
        CHECK(!mb_string_push_char(&built, 0x110000u));/* out of Unicode range */
        CHECK(built.len == s.len);
        CHECK(memcmp(built.ptr, s.ptr, s.len) == 0);
        mb_string_free(&built);
    }

    /* fmt append + truncate + clear + clone */
    mb_string_clear(&s);
    CHECK(s.len == 0u);
    CHECK(strcmp(mb_string_as_cstr(&s), "") == 0);
    CHECK(mb_string_push_fmt(&s, "crate=%s count=%lu hex=0x%x", "blaze-bootstrap", 85UL, 0xBEEFu));
    CHECK(strcmp(mb_string_as_cstr(&s), "crate=blaze-bootstrap count=85 hex=0xbeef") == 0);

    cloned = mb_string_clone(&s);
    CHECK(strcmp(mb_string_as_cstr(&cloned), mb_string_as_cstr(&s)) == 0);
    mb_string_truncate(&cloned, 5u);
    CHECK(strcmp(mb_string_as_cstr(&cloned), "crate") == 0);

    mb_string_free(&cloned);
    mb_string_free(&s);
}

/* -------------------------------------------------------------------------
 * 4. MbArc (atomic refcount + destructor + over-aligned payload)
 * ------------------------------------------------------------------------- */

static void test_arc(void) {
    uint64_t val = UINT64_C(7777);
    MbArc a;
    MbArc b;
    MbArc c;

    g_drop_calls = 0u;
    g_drop_sum = UINT64_C(0);

    a = mb_arc_new(&val, sizeof(val), 128u, test_u64_drop);
    CHECK(a.inner != NULL);
    CHECK(((uintptr_t)mb_arc_deref(&a) & 127u) == 0u);
    CHECK(*(const uint64_t *)mb_arc_deref(&a) == UINT64_C(7777));
    CHECK(mb_arc_strong_count(&a) == 1u);

    /* Unique owner can get_mut */
    {
        uint64_t *mut_p = (uint64_t *)mb_arc_get_mut(&a);
        CHECK(mut_p != NULL);
        *mut_p = UINT64_C(8888);
    }

    b = mb_arc_clone(&a);
    c = mb_arc_clone(&b);
    CHECK(mb_arc_strong_count(&a) == 3u);
    CHECK(mb_arc_ptr_eq(&a, &b));
    CHECK(mb_arc_ptr_eq(&b, &c));
    CHECK(mb_arc_get_mut(&a) == NULL);

    mb_arc_drop(&b);
    CHECK(mb_arc_strong_count(&a) == 2u);
    CHECK(g_drop_calls == 0u);

    mb_arc_drop(&c);
    CHECK(mb_arc_strong_count(&a) == 1u);
    CHECK(mb_arc_get_mut(&a) != NULL);
    CHECK(g_drop_calls == 0u);

    mb_arc_drop(&a);
    CHECK(a.inner == NULL);
    CHECK(g_drop_calls == 1u);
    CHECK(g_drop_sum == UINT64_C(8888));
}

/* -------------------------------------------------------------------------
 * 5. MbRefCell (shared/mut borrow tracking + panic on aliasing violation)
 * ------------------------------------------------------------------------- */

static void test_refcell(void) {
    uint64_t init = UINT64_C(100);
    MbRefCell cell = mb_refcell_new(&init, sizeof(init), sizeof(init), test_u64_drop);
    MbRef r1;
    MbRef r2;
    MbRefMut rm;
    MbRef r_tmp;
    MbRefMut rm_tmp;

    CHECK(mb_refcell_borrow_state(&cell) == 0);

    /* Multiple shared borrows succeed */
    r1 = mb_refcell_borrow(&cell);
    r2 = mb_refcell_borrow(&cell);
    CHECK(mb_refcell_borrow_state(&cell) == 2);
    CHECK(*(const uint64_t *)r1.ptr == UINT64_C(100));
    CHECK(*(const uint64_t *)r2.ptr == UINT64_C(100));

    /* try_borrow_mut fails while shared-borrowed */
    CHECK(!mb_refcell_try_borrow_mut(&cell, &rm_tmp));

    /* borrow_mut panics while shared-borrowed! */
    EXPECT_STD_PANIC({ (void)mb_refcell_borrow_mut(&cell); });
    CHECK(strstr(g_panic_cap.msg, "already borrowed") != NULL);

    mb_ref_drop(&r1);
    CHECK(mb_refcell_borrow_state(&cell) == 1);
    mb_ref_drop(&r2);
    CHECK(mb_refcell_borrow_state(&cell) == 0);

    /* Exclusive mutable borrow succeeds */
    rm = mb_refcell_borrow_mut(&cell);
    CHECK(mb_refcell_borrow_state(&cell) == -1);
    *(uint64_t *)rm.ptr = UINT64_C(250);

    /* try_borrow and try_borrow_mut fail while mutably borrowed */
    CHECK(!mb_refcell_try_borrow(&cell, &r_tmp));
    CHECK(!mb_refcell_try_borrow_mut(&cell, &rm_tmp));

    /* borrow and borrow_mut BOTH panic while mutably borrowed! */
    EXPECT_STD_PANIC({ (void)mb_refcell_borrow(&cell); });
    CHECK(strstr(g_panic_cap.msg, "already mutably borrowed") != NULL);

    EXPECT_STD_PANIC({ (void)mb_refcell_borrow_mut(&cell); });
    CHECK(strstr(g_panic_cap.msg, "already borrowed") != NULL);

    mb_ref_mut_drop(&rm);
    CHECK(mb_refcell_borrow_state(&cell) == 0);
    CHECK(*(uint64_t *)mb_refcell_get_mut(&cell) == UINT64_C(250));

    g_drop_calls = 0u;
    g_drop_sum = UINT64_C(0);
    mb_refcell_free(&cell);
    CHECK(g_drop_calls == 1u);
    CHECK(g_drop_sum == UINT64_C(250));

    /* Stack-backed zero-heap-alloc RefCell */
    {
        uint32_t backing = 17u;
        MbRefCell inline_cell = mb_refcell_from_storage(&backing, sizeof(backing), sizeof(backing));
        MbRefMut guard = mb_refcell_borrow_mut(&inline_cell);
        *(uint32_t *)guard.ptr = 99u;
        mb_ref_mut_drop(&guard);
        CHECK(backing == 99u);
        mb_refcell_free(&inline_cell);
    }
}

/* -------------------------------------------------------------------------
 * 6. Deterministic Hashing & MbHashMap (5,000 keys + determinism check)
 * ------------------------------------------------------------------------- */

typedef struct BigKey {
    uint8_t bytes[300];
} BigKey;

static void test_hashmap(void) {
    /* Official SipHash-2-4 test vector: key=00..0f, msg=00..0e (15 bytes) */
    {
        uint8_t msg[15];
        size_t i;
        uint64_t k0 = UINT64_C(0x0706050403020100);
        uint64_t k1 = UINT64_C(0x0f0e0d0c0b0a0908);
        uint64_t h;
        for (i = 0u; i < 15u; ++i) {
            msg[i] = (uint8_t)i;
        }
        h = mb_hash_siphash24(msg, 15u, k0, k1);
        CHECK(h == UINT64_C(0xa129ca6149be45e5));
        CHECK(mb_hash_fnv1a_64("blaze", 5u, UINT64_C(0)) ==
              mb_hash_fnv1a_64("blaze", 5u, UINT64_C(0)));
        CHECK(mb_hash_fnv1a_64("blaze", 5u, UINT64_C(1)) !=
              mb_hash_fnv1a_64("blaze", 5u, UINT64_C(2)));
    }

    /* 5,000-key insert / lookup / update / delete / re-insert + determinism */
    {
        const size_t N = 5000u;
        MbHashMap m1 = mb_hashmap_new(sizeof(uint64_t), sizeof(uint64_t),
                                      sizeof(uint64_t), sizeof(uint64_t),
                                      NULL, NULL, NULL);
        MbHashMap m2 = mb_hashmap_new(sizeof(uint64_t), sizeof(uint64_t),
                                      sizeof(uint64_t), sizeof(uint64_t),
                                      NULL, NULL, NULL);
        size_t i;

        for (i = 0u; i < N; ++i) {
            uint64_t k = (uint64_t)((i * 2654435761u) & 0xFFFFFFFFu) + ((uint64_t)i << 32u);
            uint64_t v = (uint64_t)i * UINT64_C(3) + UINT64_C(7);
            bool rep1 = false;
            bool rep2 = false;
            CHECK(mb_hashmap_insert(&m1, &k, &v, NULL, &rep1));
            CHECK(mb_hashmap_insert(&m2, &k, &v, NULL, &rep2));
            CHECK(!rep1 && !rep2);
        }
        CHECK(mb_hashmap_len(&m1) == N);
        CHECK(mb_hashmap_len(&m2) == N);

        /* Lookup all 5,000 keys */
        for (i = 0u; i < N; ++i) {
            uint64_t k = (uint64_t)((i * 2654435761u) & 0xFFFFFFFFu) + ((uint64_t)i << 32u);
            uint64_t *vp = (uint64_t *)mb_hashmap_get(&m1, &k);
            CHECK(vp != NULL);
            CHECK(*vp == (uint64_t)i * UINT64_C(3) + UINT64_C(7));
        }

        /* Update first 1,000 keys */
        for (i = 0u; i < 1000u; ++i) {
            uint64_t k = (uint64_t)((i * 2654435761u) & 0xFFFFFFFFu) + ((uint64_t)i << 32u);
            uint64_t nv = (uint64_t)i * UINT64_C(11);
            uint64_t old = UINT64_C(0);
            bool rep = false;
            CHECK(mb_hashmap_insert(&m1, &k, &nv, &old, &rep));
            CHECK(rep);
            CHECK(old == (uint64_t)i * UINT64_C(3) + UINT64_C(7));
            CHECK(mb_hashmap_insert(&m2, &k, &nv, NULL, NULL));
        }
        CHECK(mb_hashmap_len(&m1) == N);

        /* Delete all 2,500 odd-index keys (stresses Robin-Hood backward shift) */
        for (i = 1u; i < N; i += 2u) {
            uint64_t k = (uint64_t)((i * 2654435761u) & 0xFFFFFFFFu) + ((uint64_t)i << 32u);
            uint64_t removed = UINT64_C(0);
            CHECK(mb_hashmap_remove(&m1, &k, &removed));
            CHECK(mb_hashmap_remove(&m2, &k, NULL));
            CHECK(!mb_hashmap_remove(&m1, &k, NULL));
            if (i < 1000u) {
                CHECK(removed == (uint64_t)i * UINT64_C(11));
            } else {
                CHECK(removed == (uint64_t)i * UINT64_C(3) + UINT64_C(7));
            }
        }
        CHECK(mb_hashmap_len(&m1) == 2500u);
        CHECK(mb_hashmap_len(&m2) == 2500u);

        /* Verify surviving even keys and missing odd keys */
        for (i = 0u; i < N; ++i) {
            uint64_t k = (uint64_t)((i * 2654435761u) & 0xFFFFFFFFu) + ((uint64_t)i << 32u);
            uint64_t *vp = (uint64_t *)mb_hashmap_get(&m1, &k);
            if ((i & 1u) == 1u) {
                CHECK(vp == NULL);
            } else {
                uint64_t expected = (i < 1000u)
                    ? ((uint64_t)i * UINT64_C(11))
                    : ((uint64_t)i * UINT64_C(3) + UINT64_C(7));
                CHECK(vp != NULL && *vp == expected);
            }
        }

        /* Bit-for-bit iteration determinism across independent instances */
        {
            MbHashMapIter it1 = mb_hashmap_iter(&m1);
            MbHashMapIter it2 = mb_hashmap_iter(&m2);
            const void *k1 = NULL;
            const void *k2 = NULL;
            void *v1 = NULL;
            void *v2 = NULL;
            size_t count = 0u;

            while (mb_hashmap_iter_next(&it1, &k1, &v1)) {
                CHECK(mb_hashmap_iter_next(&it2, &k2, &v2));
                CHECK(*(const uint64_t *)k1 == *(const uint64_t *)k2);
                CHECK(*(const uint64_t *)v1 == *(const uint64_t *)v2);
                count += 1u;
            }
            CHECK(!mb_hashmap_iter_next(&it2, &k2, &v2));
            CHECK(count == 2500u);
        }

        mb_hashmap_free(&m1, NULL, NULL);
        mb_hashmap_free(&m2, NULL, NULL);
    }

    /* C-string keys + >256B struct key (exercises heap swap scratch) + HashSet (val_size==0) */
    {
        MbHashMap sm = mb_hashmap_new(sizeof(const char *), sizeof(const char *),
                                      sizeof(uint32_t), sizeof(uint32_t),
                                      mb_hash_cstr, mb_eq_cstr, NULL);
        const char *k_a = "blaze-core";
        const char *k_b = "blaze-bootstrap";
        uint32_t v_a = 1u;
        uint32_t v_b = 2u;
        CHECK(mb_hashmap_insert(&sm, &k_a, &v_a, NULL, NULL));
        CHECK(mb_hashmap_insert(&sm, &k_b, &v_b, NULL, NULL));
        CHECK(*(uint32_t *)mb_hashmap_get(&sm, &k_b) == 2u);
        mb_hashmap_free(&sm, NULL, NULL);

        /* >256-byte keys */
        {
            MbHashMap bm = mb_hashmap_new(sizeof(BigKey), 1u, sizeof(uint64_t), sizeof(uint64_t),
                                          NULL, NULL, NULL);
            size_t i;
            for (i = 0u; i < 64u; ++i) {
                BigKey bk;
                uint64_t bv = (uint64_t)i;
                memset(&bk, (int)(i & 0xFFu), sizeof(bk));
                bk.bytes[0] = (uint8_t)i;
                bk.bytes[299] = (uint8_t)(255u - i);
                CHECK(mb_hashmap_insert(&bm, &bk, &bv, NULL, NULL));
            }
            CHECK(mb_hashmap_len(&bm) == 64u);
            mb_hashmap_free(&bm, NULL, NULL);
        }

        /* HashSet (val_size == 0) */
        {
            MbHashMap set = mb_hashmap_new(sizeof(uint64_t), sizeof(uint64_t), 0u, 1u,
                                           NULL, NULL, NULL);
            uint64_t k1 = UINT64_C(42);
            uint64_t k2 = UINT64_C(99);
            CHECK(mb_hashmap_insert(&set, &k1, NULL, NULL, NULL));
            CHECK(mb_hashmap_contains_key(&set, &k1));
            CHECK(!mb_hashmap_contains_key(&set, &k2));
            CHECK(mb_hashmap_remove(&set, &k1, NULL));
            CHECK(!mb_hashmap_contains_key(&set, &k1));
            mb_hashmap_free(&set, NULL, NULL);
        }
    }
}

/* -------------------------------------------------------------------------
 * 7. Sorted Deterministic MbBTreeMap (2,000 keys + full structural verifier)
 * ------------------------------------------------------------------------- */

static size_t verify_btree_node(const MbBTreeMap *map,
                                const MbBTreeNode *node,
                                bool is_root,
                                bool has_min,
                                uint64_t min_k,
                                bool has_max,
                                uint64_t max_k,
                                size_t depth,
                                size_t *leaf_depth_out) {
    size_t i;
    size_t count = node->num_keys;
    uint64_t prev = UINT64_C(0);

    CHECK(node->num_keys <= MB_BTREE_MAX_KEYS);
    if (!is_root) {
        CHECK(node->num_keys >= MB_BTREE_MIN_KEYS);
    } else {
        CHECK(node->num_keys >= 1u);
    }

    for (i = 0u; i < node->num_keys; ++i) {
        uint64_t k = UINT64_C(0);
        memcpy(&k, node->keys + i * sizeof(uint64_t), sizeof(k));
        if (i > 0u) {
            CHECK(k > prev);
        }
        if (has_min) {
            CHECK(k > min_k);
        }
        if (has_max) {
            CHECK(k < max_k);
        }
        prev = k;
    }

    if (node->is_leaf) {
        if (*leaf_depth_out == SIZE_MAX) {
            *leaf_depth_out = depth;
        } else {
            CHECK(*leaf_depth_out == depth);
        }
    } else {
        for (i = 0u; i <= node->num_keys; ++i) {
            bool c_has_min = has_min;
            uint64_t c_min = min_k;
            bool c_has_max = has_max;
            uint64_t c_max = max_k;
            if (i > 0u) {
                c_has_min = true;
                memcpy(&c_min, node->keys + (i - 1u) * sizeof(uint64_t), sizeof(c_min));
            }
            if (i < node->num_keys) {
                c_has_max = true;
                memcpy(&c_max, node->keys + i * sizeof(uint64_t), sizeof(c_max));
            }
            CHECK(node->children[i] != NULL);
            count += verify_btree_node(map, node->children[i], false,
                                       c_has_min, c_min, c_has_max, c_max,
                                       depth + 1u, leaf_depth_out);
        }
    }
    return count;
}

static void verify_btree_invariants(const MbBTreeMap *map) {
    if (map->root == NULL) {
        CHECK(map->len == 0u);
        return;
    }
    {
        size_t leaf_depth = SIZE_MAX;
        size_t total = verify_btree_node(map, map->root, true,
                                         false, UINT64_C(0), false, UINT64_C(0),
                                         0u, &leaf_depth);
        CHECK(total == map->len);
    }
}

static void test_btreemap(void) {
    const size_t N = 2000u;
    MbBTreeMap map = mb_btreemap_new(sizeof(uint64_t), sizeof(uint64_t),
                                     sizeof(uint64_t), sizeof(uint64_t),
                                     mb_cmp_u64, NULL);
    size_t i;

    /* Insert 2,000 keys in deterministic permuted order (gcd(1009, 2000) == 1) */
    for (i = 0u; i < N; ++i) {
        uint64_t k = (uint64_t)((i * 1009u + 37u) % N);
        uint64_t v = k * UINT64_C(100) + UINT64_C(1);
        bool replaced = false;
        CHECK(mb_btreemap_insert(&map, &k, &v, NULL, &replaced));
        CHECK(!replaced);
        if ((i % 400u) == 399u) {
            verify_btree_invariants(&map);
        }
    }
    CHECK(mb_btreemap_len(&map) == N);
    verify_btree_invariants(&map);

    /* Verify strictly sorted in-order iteration yields 0..1999 */
    {
        MbBTreeIter it = mb_btreemap_iter(&map);
        const void *kp = NULL;
        void *vp = NULL;
        uint64_t expected = UINT64_C(0);
        while (mb_btreemap_iter_next(&it, &kp, &vp)) {
            uint64_t k = *(const uint64_t *)kp;
            uint64_t v = *(const uint64_t *)vp;
            CHECK(k == expected);
            CHECK(v == expected * UINT64_C(100) + UINT64_C(1));
            expected += UINT64_C(1);
        }
        CHECK(expected == (uint64_t)N);
    }

    /* Update existing keys */
    for (i = 0u; i < 200u; ++i) {
        uint64_t k = (uint64_t)i;
        uint64_t nv = k * UINT64_C(200);
        uint64_t old = UINT64_C(0);
        bool replaced = false;
        CHECK(mb_btreemap_insert(&map, &k, &nv, &old, &replaced));
        CHECK(replaced);
        CHECK(old == k * UINT64_C(100) + UINT64_C(1));
    }
    CHECK(mb_btreemap_len(&map) == N);

    /* Removing missing keys must return false and preserve all B-Tree invariants */
    for (i = 0u; i < 200u; ++i) {
        uint64_t missing = (uint64_t)(N + i + 10u);
        CHECK(!mb_btreemap_remove(&map, &missing, NULL));
    }
    verify_btree_invariants(&map);

    /* Delete 1,500 keys in a different permuted order (gcd(733, 2000) == 1) */
    for (i = 0u; i < 1500u; ++i) {
        uint64_t k = (uint64_t)((i * 733u + 11u) % N);
        uint64_t removed = UINT64_C(0);
        uint64_t expected = (k < UINT64_C(200))
            ? (k * UINT64_C(200))
            : (k * UINT64_C(100) + UINT64_C(1));
        CHECK(mb_btreemap_remove(&map, &k, &removed));
        CHECK(removed == expected);
        CHECK(!mb_btreemap_contains_key(&map, &k));
        if ((i % 250u) == 249u) {
            verify_btree_invariants(&map);
        }
    }
    CHECK(mb_btreemap_len(&map) == 500u);
    verify_btree_invariants(&map);

    /* Verify remaining 500 keys iterate strictly ascending and match lookup */
    {
        MbBTreeIter it = mb_btreemap_iter(&map);
        const void *kp = NULL;
        void *vp = NULL;
        size_t count = 0u;
        uint64_t prev = UINT64_C(0);
        while (mb_btreemap_iter_next(&it, &kp, &vp)) {
            uint64_t k = *(const uint64_t *)kp;
            uint64_t *found = (uint64_t *)mb_btreemap_get(&map, &k);
            CHECK(found != NULL && *found == *(const uint64_t *)vp);
            if (count > 0u) {
                CHECK(k > prev);
            }
            prev = k;
            count += 1u;
        }
        CHECK(count == 500u);
    }

    /* Delete final 500 keys down to empty tree */
    for (i = 1500u; i < N; ++i) {
        uint64_t k = (uint64_t)((i * 733u + 11u) % N);
        CHECK(mb_btreemap_remove(&map, &k, NULL));
    }
    CHECK(mb_btreemap_len(&map) == 0u);
    CHECK(map.root == NULL);
    verify_btree_invariants(&map);
    mb_btreemap_free(&map, NULL, NULL);

    /* String-keyed BTreeMap sorted order check */
    {
        static const char *names[5] = { "zeta", "alpha", "mu", "beta", "omega" };
        static const char *sorted[5] = { "alpha", "beta", "mu", "omega", "zeta" };
        MbBTreeMap sm = mb_btreemap_new(sizeof(const char *), sizeof(const char *),
                                        sizeof(uint32_t), sizeof(uint32_t),
                                        mb_cmp_cstr, NULL);
        MbBTreeIter it;
        const void *kp = NULL;
        void *vp = NULL;
        size_t idx = 0u;

        for (i = 0u; i < 5u; ++i) {
            uint32_t v = (uint32_t)i;
            CHECK(mb_btreemap_insert(&sm, &names[i], &v, NULL, NULL));
        }
        it = mb_btreemap_iter(&sm);
        while (mb_btreemap_iter_next(&it, &kp, &vp)) {
            const char *s = *(const char *const *)kp;
            CHECK(strcmp(s, sorted[idx]) == 0);
            idx += 1u;
        }
        CHECK(idx == 5u);
        mb_btreemap_free(&sm, NULL, NULL);
    }
}

/* -------------------------------------------------------------------------
 * 8. Host CLI / Filesystem / Path / Env / IO
 * ------------------------------------------------------------------------- */

static void test_path_helpers(void) {
    MbString out = mb_string_new();

    /* mb_std_path_join (POSIX & Windows) */
    out = mb_std_path_join("crates/blaze-bootstrap", "src/main.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "crates/blaze-bootstrap/src/main.rs") == 0);
    mb_string_free(&out);

    out = mb_std_path_join("crates/blaze-bootstrap/", "src/main.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "crates/blaze-bootstrap/src/main.rs") == 0);
    mb_string_free(&out);

    out = mb_std_path_join("a/b", "/abs/path.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "/abs/path.rs") == 0);
    mb_string_free(&out);

    out = mb_std_path_join("C:\\work\\blaze", "main.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "C:\\work\\blaze\\main.rs") == 0);
    mb_string_free(&out);

    out = mb_std_path_join("C:\\work\\blaze\\", "main.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "C:\\work\\blaze\\main.rs") == 0);
    mb_string_free(&out);

    out = mb_std_path_join("a/b", "D:\\root\\x.rs");
    CHECK(strcmp(mb_string_as_cstr(&out), "D:\\root\\x.rs") == 0);
    mb_string_free(&out);

    /* mb_std_path_parent */
    CHECK(mb_std_path_parent("/a/b/c.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "/a/b") == 0);
    mb_string_free(&out);

    CHECK(mb_std_path_parent("/a/b/", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "/a") == 0);
    mb_string_free(&out);

    CHECK(mb_std_path_parent("/only", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "/") == 0);
    mb_string_free(&out);

    CHECK(!mb_std_path_parent("/", &out));
    mb_string_free(&out);

    CHECK(mb_std_path_parent("C:\\dir\\file.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "C:\\dir") == 0);
    mb_string_free(&out);

    CHECK(mb_std_path_parent("C:\\file.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "C:\\") == 0);
    mb_string_free(&out);

    CHECK(!mb_std_path_parent("C:\\", &out));
    mb_string_free(&out);

    CHECK(mb_std_path_parent("single.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "") == 0);
    mb_string_free(&out);

    /* mb_std_path_file_name */
    CHECK(mb_std_path_file_name("/a/b/main.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "main.rs") == 0);
    mb_string_free(&out);

    CHECK(mb_std_path_file_name("C:\\dir\\sub\\", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "sub") == 0);
    mb_string_free(&out);

    CHECK(!mb_std_path_file_name("/", &out));
    mb_string_free(&out);
    CHECK(!mb_std_path_file_name("a/b/..", &out));
    mb_string_free(&out);
    CHECK(!mb_std_path_file_name("C:", &out));
    mb_string_free(&out);

    /* mb_std_path_extension */
    CHECK(mb_std_path_extension("/a/b/lib.rs", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "rs") == 0);
    mb_string_free(&out);

    CHECK(mb_std_path_extension("C:\\pkg\\archive.tar.gz", &out));
    CHECK(strcmp(mb_string_as_cstr(&out), "gz") == 0);
    mb_string_free(&out);

    CHECK(!mb_std_path_extension("/a/b/.gitignore", &out));
    mb_string_free(&out);

    CHECK(!mb_std_path_extension("/a.b/noext", &out));
    mb_string_free(&out);
}

#if defined(MBLAZE_PTHREADS) && MBLAZE_OS_POSIX && MBLAZE_ATOMICS_HW
static void *read_on_worker(void *path) {
    uint8_t *buf = NULL;
    size_t len = 0u;
    bool ok = mb_std_fs_read_to_vec((const char *)path, &buf, &len);
    mb_std_fs_free_buf(buf);
    return ok && mb_std_last_os_err() == MB_OS_OK ? path : NULL;
}
#endif

static void test_host_cli_env_fs(void) {
    /* CLI args */
    {
        static const char *const fake_argv[3] = { "mblaze", "--release", "crates/blaze-bootstrap" };
        mb_std_init_args(3, fake_argv);
        CHECK(mb_std_arg_count() == 3u);
        CHECK(strcmp(mb_std_arg_get(0u), "mblaze") == 0);
        CHECK(strcmp(mb_std_arg_get(1u), "--release") == 0);
        CHECK(strcmp(mb_std_arg_get(2u), "crates/blaze-bootstrap") == 0);
        CHECK(mb_std_arg_get(3u) == NULL);
    }

    /* Env vars */
    {
        MbString val = mb_string_new();
        CHECK(mb_std_env_set_var("MBLAZE_STD_SHIM_TEST_VAR", "deterministic_2040"));
        CHECK(mb_std_env_var("MBLAZE_STD_SHIM_TEST_VAR", &val));
        CHECK(strcmp(mb_string_as_cstr(&val), "deterministic_2040") == 0);
        mb_string_free(&val);

        CHECK(mb_std_env_remove_var("MBLAZE_STD_SHIM_TEST_VAR"));
        CHECK(!mb_std_env_var("MBLAZE_STD_SHIM_TEST_VAR", &val));
        mb_string_free(&val);
    }

    /* stdout/stderr zero-byte write & flush */
    CHECK(mb_std_stdout_write("", 0u));
    CHECK(mb_std_stderr_write("", 0u));
    CHECK(mb_std_stdout_flush());
    CHECK(mb_std_stderr_flush());

    /* Filesystem round-trip & lexicographically sorted read_dir in /tmp */
    {
        MbString root = mb_string_new();
        MbString nested;
        MbString f_bin;
        MbString f_empty;
        MbString f_zeta;
        MbString f_alpha;
        MbString f_first;
        MbString sub_dir;
        uint8_t *read_buf = NULL;
        size_t read_len = 0u;
        MbDirEntries entries;
        static const uint8_t payload[12] = {
            'B', 'L', 'A', 'Z', 'E', 0x00u, 0x01u, 0xFEu, 0xFFu, '!', '\n', 'Z'
        };
        unsigned long pid_num = 1UL;

#if MBLAZE_OS_POSIX
        pid_num = (unsigned long)getpid();
#elif MBLAZE_OS_WINDOWS
        pid_num = (unsigned long)GetCurrentProcessId();
#endif

        CHECK(mb_string_push_fmt(&root, "/tmp/mblaze_std_shim_test_%lu", pid_num));
        if (mb_std_fs_exists(mb_string_as_cstr(&root))) {
            CHECK(mb_std_fs_remove_dir_all(mb_string_as_cstr(&root)));
        }

        nested = mb_std_path_join(mb_string_as_cstr(&root), "nested/a/b");
        CHECK(mb_std_fs_create_dir_all(mb_string_as_cstr(&nested)));
        CHECK(mb_std_fs_exists(mb_string_as_cstr(&nested)));
        CHECK(mb_std_fs_is_dir(mb_string_as_cstr(&nested)));
        CHECK(!mb_std_fs_is_file(mb_string_as_cstr(&nested)));

        /* Binary file round-trip (with embedded NUL bytes) */
        f_bin = mb_std_path_join(mb_string_as_cstr(&nested), "blob.bin");
        CHECK(mb_std_fs_write_all(mb_string_as_cstr(&f_bin), payload, sizeof(payload)));
        CHECK(mb_std_fs_exists(mb_string_as_cstr(&f_bin)));
        CHECK(mb_std_fs_is_file(mb_string_as_cstr(&f_bin)));
        CHECK(!mb_std_fs_is_dir(mb_string_as_cstr(&f_bin)));

        CHECK(mb_std_fs_read_to_vec(mb_string_as_cstr(&f_bin), &read_buf, &read_len));
        CHECK(read_buf != NULL);
        CHECK(read_len == sizeof(payload));
        CHECK(memcmp(read_buf, payload, sizeof(payload)) == 0);
        mb_std_fs_free_buf(read_buf);
        read_buf = NULL;

        /* Empty 0-byte file round-trip */
        f_empty = mb_std_path_join(mb_string_as_cstr(&nested), "empty.dat");
        CHECK(mb_std_fs_write_all(mb_string_as_cstr(&f_empty), "", 0u));
        CHECK(mb_std_fs_read_to_vec(mb_string_as_cstr(&f_empty), &read_buf, &read_len));
        CHECK(read_buf != NULL);
        CHECK(read_len == 0u);
        mb_std_fs_free_buf(read_buf);
        read_buf = NULL;

        /* Missing file returns false cleanly */
        CHECK(!mb_std_fs_read_to_vec("/tmp/mblaze_definitely_does_not_exist_999999",
                                     &read_buf, &read_len));
        CHECK(read_buf == NULL && read_len == 0u);
#if defined(MBLAZE_PTHREADS) && MBLAZE_OS_POSIX && MBLAZE_ATOMICS_HW
        /* A successful read between failure and error retrieval must not
         * clear this thread's error. Join fixes the order without timing. */
        {
            pthread_t worker;
            void *result = NULL;
            CHECK(pthread_create(&worker, NULL, read_on_worker, f_bin.ptr) == 0);
            CHECK(pthread_join(worker, &result) == 0);
            CHECK(result == f_bin.ptr);
            CHECK(mb_std_last_os_err() == MB_OS_ERR_NOT_FOUND);
        }
#endif

        /* Create directory entries intentionally out-of-order, verify sorted read_dir */
        f_zeta = mb_std_path_join(mb_string_as_cstr(&root), "zeta.txt");
        f_alpha = mb_std_path_join(mb_string_as_cstr(&root), "alpha.rs");
        f_first = mb_std_path_join(mb_string_as_cstr(&root), "00_first.c");
        sub_dir = mb_std_path_join(mb_string_as_cstr(&root), "mid_dir");

        CHECK(mb_std_fs_write_all(mb_string_as_cstr(&f_zeta), "z", 1u));
        CHECK(mb_std_fs_write_all(mb_string_as_cstr(&f_alpha), "a", 1u));
        CHECK(mb_std_fs_create_dir_all(mb_string_as_cstr(&sub_dir)));
        CHECK(mb_std_fs_write_all(mb_string_as_cstr(&f_first), "0", 1u));

        CHECK(mb_std_fs_read_dir(mb_string_as_cstr(&root), &entries));
        CHECK(entries.len == 5u);
        CHECK(strcmp(entries.entries[0].name, "00_first.c") == 0 && !entries.entries[0].is_dir);
        CHECK(strcmp(entries.entries[1].name, "alpha.rs") == 0 && !entries.entries[1].is_dir);
        CHECK(strcmp(entries.entries[2].name, "mid_dir") == 0 && entries.entries[2].is_dir);
        CHECK(strcmp(entries.entries[3].name, "nested") == 0 && entries.entries[3].is_dir);
        CHECK(strcmp(entries.entries[4].name, "zeta.txt") == 0 && !entries.entries[4].is_dir);
        mb_std_dir_entries_free(&entries);

        /* Full cleanup of temp directory */
        CHECK(mb_std_fs_remove_dir_all(mb_string_as_cstr(&root)));
        CHECK(!mb_std_fs_exists(mb_string_as_cstr(&root)));

        mb_string_free(&sub_dir);
        mb_string_free(&f_first);
        mb_string_free(&f_alpha);
        mb_string_free(&f_zeta);
        mb_string_free(&f_empty);
        mb_string_free(&f_bin);
        mb_string_free(&nested);
        mb_string_free(&root);
    }
}

int main(void) {
    test_aligned_alloc_and_arena();
    test_vec();
    test_string();
    test_arc();
    test_refcell();
    test_hashmap();
    test_btreemap();
    test_path_helpers();
    test_host_cli_env_fs();

    /* Zero leaks across the entire test suite */
    CHECK(mb_global_alloc_live_count() == 0u);
    CHECK(mb_global_alloc_live_bytes() == 0u);

    (void)printf("test_std_shim: ALL %lu checks passed (0 live allocs, 0 bytes leaked)\n",
                 (unsigned long)g_checks);
    return 0;
}
