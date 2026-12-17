#include "closure_iter.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Minimal Test Harness (Strict ISO C99, zero POSIX extensions, zero ULL)
 * ========================================================================= */

static uint32_t g_tests_run = 0u;
static uint32_t g_tests_passed = 0u;

#define RUN_TEST(fn)                                          \
    do {                                                      \
        g_tests_run += 1u;                                    \
        fn();                                                 \
        g_tests_passed += 1u;                                 \
        printf("  [PASS] %s\n", #fn);                         \
    } while (0)

#define CHECK(cond)                                                           \
    do {                                                                      \
        if (!(cond)) {                                                        \
            fprintf(stderr, "CHECK FAILED at %s:%d: %s\n",                    \
                    __FILE__, __LINE__, #cond);                               \
            exit(1);                                                          \
        }                                                                     \
    } while (0)

static bool str_contains(const char *haystack, const char *needle) {
    return haystack != NULL && needle != NULL && strstr(haystack, needle) != NULL;
}

/* =========================================================================
 * Part 1: Closure Capture Analysis & C99 Emission Unit Tests
 * ========================================================================= */

static void test_closure_capture_classification(void) {
    MbOuterVar outers[4] = {
        { "scale", "int64_t", true, false, NULL },
        { "acc",   "int64_t", true, true,  NULL },
        { "tag",   "int32_t", true, false, NULL },
        { "handle", "MyHandle", false, true, NULL }
    };
    MbClosureEnv c_fn;
    MbClosureEnv c_fnmut;
    MbClosureEnv c_move_copy;
    MbClosureEnv c_move_mut;
    MbClosureEnv c_fnonce;
    MbClosureEnv c_zero;
    MbClosureEnv c_bad;
    MbCiResult r;
    const MbCapture *cap;

    /* 1. Pure Fn: reads immutable outer Copy var -> BY_REF, Fn */
    mb_closure_init(&c_fn, 1u, false, "int64_t");
    r = mb_closure_add_param(&c_fn, "x", "int64_t", false);
    CHECK(r.err == MB_CI_OK);
    r = mb_closure_set_body(&c_fn, "x * scale + (int64_t)tag", true);
    CHECK(r.err == MB_CI_OK);
    r = mb_closure_scan_body(&c_fn, outers, 4u);
    CHECK(r.err == MB_CI_OK);
    r = mb_closure_analyze(&c_fn);
    CHECK(r.err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_fn) == MB_CLOS_FN);
    CHECK(!mb_closure_is_fn_ptr_coercible(&c_fn));
    CHECK(c_fn.capture_count == 2u);
    cap = mb_closure_find_capture(&c_fn, "scale");
    CHECK(cap != NULL && cap->mode == MB_CAP_BY_REF);
    cap = mb_closure_find_capture(&c_fn, "tag");
    CHECK(cap != NULL && cap->mode == MB_CAP_BY_REF);
    mb_closure_free(&c_fn);

    /* 2. FnMut: mutates outer `acc` and reads `scale` */
    mb_closure_init(&c_fnmut, 2u, false, "int64_t");
    CHECK(mb_closure_add_param(&c_fnmut, "x", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_set_body(&c_fnmut, "acc += x * scale; return acc;", false).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&c_fnmut, outers, 4u).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&c_fnmut).err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_fnmut) == MB_CLOS_FN_MUT);
    CHECK(!mb_closure_is_fn_ptr_coercible(&c_fnmut));
    cap = mb_closure_find_capture(&c_fnmut, "acc");
    CHECK(cap != NULL && cap->mode == MB_CAP_BY_MUT_REF);
    cap = mb_closure_find_capture(&c_fnmut, "scale");
    CHECK(cap != NULL && cap->mode == MB_CAP_BY_REF);
    mb_closure_free(&c_fnmut);

    /* 3. move closure reading Copy var -> COPY_VALUE, Fn */
    mb_closure_init(&c_move_copy, 3u, true, "int64_t");
    CHECK(mb_closure_add_param(&c_move_copy, "x", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_set_body(&c_move_copy, "x + scale", true).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&c_move_copy, outers, 4u).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&c_move_copy).err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_move_copy) == MB_CLOS_FN);
    cap = mb_closure_find_capture(&c_move_copy, "scale");
    CHECK(cap != NULL && cap->mode == MB_CAP_COPY_VALUE);
    mb_closure_free(&c_move_copy);

    /* 4. move closure mutating Copy var -> COPY_VALUE, FnMut (allowed even if outer !is_mut) */
    mb_closure_init(&c_move_mut, 4u, true, "int64_t");
    CHECK(mb_closure_add_param(&c_move_mut, "d", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_set_body(&c_move_mut, "scale += d; return scale;", false).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&c_move_mut, outers, 4u).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&c_move_mut).err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_move_mut) == MB_CLOS_FN_MUT);
    cap = mb_closure_find_capture(&c_move_mut, "scale");
    CHECK(cap != NULL && cap->mode == MB_CAP_COPY_VALUE);
    mb_closure_free(&c_move_mut);

    /* 5. FnOnce: consumes non-Copy handle -> BY_VALUE, FnOnce */
    mb_closure_init(&c_fnonce, 5u, false, "int32_t");
    CHECK(mb_closure_set_body(&c_fnonce, "consume_handle(handle)", true).err == MB_CI_OK);
    CHECK(mb_closure_record_use(&c_fnonce, &outers[3], MB_USE_CONSUME).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&c_fnonce).err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_fnonce) == MB_CLOS_FN_ONCE);
    cap = mb_closure_find_capture(&c_fnonce, "handle");
    CHECK(cap != NULL && cap->mode == MB_CAP_BY_VALUE);
    mb_closure_free(&c_fnonce);

    /* 6. Zero-capture closure -> coercible to fn ptr */
    mb_closure_init(&c_zero, 6u, false, "int64_t");
    CHECK(mb_closure_add_param(&c_zero, "x", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_set_body(&c_zero, "x * x + 1", true).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&c_zero, outers, 4u).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&c_zero).err == MB_CI_OK);
    CHECK(mb_closure_trait(&c_zero) == MB_CLOS_FN);
    CHECK(mb_closure_is_fn_ptr_coercible(&c_zero));
    CHECK(c_zero.capture_count == 0u);
    mb_closure_free(&c_zero);

    /* 7. Non-move closure mutating immutable outer var -> CONFLICTING_CAPTURE */
    mb_closure_init(&c_bad, 7u, false, "void");
    CHECK(mb_closure_set_body(&c_bad, "scale += 1;", false).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&c_bad, outers, 4u).err == MB_CI_OK);
    r = mb_closure_analyze(&c_bad);
    CHECK(r.err == MB_CI_ERR_CONFLICTING_CAPTURE);
    mb_closure_free(&c_bad);
}

static void test_closure_scanner_skips_literals_comments_members_shadows(void) {
    MbOuterVar outers[3] = {
        { "x", "int64_t", true, true, NULL },
        { "y", "int64_t", true, true, NULL },
        { "z", "int64_t", true, true, NULL }
    };
    MbClosureEnv env;
    MbCiBuf out;

    mb_ci_buf_init(&out);
    mb_closure_init(&env, 10u, false, "int64_t");
    /* Parameter `x` shadows outer `x` */
    CHECK(mb_closure_add_param(&env, "x", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_add_param(&env, "s", "const Pair *", false).err == MB_CI_OK);
    /* `y` appears only in string literal, comment, and member access `s->y` / `p.y` -> NOT captured!
     * `z` is legitimately read -> captured BY_REF */
    CHECK(mb_closure_set_body(
        &env,
        "/* y += 1; */ (x == 0 ? (int64_t)sizeof(\"y += 2\") : s->y) + z // y = 9\n",
        true).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&env, outers, 3u).err == MB_CI_OK);
    CHECK(mb_closure_analyze(&env).err == MB_CI_OK);

    CHECK(env.capture_count == 1u);
    CHECK(mb_closure_find_capture(&env, "x") == NULL);
    CHECK(mb_closure_find_capture(&env, "y") == NULL);
    CHECK(mb_closure_find_capture(&env, "z") != NULL);
    CHECK(mb_closure_find_capture(&env, "z")->mode == MB_CAP_BY_REF);
    CHECK(mb_closure_trait(&env) == MB_CLOS_FN);

    CHECK(mb_closure_emit_all(&env, &out).err == MB_CI_OK);
    CHECK(str_contains(mb_ci_buf_cstr(&out), "const int64_t *z;"));
    CHECK(str_contains(mb_ci_buf_cstr(&out), "const MbEnv_10 *__env"));
    CHECK(str_contains(mb_ci_buf_cstr(&out), "(*__env->z)"));
    CHECK(str_contains(mb_ci_buf_cstr(&out), "s->y"));
    CHECK(!str_contains(mb_ci_buf_cstr(&out), "__env->y"));
    CHECK(!str_contains(mb_ci_buf_cstr(&out), "__env->x"));

    mb_ci_buf_free(&out);
    mb_closure_free(&env);
}

static void test_closure_errors_and_trampolines(void) {
    MbOuterVar ov = { "k", "int64_t", true, false, NULL };
    MbClosureEnv env;
    MbCiBuf out;

    mb_ci_buf_init(&out);
    mb_closure_init(&env, 11u, false, "int32_t");
    CHECK(mb_closure_add_param(&env, "a", "int64_t", false).err == MB_CI_OK);
    /* Duplicate param rejected */
    CHECK(mb_closure_add_param(&env, "a", "int64_t", false).err == MB_CI_ERR_DUPLICATE_PARAM);
    CHECK(mb_closure_add_param(&env, "b", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_set_body(&env, "(a * k < b * k) ? -1 : ((a * k > b * k) ? 1 : 0)", true).err == MB_CI_OK);
    CHECK(mb_closure_scan_body(&env, &ov, 1u).err == MB_CI_OK);

    /* Emitting before analyze fails cleanly */
    CHECK(mb_closure_emit_all(&env, &out).err == MB_CI_ERR_NOT_ANALYZED);

    CHECK(mb_closure_analyze(&env).err == MB_CI_OK);
    /* Capturing closure cannot coerce to fn ptr */
    CHECK(mb_closure_emit_fnptr_wrapper(&env, &out).err == MB_CI_ERR_TYPE_MISMATCH);

    /* Slice comparator trampoline matches MbCmpFn */
    CHECK(mb_closure_set_trampoline(&env, MB_TRAMP_SLICE_CMP, "int64_t", false).err == MB_CI_OK);
    CHECK(mb_closure_emit_all(&env, &out).err == MB_CI_OK);
    CHECK(str_contains(mb_ci_buf_cstr(&out),
                       "static int mb_clos_tramp_11(const void *__a, const void *__b, void *__ctx)"));

    /* Generic trampoline */
    mb_ci_buf_clear(&out);
    CHECK(mb_closure_set_trampoline(&env, MB_TRAMP_GENERIC, NULL, false).err == MB_CI_OK);
    CHECK(mb_closure_emit_trampoline(&env, &out).err == MB_CI_OK);
    CHECK(str_contains(mb_ci_buf_cstr(&out),
                       "static int32_t mb_clos_tramp_11(void *__ctx, int64_t a, int64_t b)"));

    mb_closure_free(&env);

    /* Field/subscript mutation detection + pointer-type BY_REF east-const emission */
    {
        MbOuterVar fvars[2] = {
            { "state", "MyState", false, true, NULL },
            { "ptr",   "int64_t *", true, false, NULL }
        };
        MbClosureEnv fc;
        mb_ci_buf_clear(&out);
        mb_closure_init(&fc, 12u, false, "void");
        CHECK(mb_closure_add_param(&fc, "x", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&fc, "state.total += x + (*ptr);", false).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&fc, fvars, 2u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&fc).err == MB_CI_OK);
        CHECK(mb_closure_trait(&fc) == MB_CLOS_FN_MUT);
        CHECK(mb_closure_find_capture(&fc, "state")->mode == MB_CAP_BY_MUT_REF);
        CHECK(mb_closure_find_capture(&fc, "ptr")->mode == MB_CAP_BY_REF);
        CHECK(mb_closure_emit_all(&fc, &out).err == MB_CI_OK);
        CHECK(str_contains(mb_ci_buf_cstr(&out), "MyState *state;"));
        CHECK(str_contains(mb_ci_buf_cstr(&out), "int64_t * const *ptr;"));
        mb_closure_free(&fc);
    }

    mb_ci_buf_free(&out);
}

/* =========================================================================
 * Part 2: Iterator Pipeline Validation & Negative Tests
 * ========================================================================= */

static void test_iter_validation_errors(void) {
    MbIterPipeline p;
    MbIterPipeline other;
    MbCiBuf out;

    mb_ci_buf_init(&out);

    /* Missing source */
    mb_iter_init(&p, 100u);
    CHECK(mb_iter_term_count(&p, "cnt").err == MB_CI_OK);
    CHECK(mb_iter_emit_c99(&p, &out, 0u).err == MB_CI_ERR_MISSING_SOURCE);
    mb_iter_free(&p);

    /* Missing terminal */
    mb_iter_init(&p, 101u);
    CHECK(mb_iter_set_range(&p, "0", "10", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_emit_c99(&p, &out, 0u).err == MB_CI_ERR_MISSING_TERMINAL);
    mb_iter_free(&p);

    /* Zero chunk/window/step rejected */
    mb_iter_init(&p, 102u);
    CHECK(mb_iter_set_chunks_exact(&p, "arr", "n", "0", true, UINT64_C(0), "int64_t", false).err ==
          MB_CI_ERR_INVALID_STEP_OR_CHUNK);
    CHECK(mb_iter_set_windows(&p, "arr", "n", "0", true, UINT64_C(0), "int64_t").err ==
          MB_CI_ERR_INVALID_STEP_OR_CHUNK);
    CHECK(mb_iter_set_slice(&p, "arr", "n", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_add_step_by(&p, "0", true, UINT64_C(0)).err ==
          MB_CI_ERR_INVALID_STEP_OR_CHUNK);
    mb_iter_free(&p);

    /* Non-reversible: take_while().rev() */
    mb_iter_init(&p, 103u);
    CHECK(mb_iter_set_range(&p, "0", "10", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_add_take_while(&p, "{item} < 5").err == MB_CI_OK);
    CHECK(mb_iter_add_rev(&p).err == MB_CI_OK);
    CHECK(mb_iter_term_count(&p, "cnt").err == MB_CI_OK);
    CHECK(mb_iter_validate(&p).err == MB_CI_ERR_NON_REVERSIBLE);
    mb_iter_free(&p);

    /* Non-reversible: filter().enumerate().rev() (not ExactSize!) */
    mb_iter_init(&p, 104u);
    CHECK(mb_iter_set_range(&p, "0", "10", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_add_filter(&p, "{item} % 2 == 0").err == MB_CI_OK);
    CHECK(mb_iter_add_enumerate(&p, NULL).err == MB_CI_OK);
    CHECK(mb_iter_add_rev(&p).err == MB_CI_OK);
    CHECK(mb_iter_term_count(&p, "cnt").err == MB_CI_OK);
    CHECK(mb_iter_validate(&p).err == MB_CI_ERR_NON_REVERSIBLE);
    mb_iter_free(&p);

    /* Valid reversible: filter().rev() IS DoubleEnded! */
    mb_iter_init(&p, 105u);
    CHECK(mb_iter_set_range(&p, "0", "10", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_add_filter(&p, "{item} % 2 == 0").err == MB_CI_OK);
    CHECK(mb_iter_add_rev(&p).err == MB_CI_OK);
    CHECK(mb_iter_term_count(&p, "cnt").err == MB_CI_OK);
    CHECK(mb_iter_validate(&p).err == MB_CI_OK);
    mb_iter_free(&p);

    /* Chain type mismatch rejected */
    mb_iter_init(&p, 106u);
    mb_iter_init(&other, 107u);
    CHECK(mb_iter_set_range(&p, "0", "5", "int64_t", false).err == MB_CI_OK);
    CHECK(mb_iter_set_range(&other, "0", "5", "int32_t", false).err == MB_CI_OK);
    CHECK(mb_iter_add_chain(&p, &other).err == MB_CI_ERR_TYPE_MISMATCH);
    /* Self-zip / self-chain rejected */
    CHECK(mb_iter_add_zip(&p, &p, NULL).err == MB_CI_ERR_INVALID_ARG);
    CHECK(mb_iter_add_chain(&p, &p).err == MB_CI_ERR_INVALID_ARG);
    mb_iter_free(&other);
    mb_iter_free(&p);

    mb_ci_buf_free(&out);
}

/* =========================================================================
 * Part 3: End-to-End Live C99 Codegen, Strict-C99 Compilation & Execution
 * ========================================================================= */

static void test_end_to_end_live_c99_compile_and_run(void) {
    const char *src_path = "/tmp/mblaze_ci_e2e_gen.c";
    const char *bin_path = "/tmp/mblaze_ci_e2e_bin";
    const char *compile_cmd =
        "cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic "
        "-Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes "
        "-fsanitize=address,undefined -no-pie "
        "/tmp/mblaze_ci_e2e_gen.c -o /tmp/mblaze_ci_e2e_bin";
    MbCiBuf code;
    FILE *fp;
    int rc;

    mb_ci_buf_init(&code);

    /* File prologue + minimal MbCmpFn sort/binary_search harness matching mblaze_core.h */
    mb_ci_buf_puts(&code,
        "#include <assert.h>\n"
        "#include <limits.h>\n"
        "#include <stdbool.h>\n"
        "#include <stddef.h>\n"
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "#include <string.h>\n\n"
        "typedef int (*MbCmpFn)(const void *a, const void *b, void *ctx);\n"
        "typedef struct MbBinarySearchResult { bool found; size_t index; } MbBinarySearchResult;\n"
        "static void mb_slice_sort_unstable(void *ptr, size_t count, size_t elem_size,\n"
        "                                   MbCmpFn cmp, void *ctx) {\n"
        "    uint8_t *base = (uint8_t *)ptr;\n"
        "    uint8_t tmp[64];\n"
        "    size_t i;\n"
        "    assert(elem_size <= sizeof(tmp));\n"
        "    for (i = 1u; i < count; i += 1u) {\n"
        "        size_t j = i;\n"
        "        memcpy(tmp, base + i * elem_size, elem_size);\n"
        "        while (j > 0u && cmp(base + (j - 1u) * elem_size, tmp, ctx) > 0) {\n"
        "            memcpy(base + j * elem_size, base + (j - 1u) * elem_size, elem_size);\n"
        "            j -= 1u;\n"
        "        }\n"
        "        memcpy(base + j * elem_size, tmp, elem_size);\n"
        "    }\n"
        "}\n"
        "static MbBinarySearchResult mb_slice_binary_search(const void *ptr, size_t count,\n"
        "                                                   size_t elem_size, const void *key,\n"
        "                                                   MbCmpFn cmp, void *ctx) {\n"
        "    const uint8_t *base = (const uint8_t *)ptr;\n"
        "    size_t lo = 0u;\n"
        "    size_t hi = count;\n"
        "    MbBinarySearchResult res = { false, 0u };\n"
        "    while (lo < hi) {\n"
        "        size_t mid = lo + (hi - lo) / 2u;\n"
        "        int c = cmp(base + mid * elem_size, key, ctx);\n"
        "        if (c < 0) { lo = mid + 1u; }\n"
        "        else if (c > 0) { hi = mid; }\n"
        "        else { res.found = true; res.index = mid; return res; }\n"
        "    }\n"
        "    res.index = lo;\n"
        "    return res;\n"
        "}\n\n"
        "typedef struct TestVecI64 { int64_t data[32]; size_t len; size_t cap; } TestVecI64;\n"
        "static void vec_push_i64(TestVecI64 *v, int64_t x) {\n"
        "    assert(v->len < v->cap);\n"
        "    v->data[v->len] = x;\n"
        "    v->len += 1u;\n"
        "}\n"
        "typedef struct OptI64 { bool is_some; int64_t val; } OptI64;\n"
        "static OptI64 parse_even_half(int64_t x) {\n"
        "    OptI64 r;\n"
        "    if ((x & 1) == 0) { r.is_some = true; r.val = x / 2; }\n"
        "    else { r.is_some = false; r.val = 0; }\n"
        "    return r;\n"
        "}\n"
        "typedef struct TryResI64 { bool is_ok; int64_t ok; int32_t err; } TryResI64;\n"
        "static TryResI64 checked_add_limit(int64_t acc, int64_t x) {\n"
        "    TryResI64 r = { true, 0, 0 };\n"
        "    if (acc + x > 20) { r.is_ok = false; r.err = -7; return r; }\n"
        "    r.ok = acc + x;\n"
        "    return r;\n"
        "}\n"
        "typedef struct BoxedHandle { int64_t token; } BoxedHandle;\n"
        "static int64_t consume_boxed(BoxedHandle h) { return h.token * 3; }\n"
        "typedef struct CustomCounter { int64_t next, end; } CustomCounter;\n"
        "typedef struct CustomOption { bool some; int64_t value; } CustomOption;\n"
        "static CustomOption custom_next(CustomCounter *counter) {\n"
        "    if (counter->next == counter->end) return (CustomOption){ false, 0 };\n"
        "    return (CustomOption){ true, counter->next++ };\n"
        "}\n"
        "typedef struct PairKey { int64_t k; int64_t v; } PairKey;\n"
        "static PairKey clone_pair_key(const PairKey *p) {\n"
        "    PairKey out = { p->k, p->v + 100 };\n"
        "    return out;\n"
        "}\n\n");

    /* ---------------------------------------------------------------------
     * Synthesize Closures (a) & (e)
     * --------------------------------------------------------------------- */
    {
        /* (a1) FnMut capturing accumulator & immutable scale */
        MbOuterVar outers_a1[2] = {
            { "acc", "int64_t", true, true, NULL },
            { "scale", "int64_t", true, false, NULL }
        };
        MbClosureEnv c_fnmut;
        mb_closure_init(&c_fnmut, 1u, false, "int64_t");
        CHECK(mb_closure_add_param(&c_fnmut, "x", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&c_fnmut, "acc += x * scale; return acc;", false).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&c_fnmut, outers_a1, 2u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_fnmut).err == MB_CI_OK);
        CHECK(mb_closure_trait(&c_fnmut) == MB_CLOS_FN_MUT);
        CHECK(mb_closure_emit_all(&c_fnmut, &code).err == MB_CI_OK);

        /* (a2) move closure capturing Copy base + mutable counter */
        MbOuterVar outers_a2[2] = {
            { "base", "int64_t", true, false, NULL },
            { "step", "int64_t", true, false, NULL }
        };
        MbClosureEnv c_move;
        mb_closure_init(&c_move, 2u, true, "int64_t");
        CHECK(mb_closure_add_param(&c_move, "x", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&c_move, "base += step; return base + x;", false).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&c_move, outers_a2, 2u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_move).err == MB_CI_OK);
        CHECK(mb_closure_trait(&c_move) == MB_CLOS_FN_MUT);
        CHECK(mb_closure_emit_all(&c_move, &code).err == MB_CI_OK);

        /* (a3) 0-capture closure coerced to bare fn pointer */
        MbClosureEnv c_zero;
        mb_closure_init(&c_zero, 3u, false, "int64_t");
        CHECK(mb_closure_add_param(&c_zero, "x", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&c_zero, "x * 3 + 7", true).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_zero).err == MB_CI_OK);
        CHECK(mb_closure_is_fn_ptr_coercible(&c_zero));
        CHECK(mb_closure_emit_all(&c_zero, &code).err == MB_CI_OK);

        /* (a4) FnOnce consuming non-Copy BoxedHandle */
        MbOuterVar outer_h = { "h", "BoxedHandle", false, false, NULL };
        MbClosureEnv c_once;
        mb_closure_init(&c_once, 4u, false, "int64_t");
        CHECK(mb_closure_set_body(&c_once, "consume_boxed(h)", true).err == MB_CI_OK);
        CHECK(mb_closure_record_use(&c_once, &outer_h, MB_USE_CONSUME).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_once).err == MB_CI_OK);
        CHECK(mb_closure_trait(&c_once) == MB_CLOS_FN_ONCE);
        CHECK(mb_closure_emit_all(&c_once, &code).err == MB_CI_OK);

        /* (e1) sort_unstable_by comparator closure capturing `pivot` (sort by |x - pivot|, tie-break asc) */
        MbOuterVar outer_piv = { "pivot", "int64_t", true, false, NULL };
        MbClosureEnv c_sort;
        mb_closure_init(&c_sort, 5u, false, "int32_t");
        CHECK(mb_closure_add_param(&c_sort, "a", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_add_param(&c_sort, "b", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(
            &c_sort,
            "int64_t da = (a >= pivot) ? (a - pivot) : (pivot - a);\n"
            "    int64_t db = (b >= pivot) ? (b - pivot) : (pivot - b);\n"
            "    if (da != db) { return (da < db) ? -1 : 1; }\n"
            "    return (a < b) ? -1 : ((a > b) ? 1 : 0);",
            false).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&c_sort, &outer_piv, 1u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_sort).err == MB_CI_OK);
        CHECK(mb_closure_set_trampoline(&c_sort, MB_TRAMP_SLICE_CMP, "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_emit_all(&c_sort, &code).err == MB_CI_OK);

        /* (e2) binary_search_by probe closure capturing `target` */
        MbOuterVar outer_tgt = { "target", "int64_t", true, false, NULL };
        MbClosureEnv c_bsearch;
        mb_closure_init(&c_bsearch, 6u, false, "int32_t");
        CHECK(mb_closure_add_param(&c_bsearch, "elem", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&c_bsearch, "(elem < target) ? -1 : ((elem > target) ? 1 : 0)", true).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&c_bsearch, &outer_tgt, 1u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_bsearch).err == MB_CI_OK);
        CHECK(mb_closure_set_trampoline(&c_bsearch, MB_TRAMP_BSEARCH_BY, "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_emit_all(&c_bsearch, &code).err == MB_CI_OK);

        /* (a5) Pure Fn closure used inside iterator Map adapter */
        MbOuterVar outer_bias = { "bias", "int64_t", true, false, NULL };
        MbClosureEnv c_map_fn;
        mb_closure_init(&c_map_fn, 7u, false, "int64_t");
        CHECK(mb_closure_add_param(&c_map_fn, "v", "int64_t", false).err == MB_CI_OK);
        CHECK(mb_closure_set_body(&c_map_fn, "v * 2 + bias", true).err == MB_CI_OK);
        CHECK(mb_closure_scan_body(&c_map_fn, &outer_bias, 1u).err == MB_CI_OK);
        CHECK(mb_closure_analyze(&c_map_fn).err == MB_CI_OK);
        CHECK(mb_closure_emit_all(&c_map_fn, &code).err == MB_CI_OK);

        /* Open main() */
        mb_ci_buf_puts(&code, "\nint main(void) {\n");

        /* ---- Test (a): FnMut + move + 0-capture fnptr + FnOnce ---- */
        mb_ci_buf_puts(&code, "    {\n");
        mb_ci_buf_puts(&code, "        int64_t acc = 10;\n");
        mb_ci_buf_puts(&code, "        int64_t scale = 3;\n");
        mb_ci_buf_puts(&code, "        MbEnv_1 env1 = ");
        CHECK(mb_closure_emit_env_init(&c_fnmut, &code).err == MB_CI_OK);
        mb_ci_buf_puts(&code, ";\n");
        mb_ci_buf_puts(&code, "        assert(mb_clos_1(&env1, 4) == 22);\n");
        mb_ci_buf_puts(&code, "        assert(mb_clos_1(&env1, 5) == 37);\n");
        mb_ci_buf_puts(&code, "        assert(acc == 37);\n\n");

        mb_ci_buf_puts(&code, "        int64_t base = 100;\n");
        mb_ci_buf_puts(&code, "        int64_t step = 5;\n");
        mb_ci_buf_puts(&code, "        MbEnv_2 env2 = ");
        CHECK(mb_closure_emit_env_init(&c_move, &code).err == MB_CI_OK);
        mb_ci_buf_puts(&code, ";\n");
        mb_ci_buf_puts(&code, "        base = 9999; /* must not affect moved copy */\n");
        mb_ci_buf_puts(&code, "        assert(mb_clos_2(&env2, 1) == 106);\n");
        mb_ci_buf_puts(&code, "        assert(mb_clos_2(&env2, 2) == 112);\n");
        mb_ci_buf_puts(&code, "        assert(base == 9999);\n\n");

        mb_ci_buf_puts(&code, "        int64_t (*fnptr)(int64_t) = mb_clos_fnptr_3;\n");
        mb_ci_buf_puts(&code, "        assert(fnptr(10) == 37);\n\n");

        mb_ci_buf_puts(&code, "        BoxedHandle h = { 14 };\n");
        mb_ci_buf_puts(&code, "        MbEnv_4 env4 = ");
        CHECK(mb_closure_emit_env_init(&c_once, &code).err == MB_CI_OK);
        mb_ci_buf_puts(&code, ";\n");
        mb_ci_buf_puts(&code, "        assert(mb_clos_4(&env4) == 42);\n");
        mb_ci_buf_puts(&code, "    }\n\n");

        /* ---- Test (b): slice.iter().enumerate().filter(...).map(...).take_while(...).fold(...) ---- */
        {
            /* data = [10, 15, 20, 25, 30, 35, 40]
             * enumerate: (0,10),(1,15),(2,20),(3,25),(4,30),(5,35),(6,40)
             * filter (index % 2 == 0): (0,10),(2,20),(4,30),(6,40)
             * map (value + (int64_t)index): 10, 22, 34, 46
             * take_while (< 40): 10, 22, 34
             * fold (acc = 1, acc + item): 1 + 10 + 22 + 34 = 67
             */
            MbIterPipeline p;
            mb_iter_init(&p, 1u);
            CHECK(mb_iter_set_slice(&p, "data_b", "7u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_enumerate(&p, NULL).err == MB_CI_OK);
            CHECK(mb_iter_add_filter(&p, "({item}.index % 2u) == 0u").err == MB_CI_OK);
            CHECK(mb_iter_add_map(&p, "{item}.value + (int64_t){item}.index", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_take_while(&p, "{item} < 40").err == MB_CI_OK);
            CHECK(mb_iter_term_fold(&p, "fold_b", "int64_t", "1", "{acc} + {item}").err == MB_CI_OK);

            mb_ci_buf_puts(&code, "    {\n");
            mb_ci_buf_puts(&code, "        const int64_t data_b[7] = { 10, 15, 20, 25, 30, 35, 40 };\n");
            CHECK(mb_iter_emit_c99(&p, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(fold_b == 67);\n");
            mb_ci_buf_puts(&code, "    }\n\n");
            mb_iter_free(&p);
        }

        /* ---- Test (c): a.iter().zip(b.iter()).rev().find(...) with UNEQUAL lengths ---- */
        {
            /* a = [1, 2, 3, 4, 5, 6] (len 6), b = [10, 20, 30, 40] (len 4)
             * forward zip: (1,10), (2,20), (3,30), (4,40)
             * rev zip:     (4,40), (3,30), (2,20), (1,10)
             * find (first + second < 40): first match from back is (3, 30) = 33!
             */
            MbIterPipeline pa;
            MbIterPipeline pb;
            mb_iter_init(&pa, 2u);
            mb_iter_init(&pb, 3u);
            CHECK(mb_iter_set_slice(&pa, "a_c", "6u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_set_slice(&pb, "b_c", "4u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_zip(&pa, &pb, NULL).err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&pa).err == MB_CI_OK);
            CHECK(mb_iter_term_find(&pa, "found_c", NULL, "({item}.first + {item}.second) < 40").err == MB_CI_OK);

            mb_ci_buf_puts(&code, "    {\n");
            mb_ci_buf_puts(&code, "        const int64_t a_c[6] = { 1, 2, 3, 4, 5, 6 };\n");
            mb_ci_buf_puts(&code, "        const int64_t b_c[4] = { 10, 20, 30, 40 };\n");
            CHECK(mb_iter_emit_c99(&pa, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(found_c.is_some);\n");
            mb_ci_buf_puts(&code, "        assert(found_c.val.first == 3 && found_c.val.second == 30);\n");
            mb_ci_buf_puts(&code, "    }\n\n");
            mb_iter_free(&pa);
            mb_iter_free(&pb);
        }

        /* ---- Test (d): chunks_exact(4).map(...).sum() + chunks_exact_mut(2) ---- */
        {
            /* arr = [1,2,3,4, 10,20,30,40, 99,99,99] (len 11 -> 2 full chunks of 4)
             * chunk 0: 1+2+3+4 = 10
             * chunk 1: 10+20+30+40 = 100
             * sum = 110 (trailing 3 elements ignored)
             */
            MbIterPipeline p;
            MbIterPipeline pm;
            mb_iter_init(&p, 4u);
            CHECK(mb_iter_set_chunks_exact(&p, "arr_d", "11u", "4u", true, UINT64_C(4), "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_map(&p, "{item}[0] + {item}[1] + {item}[2] + {item}[3]", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_sum(&p, "chunk_sum", "int64_t").err == MB_CI_OK);

            mb_iter_init(&pm, 5u);
            CHECK(mb_iter_set_chunks_exact(&pm, "mut_d", "5u", "2u", true, UINT64_C(2), "int64_t", true).err == MB_CI_OK);
            CHECK(mb_iter_term_for_each(&pm, "{item}[0] *= 10; {item}[1] += 1;").err == MB_CI_OK);

            mb_ci_buf_puts(&code, "    {\n");
            mb_ci_buf_puts(&code, "        const int64_t arr_d[11] = { 1, 2, 3, 4, 10, 20, 30, 40, 99, 99, 99 };\n");
            CHECK(mb_iter_emit_c99(&p, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(chunk_sum == 110);\n");
            mb_ci_buf_puts(&code, "        int64_t mut_d[5] = { 1, 2, 3, 4, 5 };\n");
            CHECK(mb_iter_emit_c99(&pm, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(mut_d[0] == 10 && mut_d[1] == 3 && mut_d[2] == 30 && mut_d[3] == 5 && mut_d[4] == 5);\n");
            mb_ci_buf_puts(&code, "    }\n\n");
            mb_iter_free(&p);
            mb_iter_free(&pm);
        }

        /* ---- Test (e): sort_unstable_by + binary_search_by closure trampolines ---- */
        mb_ci_buf_puts(&code, "    {\n");
        mb_ci_buf_puts(&code, "        int64_t vals[6] = { 10, 2, 7, 5, 1, 8 };\n");
        mb_ci_buf_puts(&code, "        int64_t pivot = 6;\n");
        mb_ci_buf_puts(&code, "        MbEnv_5 sort_env = ");
        CHECK(mb_closure_emit_env_init(&c_sort, &code).err == MB_CI_OK);
        mb_ci_buf_puts(&code, ";\n");
        mb_ci_buf_puts(&code, "        mb_slice_sort_unstable(vals, 6u, sizeof(int64_t), mb_clos_tramp_5, &sort_env);\n");
        /* Distances from 6: 5(1), 7(1), 8(2), 2(4), 10(4), 1(5) -> [5, 7, 8, 2, 10, 1] */
        mb_ci_buf_puts(&code, "        assert(vals[0] == 5 && vals[1] == 7 && vals[2] == 8 &&\n");
        mb_ci_buf_puts(&code, "               vals[3] == 2 && vals[4] == 10 && vals[5] == 1);\n\n");

        mb_ci_buf_puts(&code, "        const int64_t sorted[5] = { 10, 20, 30, 40, 50 };\n");
        mb_ci_buf_puts(&code, "        int64_t target = 30;\n");
        mb_ci_buf_puts(&code, "        MbEnv_6 bs_env = ");
        CHECK(mb_closure_emit_env_init(&c_bsearch, &code).err == MB_CI_OK);
        mb_ci_buf_puts(&code, ";\n");
        mb_ci_buf_puts(&code, "        MbBinarySearchResult bs1 = mb_slice_binary_search(sorted, 5u, sizeof(int64_t), NULL, mb_clos_tramp_6, &bs_env);\n");
        mb_ci_buf_puts(&code, "        assert(bs1.found && bs1.index == 2u);\n");
        mb_ci_buf_puts(&code, "        target = 35;\n");
        mb_ci_buf_puts(&code, "        MbBinarySearchResult bs2 = mb_slice_binary_search(sorted, 5u, sizeof(int64_t), NULL, mb_clos_tramp_6, &bs_env);\n");
        mb_ci_buf_puts(&code, "        assert(!bs2.found && bs2.index == 3u);\n");
        mb_ci_buf_puts(&code, "    }\n\n");

        /* ---- Test (f1): Range (exclusive & inclusive extreme bounds) + StepBy.rev + Skip.Take.rev ---- */
        {
            MbIterPipeline p_inc;
            MbIterPipeline p_u64max;
            MbIterPipeline p_step_rev;
            MbIterPipeline p_sk_tk_rev;

            /* -2..=2 sum = 0, count = 5 */
            mb_iter_init(&p_inc, 10u);
            CHECK(mb_iter_set_range(&p_inc, "-2", "2", "int64_t", true).err == MB_CI_OK);
            CHECK(mb_iter_term_count(&p_inc, "cnt_inc").err == MB_CI_OK);

            /* UINT64_MAX..=UINT64_MAX (zero overflow!) */
            mb_iter_init(&p_u64max, 11u);
            CHECK(mb_iter_set_range(&p_u64max, "UINT64_MAX", "UINT64_MAX", "uint64_t", true).err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&p_u64max).err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_array(&p_u64max, "u64_arr", "u64_len", "4").err == MB_CI_OK);

            /* (0..11).step_by(3).rev() => [9, 6, 3, 0] */
            mb_iter_init(&p_step_rev, 12u);
            CHECK(mb_iter_set_range(&p_step_rev, "0", "11", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_step_by(&p_step_rev, "3u", true, UINT64_C(3)).err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&p_step_rev).err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_array(&p_step_rev, "step_arr", "step_len", "8").err == MB_CI_OK);

            /* (10..18).skip(2).take(4).rev() => forward [12, 13, 14, 15], rev [15, 14, 13, 12] */
            mb_iter_init(&p_sk_tk_rev, 13u);
            CHECK(mb_iter_set_range(&p_sk_tk_rev, "10", "18", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_skip(&p_sk_tk_rev, "2u").err == MB_CI_OK);
            CHECK(mb_iter_add_take(&p_sk_tk_rev, "4u").err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&p_sk_tk_rev).err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_array(&p_sk_tk_rev, "sktk_arr", "sktk_len", "8").err == MB_CI_OK);

            mb_ci_buf_puts(&code, "    {\n");
            CHECK(mb_iter_emit_c99(&p_inc, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(cnt_inc == 5u);\n");
            CHECK(mb_iter_emit_c99(&p_u64max, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(u64_len == 1u && u64_arr[0] == UINT64_MAX);\n");
            CHECK(mb_iter_emit_c99(&p_step_rev, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(step_len == 4u && step_arr[0] == 9 && step_arr[1] == 6 && step_arr[2] == 3 && step_arr[3] == 0);\n");
            CHECK(mb_iter_emit_c99(&p_sk_tk_rev, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(sktk_len == 4u && sktk_arr[0] == 15 && sktk_arr[1] == 14 && sktk_arr[2] == 13 && sktk_arr[3] == 12);\n");
            mb_ci_buf_puts(&code, "    }\n\n");

            mb_iter_free(&p_inc);
            mb_iter_free(&p_u64max);
            mb_iter_free(&p_step_rev);
            mb_iter_free(&p_sk_tk_rev);
        }

        /* ---- Test (f2): Windows, StrBytes, StrChars (forward + rev UTF-8), Repeat, Once ---- */
        {
            MbIterPipeline p_win;
            MbIterPipeline p_bytes;
            MbIterPipeline p_chars_fwd;
            MbIterPipeline p_chars_rev;
            MbIterPipeline p_rep;
            MbIterPipeline p_once;

            /* Windows(3) over [1, 2, 4, 8, 16]: sums [7, 14, 28], max = 28 */
            mb_iter_init(&p_win, 20u);
            CHECK(mb_iter_set_windows(&p_win, "w_data", "5u", "3u", true, UINT64_C(3), "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_map(&p_win, "{item}[0] + {item}[1] + {item}[2]", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_max(&p_win, "w_max", NULL, NULL).err == MB_CI_OK);

            /* StrBytes "ABC" -> sum 65+66+67 = 198 */
            mb_iter_init(&p_bytes, 21u);
            CHECK(mb_iter_set_str_bytes(&p_bytes, "\"ABC\"", "3u").err == MB_CI_OK);
            CHECK(mb_iter_term_sum(&p_bytes, "b_sum", "uint32_t").err == MB_CI_OK);

            /* StrChars UTF-8: 'A' (0x41), U+00E9 (0xC3 0xA9), U+2603 (0xE2 0x98 0x83), U+1F600 (0xF0 0x9F 0x98 0x80) */
            mb_iter_init(&p_chars_fwd, 22u);
            CHECK(mb_iter_set_str_chars(&p_chars_fwd, "utf8_s", "10u").err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_array(&p_chars_fwd, "cfwd", "cfwd_len", "8").err == MB_CI_OK);

            mb_iter_init(&p_chars_rev, 23u);
            CHECK(mb_iter_set_str_chars(&p_chars_rev, "utf8_s", "10u").err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&p_chars_rev).err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_array(&p_chars_rev, "crev", "crev_len", "8").err == MB_CI_OK);

            /* Repeat(7).take(4).sum() = 28 */
            mb_iter_init(&p_rep, 24u);
            CHECK(mb_iter_set_repeat(&p_rep, "7", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_take(&p_rep, "4u").err == MB_CI_OK);
            CHECK(mb_iter_term_sum(&p_rep, "rep_sum", "int64_t").err == MB_CI_OK);

            /* Once(99).chain(Once(1)).rev() -> [1, 99] */
            {
                MbIterPipeline p_once2;
                mb_iter_init(&p_once, 25u);
                mb_iter_init(&p_once2, 26u);
                CHECK(mb_iter_set_once(&p_once, "99", "int64_t").err == MB_CI_OK);
                CHECK(mb_iter_set_once(&p_once2, "1", "int64_t").err == MB_CI_OK);
                CHECK(mb_iter_add_chain(&p_once, &p_once2).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&p_once).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_array(&p_once, "once_arr", "once_len", "4").err == MB_CI_OK);

                mb_ci_buf_puts(&code, "    {\n");
                mb_ci_buf_puts(&code, "        const int64_t w_data[5] = { 1, 2, 4, 8, 16 };\n");
                CHECK(mb_iter_emit_c99(&p_win, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(w_max.is_some && w_max.val == 28);\n");
                CHECK(mb_iter_emit_c99(&p_bytes, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(b_sum == 198u);\n");
                mb_ci_buf_puts(&code, "        const uint8_t utf8_s[10] = { 0x41u, 0xC3u, 0xA9u, 0xE2u, 0x98u, 0x83u, 0xF0u, 0x9Fu, 0x98u, 0x80u };\n");
                CHECK(mb_iter_emit_c99(&p_chars_fwd, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(cfwd_len == 4u && cfwd[0] == 0x41u && cfwd[1] == 0xE9u && cfwd[2] == 0x2603u && cfwd[3] == UINT32_C(0x1F600));\n");
                CHECK(mb_iter_emit_c99(&p_chars_rev, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(crev_len == 4u && crev[0] == UINT32_C(0x1F600) && crev[1] == 0x2603u && crev[2] == 0xE9u && crev[3] == 0x41u);\n");
                CHECK(mb_iter_emit_c99(&p_rep, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(rep_sum == 28);\n");
                CHECK(mb_iter_emit_c99(&p_once, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(once_len == 2u && once_arr[0] == 1 && once_arr[1] == 99);\n");
                mb_ci_buf_puts(&code, "    }\n\n");
                mb_iter_free(&p_once2);
                mb_iter_free(&p_once);
            }
            mb_iter_free(&p_win);
            mb_iter_free(&p_bytes);
            mb_iter_free(&p_chars_fwd);
            mb_iter_free(&p_chars_rev);
            mb_iter_free(&p_rep);
        }

        /* ---- Test (f3): SliceIter(ptr)+Copied+Cloned+FilterMap+SkipWhile+Chain+ClosureMap+Terminals ---- */
        {
            MbIterPipeline p_copied_fm;
            MbIterPipeline p_cloned;
            MbIterPipeline p_try_ok;
            MbIterPipeline p_try_err;
            MbIterPipeline p_pos;
            MbIterPipeline p_any_all;
            MbIterPipeline p_min_nth;
            MbIterPipeline p_slice_mut;

            /* SliceIter(yield_ptr=true).copied().skip_while(< 4).filter_map_opt(parse_even_half).map_closure(c_map_fn).collect_to_vec */
            /* in = [1, 2, 4, 5, 6, 8, 9, 10]
             * skip_while(< 4) -> [4, 5, 6, 8, 9, 10]
             * filter_map(even -> x/2) -> [2, 3, 4, 5]
             * map_closure(v*2 + bias(10)) -> [14, 16, 18, 20]
             */
            mb_iter_init(&p_copied_fm, 30u);
            CHECK(mb_iter_set_slice(&p_copied_fm, "fm_in", "8u", "int64_t", true).err == MB_CI_OK);
            CHECK(mb_iter_add_copied(&p_copied_fm, "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_skip_while(&p_copied_fm, "{item} < 4").err == MB_CI_OK);
            CHECK(mb_iter_add_filter_map_opt(&p_copied_fm, "parse_even_half({item})",
                                             "OptI64", "is_some", "val", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_map_closure(&p_copied_fm, &c_map_fn, "map_env", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_collect_to_vec(&p_copied_fm, "&out_vec", "vec_push_i64", NULL, NULL, NULL).err == MB_CI_OK);

            /* Cloned with custom clone_pair_key */
            mb_iter_init(&p_cloned, 31u);
            CHECK(mb_iter_set_slice(&p_cloned, "pk_arr", "2u", "PairKey", true).err == MB_CI_OK);
            CHECK(mb_iter_add_cloned(&p_cloned, "PairKey", "clone_pair_key({item})").err == MB_CI_OK);
            CHECK(mb_iter_add_map(&p_cloned, "{item}.v", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_sum(&p_cloned, "cloned_sum", "int64_t").err == MB_CI_OK);

            /* TryFold Ok & Err */
            mb_iter_init(&p_try_ok, 32u);
            CHECK(mb_iter_set_range(&p_try_ok, "1", "6", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_term_try_fold(&p_try_ok, "tf_ok", "int64_t", "int32_t", "TryResI64",
                                        "0", "checked_add_limit({acc}, {item})",
                                        "is_ok", "ok", "err").err == MB_CI_OK);

            mb_iter_init(&p_try_err, 33u);
            CHECK(mb_iter_set_range(&p_try_err, "1", "10", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_term_try_fold(&p_try_err, "tf_err", "int64_t", "int32_t", "TryResI64",
                                        "0", "checked_add_limit({acc}, {item})",
                                        "is_ok", "ok", "err").err == MB_CI_OK);

            /* Position + Any + All + Min + Nth */
            mb_iter_init(&p_pos, 34u);
            CHECK(mb_iter_set_slice(&p_pos, "fm_in", "8u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_term_position(&p_pos, "pos_res", NULL, "{item} == 8").err == MB_CI_OK);

            mb_iter_init(&p_any_all, 35u);
            CHECK(mb_iter_set_slice(&p_any_all, "fm_in", "8u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_term_any(&p_any_all, "has_gt9", "{item} > 9").err == MB_CI_OK);

            mb_iter_init(&p_min_nth, 36u);
            CHECK(mb_iter_set_slice(&p_min_nth, "fm_in", "8u", "int64_t", false).err == MB_CI_OK);
            CHECK(mb_iter_add_rev(&p_min_nth).err == MB_CI_OK);
            CHECK(mb_iter_term_nth(&p_min_nth, "nth_res", NULL, "2u").err == MB_CI_OK);

            /* SliceIterMut in-place increment */
            mb_iter_init(&p_slice_mut, 37u);
            CHECK(mb_iter_set_slice_mut(&p_slice_mut, "sm_arr", "3u", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_for_each(&p_slice_mut, "*({item}) += 100;").err == MB_CI_OK);

            mb_ci_buf_puts(&code, "    {\n");
            mb_ci_buf_puts(&code, "        const int64_t fm_in[8] = { 1, 2, 4, 5, 6, 8, 9, 10 };\n");
            mb_ci_buf_puts(&code, "        int64_t bias = 10;\n");
            mb_ci_buf_puts(&code, "        MbEnv_7 map_env = ");
            CHECK(mb_closure_emit_env_init(&c_map_fn, &code).err == MB_CI_OK);
            mb_ci_buf_puts(&code, ";\n");
            mb_ci_buf_puts(&code, "        TestVecI64 out_vec;\n");
            mb_ci_buf_puts(&code, "        out_vec.len = 0u; out_vec.cap = 32u;\n");
            CHECK(mb_iter_emit_c99(&p_copied_fm, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(out_vec.len == 4u && out_vec.data[0] == 14 && out_vec.data[1] == 16 && out_vec.data[2] == 18 && out_vec.data[3] == 20);\n");

            mb_ci_buf_puts(&code, "        const PairKey pk_arr[2] = { { 1, 5 }, { 2, 7 } };\n");
            CHECK(mb_iter_emit_c99(&p_cloned, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(cloned_sum == 212);\n");

            CHECK(mb_iter_emit_c99(&p_try_ok, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(tf_ok.is_ok && tf_ok.ok == 15);\n");

            CHECK(mb_iter_emit_c99(&p_try_err, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(!tf_err.is_ok && tf_err.err == -7);\n");

            CHECK(mb_iter_emit_c99(&p_pos, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(pos_res.is_some && pos_res.val == 5u);\n");

            CHECK(mb_iter_emit_c99(&p_any_all, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(has_gt9);\n");

            CHECK(mb_iter_emit_c99(&p_min_nth, &code, 2u).err == MB_CI_OK);
            /* rev of fm_in is [10, 9, 8, 6, 5, 4, 2, 1]; nth(2) == 8 */
            mb_ci_buf_puts(&code, "        assert(nth_res.is_some && nth_res.val == 8);\n");

            mb_ci_buf_puts(&code, "        int64_t sm_arr[3] = { 1, 2, 3 };\n");
            CHECK(mb_iter_emit_c99(&p_slice_mut, &code, 2u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "        assert(sm_arr[0] == 101 && sm_arr[1] == 102 && sm_arr[2] == 103);\n");

            /* Inline All + Min + empty slice NULL pointer safety (zero UB!) */
            {
                MbIterPipeline p_all;
                MbIterPipeline p_min_empty;
                mb_iter_init(&p_all, 38u);
                CHECK(mb_iter_set_slice(&p_all, "fm_in", "8u", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_term_all(&p_all, "all_pos", "{item} > 0").err == MB_CI_OK);
                CHECK(mb_iter_emit_c99(&p_all, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(all_pos);\n");
                mb_iter_free(&p_all);

                mb_iter_init(&p_min_empty, 39u);
                CHECK(mb_iter_set_slice(&p_min_empty, "NULL", "0u", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_term_min(&p_min_empty, "empty_min", NULL, NULL).err == MB_CI_OK);
                CHECK(mb_iter_emit_c99(&p_min_empty, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(!empty_min.is_some);\n");
                mb_iter_free(&p_min_empty);
            }

            /* Inline CollectToVec without push_fn + multi-Chain A.chain(B).chain(C).rev() */
            {
                MbIterPipeline pa;
                MbIterPipeline pb;
                MbIterPipeline pc;
                mb_iter_init(&pa, 40u);
                mb_iter_init(&pb, 41u);
                mb_iter_init(&pc, 42u);
                CHECK(mb_iter_set_range(&pa, "1", "3", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_set_range(&pb, "10", "12", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_set_range(&pc, "100", "102", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_chain(&pa, &pb).err == MB_CI_OK);
                CHECK(mb_iter_add_chain(&pa, &pc).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pa).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_vec(&pa, "ch_vec", NULL, "data", "len", "cap").err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        TestVecI64 ch_vec; ch_vec.len = 0u; ch_vec.cap = 32u;\n");
                CHECK(mb_iter_emit_c99(&pa, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(ch_vec.len == 6u && ch_vec.data[0] == 101 && ch_vec.data[1] == 100 && ch_vec.data[2] == 11 && ch_vec.data[3] == 10 && ch_vec.data[4] == 2 && ch_vec.data[5] == 1);\n");
                mb_iter_free(&pc);
                mb_iter_free(&pb);
                mb_iter_free(&pa);
            }

            /* Adversarial: zip(b.rev()).rev(), take(2).chain(skip(1)).rev(), filter.zip(filter),
             * enumerate().rev(), narrow uint8_t range, split filter_map, rev().rev(), min/max tie-breaking */
            {
                MbIterPipeline pz_a;
                MbIterPipeline pz_b;
                MbIterPipeline pch_a;
                MbIterPipeline pch_b;
                MbIterPipeline pfz_a;
                MbIterPipeline pfz_b;
                MbIterPipeline penum_rev;
                MbIterPipeline pu8;
                MbIterPipeline pfm_split;
                MbIterPipeline pdbl_rev;
                MbIterPipeline ptie_min;
                MbIterPipeline ptie_max;

                /* [1,2].zip([10,20,30,40].rev()).rev() => [(2,30), (1,40)] */
                mb_iter_init(&pz_a, 50u);
                mb_iter_init(&pz_b, 51u);
                CHECK(mb_iter_set_range(&pz_a, "1", "3", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_set_slice(&pz_b, "zb_arr", "4u", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pz_b).err == MB_CI_OK);
                CHECK(mb_iter_add_zip(&pz_a, &pz_b, NULL).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pz_a).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_array(&pz_a, "zr_out", "zr_len", "4").err == MB_CI_OK);

                /* (1..5).take(2).chain((10..13).skip(1)).rev() => [12, 11, 2, 1] */
                mb_iter_init(&pch_a, 52u);
                mb_iter_init(&pch_b, 53u);
                CHECK(mb_iter_set_range(&pch_a, "1", "5", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_take(&pch_a, "2u").err == MB_CI_OK);
                CHECK(mb_iter_set_range(&pch_b, "10", "13", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_skip(&pch_b, "1u").err == MB_CI_OK);
                CHECK(mb_iter_add_chain(&pch_a, &pch_b).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pch_a).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_array(&pch_a, "cr_out", "cr_len", "8").err == MB_CI_OK);

                /* (0..10).filter(even).zip((0..10).filter(%3==0)) => (0,0),(2,3),(4,6),(6,9) -> sum(a+b)=30 */
                mb_iter_init(&pfz_a, 54u);
                mb_iter_init(&pfz_b, 55u);
                CHECK(mb_iter_set_range(&pfz_a, "0", "10", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_filter(&pfz_a, "({item} % 2) == 0").err == MB_CI_OK);
                CHECK(mb_iter_set_range(&pfz_b, "0", "10", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_filter(&pfz_b, "({item} % 3) == 0").err == MB_CI_OK);
                CHECK(mb_iter_add_zip(&pfz_a, &pfz_b, NULL).err == MB_CI_OK);
                CHECK(mb_iter_add_map(&pfz_a, "{item}.first + {item}.second", "int64_t").err == MB_CI_OK);
                CHECK(mb_iter_term_sum(&pfz_a, "fz_sum", "int64_t").err == MB_CI_OK);

                /* [10,20,30].enumerate().rev() => (2,30),(1,20),(0,10) */
                mb_iter_init(&penum_rev, 56u);
                CHECK(mb_iter_set_slice(&penum_rev, "er_in", "3u", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_enumerate(&penum_rev, NULL).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&penum_rev).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_array(&penum_rev, "er_out", "er_len", "4").err == MB_CI_OK);

                /* Narrow uint8_t inclusive range 0u..=5u -> sum 15 */
                mb_iter_init(&pu8, 57u);
                CHECK(mb_iter_set_range(&pu8, "0u", "5u", "uint8_t", true).err == MB_CI_OK);
                CHECK(mb_iter_term_sum(&pu8, "u8_sum", "uint32_t").err == MB_CI_OK);

                /* Split FilterMap + double .rev().rev() */
                mb_iter_init(&pfm_split, 58u);
                CHECK(mb_iter_set_range(&pfm_split, "1", "7", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_filter_map(&pfm_split, "({item} & 1) == 1", "{item} * 10", "int64_t").err == MB_CI_OK);
                CHECK(mb_iter_term_sum(&pfm_split, "fms_sum", "int64_t").err == MB_CI_OK);

                mb_iter_init(&pdbl_rev, 59u);
                CHECK(mb_iter_set_range(&pdbl_rev, "1", "4", "int64_t", false).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pdbl_rev).err == MB_CI_OK);
                CHECK(mb_iter_add_rev(&pdbl_rev).err == MB_CI_OK);
                CHECK(mb_iter_term_collect_to_array(&pdbl_rev, "dr_out", "dr_len", "4").err == MB_CI_OK);

                /* Min (first tie) & Max (last tie) over PairKey by .k */
                mb_iter_init(&ptie_min, 60u);
                CHECK(mb_iter_set_slice(&ptie_min, "tie_arr", "4u", "PairKey", false).err == MB_CI_OK);
                CHECK(mb_iter_term_min(&ptie_min, "tie_min", NULL,
                                       "({a}.k < {b}.k) ? -1 : (({a}.k > {b}.k) ? 1 : 0)").err == MB_CI_OK);

                mb_iter_init(&ptie_max, 61u);
                CHECK(mb_iter_set_slice(&ptie_max, "tie_arr", "4u", "PairKey", false).err == MB_CI_OK);
                CHECK(mb_iter_term_max(&ptie_max, "tie_max", NULL,
                                       "({a}.k < {b}.k) ? -1 : (({a}.k > {b}.k) ? 1 : 0)").err == MB_CI_OK);

                mb_ci_buf_puts(&code, "        const int64_t zb_arr[4] = { 10, 20, 30, 40 };\n");
                CHECK(mb_iter_emit_c99(&pz_a, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(zr_len == 2u && zr_out[0].first == 2 && zr_out[0].second == 30 && zr_out[1].first == 1 && zr_out[1].second == 40);\n");

                CHECK(mb_iter_emit_c99(&pch_a, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(cr_len == 4u && cr_out[0] == 12 && cr_out[1] == 11 && cr_out[2] == 2 && cr_out[3] == 1);\n");

                CHECK(mb_iter_emit_c99(&pfz_a, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(fz_sum == 30);\n");

                mb_ci_buf_puts(&code, "        const int64_t er_in[3] = { 10, 20, 30 };\n");
                CHECK(mb_iter_emit_c99(&penum_rev, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(er_len == 3u && er_out[0].index == 2u && er_out[0].value == 30 && er_out[2].index == 0u && er_out[2].value == 10);\n");

                CHECK(mb_iter_emit_c99(&pu8, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(u8_sum == 15u);\n");

                CHECK(mb_iter_emit_c99(&pfm_split, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(fms_sum == 90);\n");

                CHECK(mb_iter_emit_c99(&pdbl_rev, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(dr_len == 3u && dr_out[0] == 1 && dr_out[1] == 2 && dr_out[2] == 3);\n");

                mb_ci_buf_puts(&code, "        const PairKey tie_arr[4] = { { 2, 10 }, { 5, 20 }, { 2, 30 }, { 5, 40 } };\n");
                CHECK(mb_iter_emit_c99(&ptie_min, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(tie_min.is_some && tie_min.val.k == 2 && tie_min.val.v == 10);\n");
                CHECK(mb_iter_emit_c99(&ptie_max, &code, 2u).err == MB_CI_OK);
                mb_ci_buf_puts(&code, "        assert(tie_max.is_some && tie_max.val.k == 5 && tie_max.val.v == 40);\n");

                mb_iter_free(&ptie_max);
                mb_iter_free(&ptie_min);
                mb_iter_free(&pdbl_rev);
                mb_iter_free(&pfm_split);
                mb_iter_free(&pu8);
                mb_iter_free(&penum_rev);
                mb_iter_free(&pfz_b);
                mb_iter_free(&pfz_a);
                mb_iter_free(&pch_b);
                mb_iter_free(&pch_a);
                mb_iter_free(&pz_b);
                mb_iter_free(&pz_a);
            }

            mb_ci_buf_puts(&code, "    }\n\n");
            mb_iter_free(&p_copied_fm);
            mb_iter_free(&p_cloned);
            mb_iter_free(&p_try_ok);
            mb_iter_free(&p_try_err);
            mb_iter_free(&p_pos);
            mb_iter_free(&p_any_all);
            mb_iter_free(&p_min_nth);
            mb_iter_free(&p_slice_mut);
        }

        {
            MbIterPipeline custom;
            mb_iter_init(&custom, 62u);
            CHECK(mb_iter_set_custom(&custom, "CustomCounter", "(CustomCounter){ 1, 7 }",
                                     "custom_next", "CustomOption", "some", "value", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_add_filter(&custom, "({item} % 2) != 0").err == MB_CI_OK);
            CHECK(mb_iter_add_map(&custom, "{item} * 2", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_term_sum(&custom, "custom_sum", "int64_t").err == MB_CI_OK);
            CHECK(mb_iter_emit_c99(&custom, &code, 1u).err == MB_CI_OK);
            mb_ci_buf_puts(&code, "    assert(custom_sum == 18);\n");
            mb_iter_free(&custom);
        }

        mb_ci_buf_puts(&code, "    return 0;\n}\n");

        mb_closure_free(&c_fnmut);
        mb_closure_free(&c_move);
        mb_closure_free(&c_zero);
        mb_closure_free(&c_once);
        mb_closure_free(&c_sort);
        mb_closure_free(&c_bsearch);
        mb_closure_free(&c_map_fn);
    }

    CHECK(!code.oom);

    /* Write generated C99 source to /tmp */
    fp = fopen(src_path, "wb");
    CHECK(fp != NULL);
    CHECK(fwrite(mb_ci_buf_cstr(&code), 1u, code.len, fp) == code.len);
    CHECK(fclose(fp) == 0);

    /* Compile generated C99 with strict ISO C99 flags */
    rc = system(compile_cmd);
    if (rc != 0) {
        fprintf(stderr, "Generated C99 failed strict compilation (rc=%d):\n%s\n",
                rc, mb_ci_buf_cstr(&code));
    }
    CHECK(rc == 0);

    /* Execute generated binary and verify all assertions pass */
    rc = system(bin_path);
    if (rc != 0) {
        fprintf(stderr, "Generated C99 binary failed at runtime (rc=%d)\n", rc);
    }
    CHECK(rc == 0);

    /* Clean up temp files */
    (void)remove(src_path);
    (void)remove(bin_path);
    mb_ci_buf_free(&code);
}

int main(void) {
    printf("Running mblaze closure_iter test suite...\n");
    RUN_TEST(test_closure_capture_classification);
    RUN_TEST(test_closure_scanner_skips_literals_comments_members_shadows);
    RUN_TEST(test_closure_errors_and_trampolines);
    RUN_TEST(test_iter_validation_errors);
    RUN_TEST(test_end_to_end_live_c99_compile_and_run);
    printf("All %u/%u closure_iter tests passed.\n", g_tests_passed, g_tests_run);
    return 0;
}
