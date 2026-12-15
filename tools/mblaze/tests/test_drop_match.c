#include "drop_match.h"

#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_tests_run = 0u;
static uint32_t g_tests_passed = 0u;

#define CHECK(cond)                                                            \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);   \
            exit(1);                                                           \
        }                                                                      \
    } while (0)

#define RUN_TEST(fn)                                                           \
    do {                                                                       \
        g_tests_run += 1u;                                                     \
        fn();                                                                  \
        g_tests_passed += 1u;                                                  \
        printf("  [PASS] %s\n", #fn);                                          \
    } while (0)

static bool str_contains(const char *haystack, const char *needle) {
    return haystack != NULL && needle != NULL && strstr(haystack, needle) != NULL;
}

static size_t count_substr(const char *haystack, const char *needle) {
    size_t count = 0u;
    size_t nlen;
    const char *p = haystack;
    if (haystack == NULL || needle == NULL || needle[0] == '\0') {
        return 0u;
    }
    nlen = strlen(needle);
    while ((p = strstr(p, needle)) != NULL) {
        count += 1u;
        p += nlen;
    }
    return count;
}

static bool has_diag_kind(const MbMatchResult *res, MbDmDiagKind kind, const char *substr) {
    size_t i;
    for (i = 0u; i < res->diag_count; i += 1u) {
        if (res->diags[i].kind == kind) {
            if (substr == NULL || str_contains(res->diags[i].message, substr)) {
                return true;
            }
        }
    }
    return false;
}

/* =========================================================================
 * PART 1 UNIT TESTS: Pattern-Match Decision-Tree Compiler
 * ========================================================================= */

static void test_match_int_and_ranges(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    MbDmMatchArm arms[5];
    MbMatchResult res;
    MbDmBuf out;
    MbMatchEmitOpts opts;

    CHECK(mc != NULL);

    /* Mix exact int, inclusive range, exclusive range, negative range, wildcard */
    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_int(mc, 0);
    arms[0].guard_expr = NULL;
    arms[0].body_code = "100";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_range_i64(mc, 1, 9, true); /* 1..=9 */
    arms[1].guard_expr = NULL;
    arms[1].body_code = "200";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_range_i64(mc, 10, 20, false); /* 10..20 -> 10..=19 */
    arms[2].guard_expr = NULL;
    arms[2].body_code = "300";

    arms[3].arm_idx = 3u;
    arms[3].pat = mb_pat_range_i64(mc, INT64_MIN, -1, true);
    arms[3].guard_expr = NULL;
    arms[3].body_code = "400";

    arms[4].arm_idx = 4u;
    arms[4].pat = mb_pat_wildcard(mc);
    arms[4].guard_expr = NULL;
    arms[4].body_code = "500";

    res = mb_match_compile(mc, "x", NULL, arms, 5u);
    CHECK(res.is_exhaustive);
    CHECK(!res.has_error);
    CHECK(res.root != NULL);
    CHECK(res.root->kind == MB_DN_SWITCH_INT);

    mb_dm_buf_init(&out);
    memset(&opts, 0, sizeof(opts));
    opts.result_var = "out";
    CHECK(mb_match_emit_c99(&res, arms, 5u, &opts, &out));
    CHECK(str_contains(mb_dm_buf_cstr(&out), "(-9223372036854775807LL - 1LL)"));
    CHECK(str_contains(mb_dm_buf_cstr(&out), "<= 19LL"));
    mb_dm_buf_free(&out);

    /* Finite u8 domain exhaustiveness: 0 + 1..=255 => exhaustive! */
    {
        MbDmScrutDesc u8_desc;
        MbDmMatchArm u8_arms[2];
        MbMatchResult u8_res;
        memset(&u8_desc, 0, sizeof(u8_desc));
        u8_desc.kind = MB_DM_SCRUT_UINT;
        u8_desc.has_finite_bounds = true;
        u8_desc.min_u = 0u;
        u8_desc.max_u = 255u;

        u8_arms[0].arm_idx = 0u;
        u8_arms[0].pat = mb_pat_uint(mc, 0u);
        u8_arms[0].guard_expr = NULL;
        u8_arms[0].body_code = "0";

        u8_arms[1].arm_idx = 1u;
        u8_arms[1].pat = mb_pat_range_u64(mc, 1u, 255u, true);
        u8_arms[1].guard_expr = NULL;
        u8_arms[1].body_code = "1";

        u8_res = mb_match_compile(mc, "b", &u8_desc, u8_arms, 2u);
        CHECK(u8_res.is_exhaustive);
        CHECK(u8_res.diag_count == 0u);
    }

    /* Empty exclusive range `5..5` triggers MB_DM_DIAG_EMPTY_RANGE */
    {
        MbDmMatchArm er_arms[2];
        MbMatchResult er_res;
        er_arms[0].arm_idx = 0u;
        er_arms[0].pat = mb_pat_range_i64(mc, 5, 5, false);
        er_arms[0].guard_expr = NULL;
        er_arms[0].body_code = "0";

        er_arms[1].arm_idx = 1u;
        er_arms[1].pat = mb_pat_wildcard(mc);
        er_arms[1].guard_expr = NULL;
        er_arms[1].body_code = "1";

        er_res = mb_match_compile(mc, "x", NULL, er_arms, 2u);
        CHECK(er_res.is_exhaustive);
        CHECK(has_diag_kind(&er_res, MB_DM_DIAG_EMPTY_RANGE, NULL));
        CHECK(has_diag_kind(&er_res, MB_DM_DIAG_UNREACHABLE_ARM, NULL));
    }

    mb_match_compiler_free(mc);
}

static void test_match_char_and_bool(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    MbDmMatchArm bool_arms[2];
    MbMatchResult res;

    /* Exhaustive bool */
    bool_arms[0].arm_idx = 0u;
    bool_arms[0].pat = mb_pat_bool(mc, true);
    bool_arms[0].guard_expr = NULL;
    bool_arms[0].body_code = "1";

    bool_arms[1].arm_idx = 1u;
    bool_arms[1].pat = mb_pat_bool(mc, false);
    bool_arms[1].guard_expr = NULL;
    bool_arms[1].body_code = "0";

    res = mb_match_compile(mc, "flag", NULL, bool_arms, 2u);
    CHECK(res.is_exhaustive);
    CHECK(res.diag_count == 0u);

    /* Non-exhaustive bool (missing false) */
    res = mb_match_compile(mc, "flag", NULL, bool_arms, 1u);
    CHECK(!res.is_exhaustive);
    CHECK(has_diag_kind(&res, MB_DM_DIAG_NON_EXHAUSTIVE, "false"));

    /* Char ranges without wildcard => non-exhaustive */
    {
        MbDmMatchArm char_arms[2];
        char_arms[0].arm_idx = 0u;
        char_arms[0].pat = mb_pat_range_char(mc, (uint32_t)'a', (uint32_t)'z', true);
        char_arms[0].guard_expr = NULL;
        char_arms[0].body_code = "1";

        char_arms[1].arm_idx = 1u;
        char_arms[1].pat = mb_pat_range_char(mc, (uint32_t)'0', (uint32_t)'9', true);
        char_arms[1].guard_expr = NULL;
        char_arms[1].body_code = "2";

        res = mb_match_compile(mc, "ch", NULL, char_arms, 2u);
        CHECK(!res.is_exhaustive);
        CHECK(has_diag_kind(&res, MB_DM_DIAG_NON_EXHAUSTIVE, "char"));
    }

    mb_match_compiler_free(mc);
}

static void test_match_string_literals(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    MbDmMatchArm arms[3];
    MbMatchResult res;
    MbDmBuf out;
    MbMatchEmitOpts opts;

    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_str(mc, "let", 3u);
    arms[0].guard_expr = NULL;
    arms[0].body_code = "1";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_str(mc, "fn", 2u);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "2";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_wildcard(mc);
    arms[2].guard_expr = NULL;
    arms[2].body_code = "0";

    /* Non-exhaustive without arm 2 */
    res = mb_match_compile(mc, "tok", NULL, arms, 2u);
    CHECK(!res.is_exhaustive);
    CHECK(has_diag_kind(&res, MB_DM_DIAG_NON_EXHAUSTIVE, "string"));

    /* Exhaustive with arm 2 */
    res = mb_match_compile(mc, "tok", NULL, arms, 3u);
    CHECK(res.is_exhaustive);
    CHECK(res.root->kind == MB_DN_SWITCH_STR);

    mb_dm_buf_init(&out);
    memset(&opts, 0, sizeof(opts));
    opts.result_var = "kw";
    CHECK(mb_match_emit_c99(&res, arms, 3u, &opts, &out));
    CHECK(str_contains(mb_dm_buf_cstr(&out), "memcmp((tok).ptr, \"let\""));
    mb_dm_buf_free(&out);

    mb_match_compiler_free(mc);
}

static void test_match_enum_variants_and_exhaustiveness(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    static const MbDmEnumVariantDesc expr_vars[3] = {
        { "Unit", 0u, "Expr__TAG_Unit" },
        { "Lit",  1u, "Expr__TAG_Lit" },
        { "Call", 2u, "Expr__TAG_Call" }
    };
    static const MbDmEnumDesc expr_desc = { "Expr", expr_vars, 3u };
    MbDmScrutDesc sdesc;
    MbDmMatchArm arms[3];
    const MbDmPat *lit_subs[1];
    MbDmFieldPat call_fields[2];
    MbMatchResult res;

    mb_match_register_enum(mc, &expr_desc);
    memset(&sdesc, 0, sizeof(sdesc));
    sdesc.kind = MB_DM_SCRUT_ENUM;
    sdesc.enum_desc = &expr_desc;

    lit_subs[0] = mb_pat_bind(mc, "n", "int64_t", MB_DM_BIND_VALUE, NULL);
    call_fields[0].field_name = "id";
    call_fields[0].pat = mb_pat_bind(mc, "id", "int64_t", MB_DM_BIND_VALUE, NULL);
    call_fields[1].field_name = "argc";
    call_fields[1].pat = mb_pat_bind(mc, "argc", "int64_t", MB_DM_BIND_VALUE, NULL);

    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_variant_unit(mc, "Expr", "Unit", 0u, 3u, "Expr__TAG_Unit");
    arms[0].guard_expr = NULL;
    arms[0].body_code = "0";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_variant_tuple(mc, "Expr", "Lit", 1u, 3u, "Expr__TAG_Lit", lit_subs, 1u);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "n";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_variant_struct(mc, "Expr", "Call", 2u, 3u, "Expr__TAG_Call", call_fields, 2u);
    arms[2].guard_expr = NULL;
    arms[2].body_code = "id + argc";

    /* Missing Expr::Call => non-exhaustive naming 'Expr::Call' */
    res = mb_match_compile(mc, "e", &sdesc, arms, 2u);
    CHECK(!res.is_exhaustive);
    CHECK(has_diag_kind(&res, MB_DM_DIAG_NON_EXHAUSTIVE, "Expr::Call"));

    /* All 3 variants => exhaustive with zero default fail */
    res = mb_match_compile(mc, "e", &sdesc, arms, 3u);
    CHECK(res.is_exhaustive);
    CHECK(res.diag_count == 0u);
    CHECK(res.root->kind == MB_DN_SWITCH_TAG);
    CHECK(res.root->default_target == NULL);

    mb_match_compiler_free(mc);
}

static void test_match_nested_or_patterns_and_bindings(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    const MbDmPat *left_alts[2];
    const MbDmPat *right_alts[2];
    const MbDmPat *tup_elems[2];
    MbDmMatchArm arms[2];
    MbMatchResult res;

    /* (1 | 2, 3 | 4) => arm 0; _ => arm 1  (verify DAG sharing of col 1 check!) */
    left_alts[0] = mb_pat_int(mc, 1);
    left_alts[1] = mb_pat_int(mc, 2);
    right_alts[0] = mb_pat_int(mc, 3);
    right_alts[1] = mb_pat_int(mc, 4);
    tup_elems[0] = mb_pat_or(mc, left_alts, 2u);
    tup_elems[1] = mb_pat_or(mc, right_alts, 2u);

    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_tuple(mc, tup_elems, 2u);
    arms[0].guard_expr = NULL;
    arms[0].body_code = "1";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_wildcard(mc);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "0";

    res = mb_match_compile(mc, "pair", NULL, arms, 2u);
    CHECK(res.is_exhaustive);
    CHECK(!res.has_error);
    /* Both case 1 and case 2 share the exact same inner switch over pair._1 */
    CHECK(res.shared_nodes >= 1u);

    /* Inconsistent bindings in or-pattern: Some(x) | None => error diagnostic */
    {
        const MbDmPat *some_sub[1];
        const MbDmPat *bad_alts[2];
        MbDmMatchArm bad_arms[2];
        MbMatchResult bad_res;

        some_sub[0] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
        bad_alts[0] = mb_pat_variant_tuple(mc, "Opt", "Some", 1u, 2u, NULL, some_sub, 1u);
        bad_alts[1] = mb_pat_variant_unit(mc, "Opt", "None", 0u, 2u, NULL);

        bad_arms[0].arm_idx = 0u;
        bad_arms[0].pat = mb_pat_or(mc, bad_alts, 2u);
        bad_arms[0].guard_expr = NULL;
        bad_arms[0].body_code = "0";

        bad_arms[1].arm_idx = 1u;
        bad_arms[1].pat = mb_pat_wildcard(mc);
        bad_arms[1].guard_expr = NULL;
        bad_arms[1].body_code = "1";

        bad_res = mb_match_compile(mc, "o", NULL, bad_arms, 2u);
        CHECK(bad_res.has_error);
        CHECK(has_diag_kind(&bad_res, MB_DM_DIAG_OR_BINDING_MISMATCH, NULL));
    }

    mb_match_compiler_free(mc);
}

static void test_match_guard_fallthrough_no_duplication(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    MbDmMatchArm arms[6];
    const MbDmPat *t0[2], *t1[2], *t2[2], *t3[2], *t4[2];
    MbMatchResult res;
    MbDmBuf out;
    MbMatchEmitOpts opts;

    /*
     * match (a, b) {
     *   (1, x) if x > 10 => 100,
     *   (2, x) if x > 20 => 200,
     *   (_, 7)  => 77,
     *   (_, 8)  => 88,
     *   (_, 9)  => 99,
     *   _       => 0,
     * }
     * Guard failures on arm 0, arm 1, AND default a != 1,2 ALL share
     * the SINGLE fallback switch over `b` {7, 8, 9} without duplicating it!
     */
    t0[0] = mb_pat_int(mc, 1);
    t0[1] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_tuple(mc, t0, 2u);
    arms[0].guard_expr = "x > 10";
    arms[0].body_code = "100";

    t1[0] = mb_pat_int(mc, 2);
    t1[1] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_tuple(mc, t1, 2u);
    arms[1].guard_expr = "x > 20";
    arms[1].body_code = "200";

    t2[0] = mb_pat_wildcard(mc);
    t2[1] = mb_pat_int(mc, 7);
    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_tuple(mc, t2, 2u);
    arms[2].guard_expr = NULL;
    arms[2].body_code = "77";

    t3[0] = mb_pat_wildcard(mc);
    t3[1] = mb_pat_int(mc, 8);
    arms[3].arm_idx = 3u;
    arms[3].pat = mb_pat_tuple(mc, t3, 2u);
    arms[3].guard_expr = NULL;
    arms[3].body_code = "88";

    t4[0] = mb_pat_wildcard(mc);
    t4[1] = mb_pat_int(mc, 9);
    arms[4].arm_idx = 4u;
    arms[4].pat = mb_pat_tuple(mc, t4, 2u);
    arms[4].guard_expr = NULL;
    arms[4].body_code = "99";

    arms[5].arm_idx = 5u;
    arms[5].pat = mb_pat_wildcard(mc);
    arms[5].guard_expr = NULL;
    arms[5].body_code = "0";

    res = mb_match_compile(mc, "p", NULL, arms, 6u);
    CHECK(res.is_exhaustive);
    CHECK(!res.has_error);
    CHECK(res.shared_nodes >= 1u);

    mb_dm_buf_init(&out);
    memset(&opts, 0, sizeof(opts));
    opts.result_var = "r";
    CHECK(mb_match_emit_c99(&res, arms, 6u, &opts, &out));
    /* Verify the fallback switch body (77/88/99) is emitted EXACTLY ONCE! */
    CHECK(count_substr(mb_dm_buf_cstr(&out), "r = (77);") == 1u);
    CHECK(count_substr(mb_dm_buf_cstr(&out), "r = (88);") == 1u);
    CHECK(count_substr(mb_dm_buf_cstr(&out), "r = (99);") == 1u);
    mb_dm_buf_free(&out);

    /* Guard without fallback => non-exhaustive diagnostic naming guard */
    {
        MbDmMatchArm g_arm[1];
        MbMatchResult g_res;
        g_arm[0].arm_idx = 0u;
        g_arm[0].pat = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
        g_arm[0].guard_expr = "x > 0";
        g_arm[0].body_code = "x";
        g_res = mb_match_compile(mc, "v", NULL, g_arm, 1u);
        CHECK(!g_res.is_exhaustive);
        CHECK(has_diag_kind(&g_res, MB_DM_DIAG_NON_EXHAUSTIVE, "guard on arm 0"));
    }

    mb_match_compiler_free(mc);
}

static void test_match_slice_patterns(void) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    const MbDmPat *one_pre[1];
    const MbDmPat *ht_pre[1];
    const MbDmPat *ht_suf[1];
    MbDmMatchArm arms[3];
    MbMatchResult res;

    one_pre[0] = mb_pat_bind(mc, "a", "int64_t", MB_DM_BIND_VALUE, NULL);
    ht_pre[0] = mb_pat_bind(mc, "head", "int64_t", MB_DM_BIND_VALUE, NULL);
    ht_suf[0] = mb_pat_bind(mc, "tail", "int64_t", MB_DM_BIND_VALUE, NULL);

    /* [] => 0; [a] => a; [head, rest @ .., tail] => head + tail */
    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_slice(mc, NULL, 0u, false, NULL, NULL, MB_DM_BIND_VALUE, NULL, 0u);
    arms[0].guard_expr = NULL;
    arms[0].body_code = "0";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_slice(mc, one_pre, 1u, false, NULL, NULL, MB_DM_BIND_VALUE, NULL, 0u);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "a";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_slice(mc, ht_pre, 1u, true, "rest", "I64Slice", MB_DM_BIND_VALUE, ht_suf, 1u);
    arms[2].guard_expr = NULL;
    arms[2].body_code = "head + tail + (int64_t)rest.len";

    res = mb_match_compile(mc, "s", NULL, arms, 3u);
    CHECK(res.is_exhaustive);
    CHECK(res.diag_count == 0u);

    /* Drop [a] (length 1) -> non-exhaustive reporting missing slice length 1! */
    {
        MbDmMatchArm missing1[2];
        MbMatchResult res2;
        missing1[0] = arms[0];
        missing1[1] = arms[2];
        missing1[1].arm_idx = 1u;
        res2 = mb_match_compile(mc, "s", NULL, missing1, 2u);
        CHECK(!res2.is_exhaustive);
        CHECK(has_diag_kind(&res2, MB_DM_DIAG_NON_EXHAUSTIVE, "slice length 1"));
    }

    mb_match_compiler_free(mc);
}

/* =========================================================================
 * PART 2 UNIT TESTS: Drop / DropWith<Alloc> Scope-Exit Elaborator
 * ========================================================================= */

static void test_drop_basic_reverse_order_and_copy_elision(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc fn_sc;
    MbDropLocalDesc la, lb, lc, ld;
    MbDmBuf out;
    const char *s;
    const char *p_d;
    const char *p_c;
    const char *p_a;

    mb_dm_buf_init(&out);
    memset(&fn_sc, 0, sizeof(fn_sc));
    fn_sc.kind = MB_SCOPE_FN;
    CHECK(mb_drop_enter_scope(ds, &fn_sc));

    memset(&la, 0, sizeof(la));
    la.name = "a"; la.c_name = "a"; la.c_type = "Guard";
    la.glue_kind = MB_DROP_FN; la.drop_fn = "guard_drop";
    la.initial_state = MB_LOCAL_LIVE;
    CHECK(mb_drop_declare_local(ds, &la, &out) != MB_LOCAL_ID_NONE);

    memset(&lb, 0, sizeof(lb));
    lb.name = "b"; lb.c_name = "b"; lb.c_type = "int64_t";
    lb.glue_kind = MB_DROP_NONE; /* Copy / !needs_drop */
    lb.initial_state = MB_LOCAL_LIVE;
    CHECK(mb_drop_declare_local(ds, &lb, &out) != MB_LOCAL_ID_NONE);

    memset(&lc, 0, sizeof(lc));
    lc.name = "c"; lc.c_name = "c"; lc.c_type = "Vec";
    lc.glue_kind = MB_DROP_WITH_ALLOC; lc.drop_fn = "vec_drop_with";
    CHECK(mb_drop_declare_local(ds, &lc, &out) == MB_LOCAL_ID_NONE);
    CHECK(mb_drop_last_error(ds) == MB_DROP_ERR_INVALID_LOCAL);
    lc.alloc_expr = "&arena";
    lc.initial_state = MB_LOCAL_LIVE;
    CHECK(mb_drop_declare_local(ds, &lc, &out) != MB_LOCAL_ID_NONE);

    memset(&ld, 0, sizeof(ld));
    ld.name = "d"; ld.c_name = "d"; ld.c_type = "Guard";
    ld.glue_kind = MB_DROP_FN; ld.drop_fn = "guard_drop";
    ld.initial_state = MB_LOCAL_LIVE;
    CHECK(mb_drop_declare_local(ds, &ld, &out) != MB_LOCAL_ID_NONE);

    CHECK(mb_drop_exit_scope(ds, &out));
    s = mb_dm_buf_cstr(&out);
    p_d = strstr(s, "guard_drop(&d);");
    p_c = strstr(s, "vec_drop_with(c, &arena);");
    p_a = strstr(s, "guard_drop(&a);");
    CHECK(p_d != NULL && p_c != NULL && p_a != NULL);
    CHECK(p_d < p_c && p_c < p_a);
    CHECK(strstr(s, "&b") == NULL); /* Copy type elided completely */
    CHECK(strstr(s, "__drop_flag") == NULL); /* Zero dynamic flags needed */

    mb_dm_buf_free(&out);
    mb_drop_scope_free(ds);
}

static void test_drop_return_eval_order(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc sc_fn, sc_b1, sc_b2;
    MbDropLocalDesc la, lb, lc;
    MbDmBuf out;
    const char *s, *p_eval, *p_c, *p_b, *p_a, *p_ret;

    mb_dm_buf_init(&out);
    memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
    memset(&sc_b1, 0, sizeof(sc_b1)); sc_b1.kind = MB_SCOPE_BLOCK;
    memset(&sc_b2, 0, sizeof(sc_b2)); sc_b2.kind = MB_SCOPE_BLOCK;

    memset(&la, 0, sizeof(la));
    la.name = "a"; la.c_name = "a"; la.glue_kind = MB_DROP_FN;
    la.drop_fn = "drop_g"; la.initial_state = MB_LOCAL_LIVE;
    lb = la; lb.name = "b"; lb.c_name = "b";
    lc = la; lc.name = "c"; lc.c_name = "c";

    CHECK(mb_drop_enter_scope(ds, &sc_fn));
    CHECK(mb_drop_declare_local(ds, &la, &out) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_enter_scope(ds, &sc_b1));
    CHECK(mb_drop_declare_local(ds, &lb, &out) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_enter_scope(ds, &sc_b2));
    CHECK(mb_drop_declare_local(ds, &lc, &out) != MB_LOCAL_ID_NONE);

    CHECK(mb_drop_emit_return(ds, "int64_t", "compute(&a, &b, &c)", &out));
    /* Exiting terminated inner block emits zero duplicate drops */
    CHECK(mb_drop_exit_scope(ds, &out));

    s = mb_dm_buf_cstr(&out);
    p_eval = strstr(s, "int64_t __mb_ret_0 = (compute(&a, &b, &c));");
    p_c = strstr(s, "drop_g(&c);");
    p_b = strstr(s, "drop_g(&b);");
    p_a = strstr(s, "drop_g(&a);");
    p_ret = strstr(s, "return __mb_ret_0;");
    CHECK(p_eval != NULL && p_c != NULL && p_b != NULL && p_a != NULL && p_ret != NULL);
    CHECK(p_eval < p_c && p_c < p_b && p_b < p_a && p_a < p_ret);
    CHECK(count_substr(s, "drop_g(&c);") == 1u);

    mb_dm_buf_free(&out);
    mb_drop_scope_free(ds);
}

static void test_drop_break_continue_labeled_loops(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc sc_fn, sc_outer, sc_inner, sc_blk;
    MbDropLocalDesc l_fn, l_hdr, l_obody, l_ibody, l_blk;
    MbDmBuf cnt_out, brk_out;
    MbDropSnapshot snap;
    const char *cs, *bs;

    mb_dm_buf_init(&cnt_out);
    mb_dm_buf_init(&brk_out);

    memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
    memset(&sc_outer, 0, sizeof(sc_outer));
    sc_outer.kind = MB_SCOPE_LOOP;
    sc_outer.label = "outer";
    sc_outer.break_label_c = "__brk_outer";
    sc_outer.continue_label_c = "__cnt_outer";
    sc_outer.break_result_var = "loop_res";
    sc_outer.break_result_ty = "int64_t";

    memset(&sc_inner, 0, sizeof(sc_inner));
    sc_inner.kind = MB_SCOPE_LOOP;
    sc_inner.label = "inner";

    memset(&sc_blk, 0, sizeof(sc_blk));
    sc_blk.kind = MB_SCOPE_BLOCK;

    memset(&l_fn, 0, sizeof(l_fn));
    l_fn.name = "fn_g"; l_fn.c_name = "fn_g"; l_fn.glue_kind = MB_DROP_FN;
    l_fn.drop_fn = "drop_g"; l_fn.initial_state = MB_LOCAL_LIVE;
    l_hdr = l_fn; l_hdr.name = "hdr_g"; l_hdr.c_name = "hdr_g"; l_hdr.lives_across_continue = true;
    l_obody = l_fn; l_obody.name = "obody_g"; l_obody.c_name = "obody_g";
    l_ibody = l_fn; l_ibody.name = "ibody_g"; l_ibody.c_name = "ibody_g";
    l_blk = l_fn; l_blk.name = "blk_g"; l_blk.c_name = "blk_g";

    CHECK(mb_drop_enter_scope(ds, &sc_fn));
    CHECK(mb_drop_declare_local(ds, &l_fn, NULL) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_enter_scope(ds, &sc_outer));
    CHECK(mb_drop_declare_local(ds, &l_hdr, NULL) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_declare_local(ds, &l_obody, NULL) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_enter_scope(ds, &sc_inner));
    CHECK(mb_drop_declare_local(ds, &l_ibody, NULL) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_enter_scope(ds, &sc_blk));
    CHECK(mb_drop_declare_local(ds, &l_blk, NULL) != MB_LOCAL_ID_NONE);

    snap = mb_drop_snapshot(ds);

    /* continue 'outer: drops blk_g -> ibody_g -> obody_g, skips hdr_g & fn_g */
    CHECK(mb_drop_emit_continue(ds, "outer", &cnt_out));
    cs = mb_dm_buf_cstr(&cnt_out);
    CHECK(strstr(cs, "drop_g(&blk_g);") < strstr(cs, "drop_g(&ibody_g);"));
    CHECK(strstr(cs, "drop_g(&ibody_g);") < strstr(cs, "drop_g(&obody_g);"));
    CHECK(strstr(cs, "hdr_g") == NULL);
    CHECK(strstr(cs, "fn_g") == NULL);
    CHECK(str_contains(cs, "goto __cnt_outer;"));

    mb_drop_restore(ds, &snap);

    /* break 'outer expr: evals expr first, drops blk_g -> ibody_g -> obody_g -> hdr_g, skips fn_g */
    CHECK(mb_drop_emit_break(ds, "outer", "read_val(&blk_g)", &brk_out));
    bs = mb_dm_buf_cstr(&brk_out);
    CHECK(strstr(bs, "read_val(&blk_g)") < strstr(bs, "drop_g(&blk_g);"));
    CHECK(strstr(bs, "drop_g(&blk_g);") < strstr(bs, "drop_g(&ibody_g);"));
    CHECK(strstr(bs, "drop_g(&ibody_g);") < strstr(bs, "drop_g(&obody_g);"));
    CHECK(strstr(bs, "drop_g(&obody_g);") < strstr(bs, "drop_g(&hdr_g);"));
    CHECK(strstr(bs, "drop_g(&hdr_g);") < strstr(bs, "loop_res = __mb_brk_val_"));
    CHECK(strstr(bs, "fn_g") == NULL);
    CHECK(str_contains(bs, "goto __brk_outer;"));

    /* Unknown label produces typed error */
    mb_drop_restore(ds, &snap);
    CHECK(!mb_drop_emit_break(ds, "nonexistent", NULL, &brk_out));
    CHECK(mb_drop_last_error(ds) == MB_DROP_ERR_UNKNOWN_LABEL);

    mb_drop_snapshot_free(&snap);
    mb_dm_buf_free(&cnt_out);
    mb_dm_buf_free(&brk_out);
    mb_drop_scope_free(ds);
}

static void test_drop_conditional_move_flags_and_reassignment(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc sc_fn;
    MbDropLocalDesc lx, ly, lz, lc;
    MbLocalId id_x, id_y, id_z, id_c;
    MbDropSnapshot before, after_then, after_else;
    MbDmBuf out;
    const char *s;

    mb_dm_buf_init(&out);
    memset(&sc_fn, 0, sizeof(sc_fn));
    sc_fn.kind = MB_SCOPE_FN;
    CHECK(mb_drop_enter_scope(ds, &sc_fn));

    memset(&lx, 0, sizeof(lx));
    lx.name = "x"; lx.c_name = "x"; lx.c_type = "Guard";
    lx.glue_kind = MB_DROP_FN; lx.drop_fn = "drop_g";
    lx.initial_state = MB_LOCAL_LIVE; lx.needs_dynamic_flag = true;
    id_x = mb_drop_declare_local(ds, &lx, &out);

    memset(&ly, 0, sizeof(ly));
    ly.name = "y"; ly.c_name = "y"; ly.c_type = "Guard";
    ly.glue_kind = MB_DROP_FN; ly.drop_fn = "drop_g";
    ly.initial_state = MB_LOCAL_UNINIT; ly.needs_dynamic_flag = true;
    id_y = mb_drop_declare_local(ds, &ly, &out);

    memset(&lz, 0, sizeof(lz));
    lz.name = "z"; lz.c_name = "z"; lz.c_type = "Guard";
    lz.glue_kind = MB_DROP_FN; lz.drop_fn = "drop_g";
    lz.initial_state = MB_LOCAL_LIVE;
    id_z = mb_drop_declare_local(ds, &lz, &out);

    memset(&lc, 0, sizeof(lc));
    lc.name = "cp"; lc.c_name = "cp"; lc.c_type = "int64_t";
    lc.glue_kind = MB_DROP_NONE;
    lc.initial_state = MB_LOCAL_LIVE;
    id_c = mb_drop_declare_local(ds, &lc, &out);

    before = mb_drop_snapshot(ds);
    /* then branch: move x, init y, move z */
    CHECK(mb_drop_mark_moved(ds, id_x, &out));
    CHECK(mb_drop_mark_init(ds, id_y, &out));
    CHECK(mb_drop_mark_moved(ds, id_z, &out));
    after_then = mb_drop_snapshot(ds);

    /* else branch: keep x, leave y uninit, move z */
    mb_drop_restore(ds, &before);
    CHECK(mb_drop_mark_moved(ds, id_z, &out));
    after_else = mb_drop_snapshot(ds);

    /* Merge */
    CHECK(mb_drop_merge(ds, &after_then, &after_else) == 2u);
    CHECK(mb_drop_local_state(ds, id_x) == MB_LOCAL_MAYBE_LIVE);
    CHECK(mb_drop_local_state(ds, id_y) == MB_LOCAL_MAYBE_LIVE);
    CHECK(mb_drop_local_state(ds, id_z) == MB_LOCAL_MOVED);

    /* Reassign Moved z: MUST NOT emit drop_g(&z) before storing */
    {
        MbDmBuf asgn;
        mb_dm_buf_init(&asgn);
        CHECK(mb_drop_emit_assign(ds, id_z, "make_g(9)", &asgn));
        CHECK(strstr(mb_dm_buf_cstr(&asgn), "drop_g") == NULL);
        CHECK(str_contains(mb_dm_buf_cstr(&asgn), "z = (make_g(9));"));
        CHECK(mb_drop_local_state(ds, id_z) == MB_LOCAL_LIVE);

        /* Reassign Live z: MUST eval RHS into temp, then drop old z, then store */
        mb_dm_buf_clear(&asgn);
        CHECK(mb_drop_emit_assign(ds, id_z, "make_g(10)", &asgn));
        s = mb_dm_buf_cstr(&asgn);
        CHECK(strstr(s, "Guard __mb_asgn_") < strstr(s, "drop_g(&z);"));
        CHECK(strstr(s, "drop_g(&z);") < strstr(s, "z = __mb_asgn_"));

        /* Reassign MaybeLive x: conditionally drops old x under if (__drop_flag_0) */
        mb_dm_buf_clear(&asgn);
        CHECK(mb_drop_emit_assign(ds, id_x, "make_g(11)", &asgn));
        s = mb_dm_buf_cstr(&asgn);
        CHECK(str_contains(s, "if (__drop_flag_0)"));
        CHECK(str_contains(s, "drop_g(&x);"));
        CHECK(str_contains(s, "__drop_flag_0 = true;"));

        /* Reassign Copy cp: bare assignment */
        mb_dm_buf_clear(&asgn);
        CHECK(mb_drop_emit_assign(ds, id_c, "42", &asgn));
        CHECK(strcmp(mb_dm_buf_cstr(&asgn), "cp = (42);\n") == 0);

        mb_dm_buf_free(&asgn);
    }

    /* Exit scope: y is MaybeLive => emits `if (__drop_flag_1)` */
    mb_dm_buf_clear(&out);
    CHECK(mb_drop_exit_scope(ds, &out));
    s = mb_dm_buf_cstr(&out);
    CHECK(str_contains(s, "if (__drop_flag_1)"));
    CHECK(str_contains(s, "drop_g(&y);"));

    mb_drop_snapshot_free(&before);
    mb_drop_snapshot_free(&after_then);
    mb_drop_snapshot_free(&after_else);
    mb_dm_buf_free(&out);
    mb_drop_scope_free(ds);
}

static void test_drop_try_option_and_result(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc sc_fn;
    MbDropLocalDesc la, lb;
    MbTrySpec opt_spec, res_spec;
    MbDmBuf out;
    const char *s;

    mb_dm_buf_init(&out);
    memset(&sc_fn, 0, sizeof(sc_fn));
    sc_fn.kind = MB_SCOPE_FN;
    CHECK(mb_drop_enter_scope(ds, &sc_fn));

    memset(&la, 0, sizeof(la));
    la.name = "a"; la.c_name = "a"; la.glue_kind = MB_DROP_FN;
    la.drop_fn = "drop_g"; la.initial_state = MB_LOCAL_LIVE;
    lb = la; lb.name = "b"; lb.c_name = "b";

    CHECK(mb_drop_declare_local(ds, &la, NULL) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_declare_local(ds, &lb, NULL) != MB_LOCAL_ID_NONE);

    memset(&opt_spec, 0, sizeof(opt_spec));
    opt_spec.kind = MB_TRY_OPTION;
    opt_spec.scrut_expr = "get_opt(&a)";
    opt_spec.scrut_c_type = "OptI64";
    opt_spec.ok_tag_expr = "OPT_SOME";
    opt_spec.ok_payload_field = "val";
    opt_spec.ok_var = "v";
    opt_spec.ok_c_type = "int64_t";
    opt_spec.ret_c_type = "OptI64";
    opt_spec.ret_none_expr = "opt_none()";
    CHECK(mb_drop_emit_try(ds, &opt_spec, &out));

    s = mb_dm_buf_cstr(&out);
    CHECK(strstr(s, "opt_none()") < strstr(s, "drop_g(&b);"));
    CHECK(strstr(s, "drop_g(&b);") < strstr(s, "drop_g(&a);"));
    CHECK(strstr(s, "drop_g(&a);") < strstr(s, "return __mb_try_ret_"));
    CHECK(str_contains(s, "int64_t v = __mb_try_0.val;"));

    mb_dm_buf_clear(&out);
    memset(&res_spec, 0, sizeof(res_spec));
    res_spec.kind = MB_TRY_RESULT;
    res_spec.scrut_expr = "get_res(&b)";
    res_spec.scrut_c_type = "ResI64";
    res_spec.ok_tag_expr = "RES_OK";
    res_spec.ok_payload_field = "ok";
    res_spec.err_payload_field = "err";
    res_spec.ok_var = "w";
    res_spec.ok_c_type = "int64_t";
    res_spec.ret_c_type = "ResI64";
    res_spec.ret_err_ctor_fn = "res_err";
    res_spec.err_convert_fn = "map_err_code";
    CHECK(mb_drop_emit_try(ds, &res_spec, &out));

    s = mb_dm_buf_cstr(&out);
    CHECK(str_contains(s, "res_err(map_err_code(__mb_try_"));
    CHECK(strstr(s, "drop_g(&b);") < strstr(s, "drop_g(&a);"));

    mb_dm_buf_free(&out);
    mb_drop_scope_free(ds);
}

static void test_drop_block_value_and_deferred_flags(void) {
    MbDropScope *ds = mb_drop_scope_new();
    MbDropScopeDesc sc_fn, sc_blk;
    MbDropLocalDesc la, lx;
    MbLocalId id_x;
    MbDropSnapshot before, a_snap, b_snap;
    MbDmBuf out, flags;
    const char *s;

    mb_dm_buf_init(&out);
    mb_dm_buf_init(&flags);
    memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
    memset(&sc_blk, 0, sizeof(sc_blk)); sc_blk.kind = MB_SCOPE_BLOCK;

    CHECK(mb_drop_enter_scope(ds, &sc_fn));

    /* Declare x WITHOUT needs_dynamic_flag; branch divergence promotes it */
    memset(&lx, 0, sizeof(lx));
    lx.name = "x"; lx.c_name = "x"; lx.c_type = "Guard";
    lx.glue_kind = MB_DROP_FN; lx.drop_fn = "drop_g";
    lx.initial_state = MB_LOCAL_LIVE;
    id_x = mb_drop_declare_local(ds, &lx, &out);
    CHECK(!mb_drop_local_has_flag(ds, id_x));

    before = mb_drop_snapshot(ds);
    CHECK(mb_drop_mark_moved(ds, id_x, NULL));
    a_snap = mb_drop_snapshot(ds);
    mb_drop_restore(ds, &before);
    b_snap = mb_drop_snapshot(ds);
    CHECK(mb_drop_merge(ds, &a_snap, &b_snap) == 1u);
    CHECK(mb_drop_local_has_flag(ds, id_x));
    CHECK(mb_drop_emit_flag_decls(ds, &flags));
    CHECK(str_contains(mb_dm_buf_cstr(&flags), "bool __drop_flag_0 = true;"));
    mb_drop_restore(ds, &before);
    mb_dm_buf_puts(&out, "if (cond) {\n");
    CHECK(mb_drop_mark_moved(ds, id_x, &out));
    mb_dm_buf_puts(&out, "}\n");
    CHECK(str_contains(mb_dm_buf_cstr(&out), "__drop_flag_0 = false;"));
    CHECK(mb_drop_merge(ds, &a_snap, &b_snap) == 1u);

    /* Value-producing block evaluates tail_expr BEFORE dropping block local */
    CHECK(mb_drop_enter_scope(ds, &sc_blk));
    memset(&la, 0, sizeof(la));
    la.name = "tmp"; la.c_name = "tmp"; la.glue_kind = MB_DROP_FN;
    la.drop_fn = "drop_g"; la.initial_state = MB_LOCAL_LIVE;
    CHECK(mb_drop_declare_local(ds, &la, &out) != MB_LOCAL_ID_NONE);
    CHECK(mb_drop_exit_scope_with_value(ds, &out, "res", "int64_t", "read_tmp(&tmp)"));

    s = mb_dm_buf_cstr(&out);
    CHECK(strstr(s, "int64_t __mb_blk_0 = (read_tmp(&tmp));") < strstr(s, "drop_g(&tmp);"));
    CHECK(strstr(s, "drop_g(&tmp);") < strstr(s, "res = __mb_blk_0;"));

    mb_drop_snapshot_free(&before);
    mb_drop_snapshot_free(&a_snap);
    mb_drop_snapshot_free(&b_snap);
    mb_dm_buf_free(&flags);
    mb_dm_buf_free(&out);
    mb_drop_scope_free(ds);
}

/* =========================================================================
 * END-TO-END C99 COMPILATION & EXECUTION VERIFICATION
 * ========================================================================= */

static void emit_e2e_match_enum_guard_fn(MbDmBuf *src) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    static const MbDmEnumVariantDesc evs[4] = {
        { "Zero", 0u, "Node__TAG_Zero" },
        { "Add",  1u, "Node__TAG_Add" },
        { "Sub",  2u, "Node__TAG_Sub" },
        { "Pair", 3u, "Node__TAG_Pair" }
    };
    static const MbDmEnumDesc edesc = { "Node", evs, 4u };
    MbDmScrutDesc sdesc;
    const MbDmPat *add_sub[1], *sub_sub[1], *or_alts[2];
    MbDmFieldPat pair_f1[2], pair_f2[2];
    MbDmMatchArm arms[6];
    MbMatchResult res;
    MbMatchEmitOpts opts;

    mb_match_register_enum(mc, &edesc);
    memset(&sdesc, 0, sizeof(sdesc));
    sdesc.kind = MB_DM_SCRUT_ENUM;
    sdesc.enum_desc = &edesc;

    /*
     * match n {
     *   Node::Add(x) | Node::Sub(x) if x > 100 => x * 10,
     *   Node::Add(x) => x + 1,
     *   Node::Sub(x) => x - 1,
     *   Node::Pair { a: 1, b } if b > 0 => b + 1000,
     *   Node::Pair { a, b } => a * 100 + b,
     *   Node::Zero => -1,
     * }
     */
    add_sub[0] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
    sub_sub[0] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
    or_alts[0] = mb_pat_variant_tuple(mc, "Node", "Add", 1u, 4u, "Node__TAG_Add", add_sub, 1u);
    or_alts[1] = mb_pat_variant_tuple(mc, "Node", "Sub", 2u, 4u, "Node__TAG_Sub", sub_sub, 1u);

    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_or(mc, or_alts, 2u);
    arms[0].guard_expr = "x > 100";
    arms[0].body_code = "x * 10";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_variant_tuple(mc, "Node", "Add", 1u, 4u, "Node__TAG_Add", add_sub, 1u);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "x + 1";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_variant_tuple(mc, "Node", "Sub", 2u, 4u, "Node__TAG_Sub", sub_sub, 1u);
    arms[2].guard_expr = NULL;
    arms[2].body_code = "x - 1";

    pair_f1[0].field_name = "a"; pair_f1[0].pat = mb_pat_int(mc, 1);
    pair_f1[1].field_name = "b"; pair_f1[1].pat = mb_pat_bind(mc, "b", "int64_t", MB_DM_BIND_VALUE, NULL);
    arms[3].arm_idx = 3u;
    arms[3].pat = mb_pat_variant_struct(mc, "Node", "Pair", 3u, 4u, "Node__TAG_Pair", pair_f1, 2u);
    arms[3].guard_expr = "b > 0";
    arms[3].body_code = "b + 1000";

    pair_f2[0].field_name = "a"; pair_f2[0].pat = mb_pat_bind(mc, "a", "int64_t", MB_DM_BIND_VALUE, NULL);
    pair_f2[1].field_name = "b"; pair_f2[1].pat = mb_pat_bind(mc, "b", "int64_t", MB_DM_BIND_VALUE, NULL);
    arms[4].arm_idx = 4u;
    arms[4].pat = mb_pat_variant_struct(mc, "Node", "Pair", 3u, 4u, "Node__TAG_Pair", pair_f2, 2u);
    arms[4].guard_expr = NULL;
    arms[4].body_code = "a * 100 + b";

    arms[5].arm_idx = 5u;
    arms[5].pat = mb_pat_variant_unit(mc, "Node", "Zero", 0u, 4u, "Node__TAG_Zero");
    arms[5].guard_expr = NULL;
    arms[5].body_code = "-1";

    res = mb_match_compile(mc, "n", &sdesc, arms, 6u);
    CHECK(res.is_exhaustive);
    CHECK(!res.has_error);

    mb_dm_buf_puts(src, "static int64_t eval_node(Node n) {\n");
    mb_dm_buf_puts(src, "    int64_t res = 0;\n");
    memset(&opts, 0, sizeof(opts));
    opts.base_indent = 1u;
    opts.match_id = 1u;
    opts.result_var = "res";
    opts.emit_unused_void_casts = true;
    CHECK(mb_match_emit_c99(&res, arms, 6u, &opts, src));
    mb_dm_buf_puts(src, "    return res;\n}\n\n");

    mb_match_compiler_free(mc);
}

static void emit_e2e_match_slice_fn(MbDmBuf *src) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    const MbDmPat *one_p[1];
    const MbDmPat *special_pre[1], *special_suf[1];
    const MbDmPat *gen_pre[1], *gen_suf[1];
    MbDmMatchArm arms[4];
    MbMatchResult res;
    MbMatchEmitOpts opts;

    /*
     * match s {
     *   [] => 0,
     *   [x] => *x * 2,  (testing ref binding!)
     *   [1, mid @ .., 9] if mid.len > 0 => 1000 + sum_slice(mid),
     *   [h, rest @ .., t] => h * 100 + t + (int64_t)rest.len,
     * }
     */
    one_p[0] = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_REF, NULL);
    special_pre[0] = mb_pat_int(mc, 1);
    special_suf[0] = mb_pat_int(mc, 9);
    gen_pre[0] = mb_pat_bind(mc, "h", "int64_t", MB_DM_BIND_VALUE, NULL);
    gen_suf[0] = mb_pat_bind(mc, "t", "int64_t", MB_DM_BIND_VALUE, NULL);

    arms[0].arm_idx = 0u;
    arms[0].pat = mb_pat_slice(mc, NULL, 0u, false, NULL, NULL, MB_DM_BIND_VALUE, NULL, 0u);
    arms[0].guard_expr = NULL;
    arms[0].body_code = "0";

    arms[1].arm_idx = 1u;
    arms[1].pat = mb_pat_slice(mc, one_p, 1u, false, NULL, NULL, MB_DM_BIND_VALUE, NULL, 0u);
    arms[1].guard_expr = NULL;
    arms[1].body_code = "(*x) * 2";

    arms[2].arm_idx = 2u;
    arms[2].pat = mb_pat_slice(mc, special_pre, 1u, true, "mid", "I64Slice", MB_DM_BIND_VALUE, special_suf, 1u);
    arms[2].guard_expr = "mid.len > 0u";
    arms[2].body_code = "1000 + sum_slice(mid)";

    arms[3].arm_idx = 3u;
    arms[3].pat = mb_pat_slice(mc, gen_pre, 1u, true, "rest", "I64Slice", MB_DM_BIND_VALUE, gen_suf, 1u);
    arms[3].guard_expr = NULL;
    arms[3].body_code = "h * 100 + t + (int64_t)rest.len";

    res = mb_match_compile(mc, "s", NULL, arms, 4u);
    CHECK(res.is_exhaustive);
    CHECK(!res.has_error);

    mb_dm_buf_puts(src, "static int64_t eval_slice(I64Slice s) {\n");
    mb_dm_buf_puts(src, "    int64_t res = 0;\n");
    memset(&opts, 0, sizeof(opts));
    opts.base_indent = 1u;
    opts.match_id = 2u;
    opts.result_var = "res";
    opts.emit_unused_void_casts = true;
    CHECK(mb_match_emit_c99(&res, arms, 4u, &opts, src));
    mb_dm_buf_puts(src, "    return res;\n}\n\n");

    mb_match_compiler_free(mc);
}

static void emit_e2e_match_char_str_fn(MbDmBuf *src) {
    MbMatchCompiler *mc = mb_match_compiler_new();
    MbDmMatchArm carms[4], sarms[4];
    MbMatchResult cres, sres;
    MbMatchEmitOpts opts;

    carms[0].arm_idx = 0u;
    carms[0].pat = mb_pat_range_char(mc, (uint32_t)'0', (uint32_t)'9', true);
    carms[0].guard_expr = NULL;
    carms[0].body_code = "1";

    carms[1].arm_idx = 1u;
    carms[1].pat = mb_pat_range_char(mc, (uint32_t)'a', (uint32_t)'z', true);
    carms[1].guard_expr = NULL;
    carms[1].body_code = "2";

    carms[2].arm_idx = 2u;
    carms[2].pat = mb_pat_char(mc, (uint32_t)'_');
    carms[2].guard_expr = NULL;
    carms[2].body_code = "3";

    carms[3].arm_idx = 3u;
    carms[3].pat = mb_pat_wildcard(mc);
    carms[3].guard_expr = NULL;
    carms[3].body_code = "0";

    cres = mb_match_compile(mc, "ch", NULL, carms, 4u);
    CHECK(cres.is_exhaustive);

    mb_dm_buf_puts(src, "static int64_t classify_char(uint32_t ch) {\n");
    mb_dm_buf_puts(src, "    int64_t res = 0;\n");
    memset(&opts, 0, sizeof(opts));
    opts.base_indent = 1u;
    opts.match_id = 3u;
    opts.result_var = "res";
    CHECK(mb_match_emit_c99(&cres, carms, 4u, &opts, src));
    mb_dm_buf_puts(src, "    return res;\n}\n\n");

    sarms[0].arm_idx = 0u; sarms[0].pat = mb_pat_str(mc, "match", 5u); sarms[0].guard_expr = NULL; sarms[0].body_code = "10";
    sarms[1].arm_idx = 1u; sarms[1].pat = mb_pat_str(mc, "drop", 4u); sarms[1].guard_expr = NULL; sarms[1].body_code = "20";
    sarms[2].arm_idx = 2u; sarms[2].pat = mb_pat_str(mc, "", 0u); sarms[2].guard_expr = NULL; sarms[2].body_code = "30";
    sarms[3].arm_idx = 3u; sarms[3].pat = mb_pat_wildcard(mc); sarms[3].guard_expr = NULL; sarms[3].body_code = "0";

    sres = mb_match_compile(mc, "s", NULL, sarms, 4u);
    CHECK(sres.is_exhaustive);

    mb_dm_buf_puts(src, "static int64_t classify_str(MbStr s) {\n");
    mb_dm_buf_puts(src, "    int64_t res = 0;\n");
    opts.match_id = 4u;
    CHECK(mb_match_emit_c99(&sres, sarms, 4u, &opts, src));
    mb_dm_buf_puts(src, "    return res;\n}\n\n");

    /* Struct destructuring + @-binding + ref mut binding */
    {
        MbDmFieldPat pf0[2], pf1[2];
        MbDmMatchArm parms[2];
        MbMatchResult pres;

        pf0[0].field_name = "x";
        pf0[0].pat = mb_pat_bind(mc, "vx", "int64_t", MB_DM_BIND_VALUE,
                                 mb_pat_range_i64(mc, 10, 20, true));
        pf0[1].field_name = "y";
        pf0[1].pat = mb_pat_bind(mc, "ry", "int64_t", MB_DM_BIND_REF_MUT, NULL);
        parms[0].arm_idx = 0u;
        parms[0].pat = mb_pat_bind(mc, "whole", "Pt", MB_DM_BIND_VALUE,
                                   mb_pat_struct(mc, "Pt", pf0, 2u, false));
        parms[0].guard_expr = NULL;
        parms[0].body_code = "(*ry += 5, whole.x + vx + *ry)";

        pf1[0].field_name = "x";
        pf1[0].pat = mb_pat_bind(mc, "x", "int64_t", MB_DM_BIND_VALUE, NULL);
        pf1[1].field_name = "y";
        pf1[1].pat = mb_pat_bind(mc, "y", "int64_t", MB_DM_BIND_VALUE, NULL);
        parms[1].arm_idx = 1u;
        parms[1].pat = mb_pat_struct(mc, "Pt", pf1, 2u, false);
        parms[1].guard_expr = NULL;
        parms[1].body_code = "x - y";

        pres = mb_match_compile(mc, "pt", NULL, parms, 2u);
        CHECK(pres.is_exhaustive);
        CHECK(!pres.has_error);

        mb_dm_buf_puts(src, "static int64_t eval_pt(Pt pt) {\n");
        mb_dm_buf_puts(src, "    int64_t res = 0;\n");
        opts.match_id = 5u;
        opts.emit_unused_void_casts = true;
        CHECK(mb_match_emit_c99(&pres, parms, 2u, &opts, src));
        mb_dm_buf_puts(src, "    return res;\n}\n\n");
    }

    mb_match_compiler_free(mc);
}

static void emit_e2e_drop_functions(MbDmBuf *src) {
    /* 1. Nested scopes + DropFn + DropWithAlloc + Copy elision + return eval order */
    {
        MbDropScope *ds = mb_drop_scope_new();
        MbDropScopeDesc sc_fn, sc_blk;
        MbDropLocalDesc la, lb, lc;
        memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
        memset(&sc_blk, 0, sizeof(sc_blk)); sc_blk.kind = MB_SCOPE_BLOCK;

        mb_dm_buf_puts(src, "static int64_t drop_return_test(void) {\n");
        mb_dm_buf_puts(src, "    int64_t arena = 77;\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_enter_scope(ds, &sc_fn));

        mb_dm_buf_puts(src, "    Guard a = { \"a\" };\n");
        memset(&la, 0, sizeof(la));
        la.name = "a"; la.c_name = "a"; la.c_type = "Guard";
        la.glue_kind = MB_DROP_FN; la.drop_fn = "drop_guard";
        la.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &la, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "    int64_t copy_v = 123;\n");
        memset(&lb, 0, sizeof(lb));
        lb.name = "copy_v"; lb.c_name = "copy_v"; lb.c_type = "int64_t";
        lb.glue_kind = MB_DROP_NONE; lb.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &lb, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "    {\n");
        mb_drop_set_indent(ds, 2u);
        CHECK(mb_drop_enter_scope(ds, &sc_blk));
        mb_dm_buf_puts(src, "        Guard c = { \"c\" };\n");
        memset(&lc, 0, sizeof(lc));
        lc.name = "c"; lc.c_name = "c"; lc.c_type = "Guard";
        lc.glue_kind = MB_DROP_WITH_ALLOC; lc.drop_fn = "drop_guard_alloc";
        lc.alloc_expr = "&arena"; lc.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &lc, src) != MB_LOCAL_ID_NONE);

        CHECK(mb_drop_emit_return(ds, "int64_t", "eval_ret(&a, &c, copy_v)", src));
        CHECK(mb_drop_exit_scope(ds, src));
        mb_dm_buf_puts(src, "    }\n}\n\n");
        mb_drop_scope_free(ds);
    }

    /* 2. Labeled 'outer loop with continue 'outer & break 'outer expr */
    {
        MbDropScope *ds = mb_drop_scope_new();
        MbDropScopeDesc sc_fn, sc_outer, sc_inner;
        MbDropLocalDesc l_fn, l_hdr, l_ob, l_ib;
        MbDropSnapshot snap;
        memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
        memset(&sc_outer, 0, sizeof(sc_outer));
        sc_outer.kind = MB_SCOPE_LOOP; sc_outer.label = "outer";
        sc_outer.break_label_c = "__brk_outer"; sc_outer.continue_label_c = "__cnt_outer";
        sc_outer.break_result_var = "res"; sc_outer.break_result_ty = "int64_t";
        memset(&sc_inner, 0, sizeof(sc_inner));
        sc_inner.kind = MB_SCOPE_LOOP; sc_inner.label = "inner";

        mb_dm_buf_puts(src, "static int64_t drop_loop_test(void) {\n");
        mb_dm_buf_puts(src, "    int64_t res = 0;\n");
        mb_dm_buf_puts(src, "    int64_t iter = 0;\n");
        mb_dm_buf_puts(src, "    Guard fn_g = { \"fn\" };\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_enter_scope(ds, &sc_fn));
        memset(&l_fn, 0, sizeof(l_fn));
        l_fn.name = "fn_g"; l_fn.c_name = "fn_g"; l_fn.glue_kind = MB_DROP_FN;
        l_fn.drop_fn = "drop_guard"; l_fn.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &l_fn, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "    Guard hdr_g = { \"hdr\" };\n");
        mb_dm_buf_puts(src, "    for (;;) {\n");
        mb_drop_set_indent(ds, 2u);
        CHECK(mb_drop_enter_scope(ds, &sc_outer));
        l_hdr = l_fn; l_hdr.name = "hdr_g"; l_hdr.c_name = "hdr_g"; l_hdr.lives_across_continue = true;
        CHECK(mb_drop_declare_local(ds, &l_hdr, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "        iter += 1;\n");
        mb_dm_buf_puts(src, "        Guard ob_g = { \"ob\" };\n");
        l_ob = l_fn; l_ob.name = "ob_g"; l_ob.c_name = "ob_g";
        CHECK(mb_drop_declare_local(ds, &l_ob, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "        for (;;) {\n");
        mb_drop_set_indent(ds, 3u);
        CHECK(mb_drop_enter_scope(ds, &sc_inner));
        mb_dm_buf_puts(src, "            Guard ib_g = { \"ib\" };\n");
        l_ib = l_fn; l_ib.name = "ib_g"; l_ib.c_name = "ib_g";
        CHECK(mb_drop_declare_local(ds, &l_ib, src) != MB_LOCAL_ID_NONE);

        snap = mb_drop_snapshot(ds);
        mb_dm_buf_puts(src, "            if (iter == 1) {\n");
        mb_drop_set_indent(ds, 4u);
        CHECK(mb_drop_emit_continue(ds, "outer", src));
        mb_dm_buf_puts(src, "            }\n");

        mb_drop_restore(ds, &snap);
        mb_dm_buf_puts(src, "            {\n");
        mb_drop_set_indent(ds, 4u);
        CHECK(mb_drop_emit_break(ds, "outer", "eval_brk(&ib_g, iter)", src));
        mb_dm_buf_puts(src, "            }\n");

        mb_drop_snapshot_free(&snap);
        CHECK(mb_drop_exit_scope(ds, src)); /* inner */
        mb_dm_buf_puts(src, "        }\n");
        mb_drop_set_indent(ds, 2u);
        CHECK(mb_drop_exit_scope(ds, src)); /* outer */
        mb_dm_buf_puts(src, "        __cnt_outer: (void)0;\n");
        mb_dm_buf_puts(src, "    }\n");
        mb_dm_buf_puts(src, "    __brk_outer: (void)0;\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_emit_return(ds, "int64_t", "res", src));
        CHECK(mb_drop_exit_scope(ds, src)); /* fn */
        mb_dm_buf_puts(src, "}\n\n");
        mb_drop_scope_free(ds);
    }

    /* 3. Conditional move (__drop_flag_N) + reassignment of Live / Moved / MaybeLive */
    {
        MbDropScope *ds = mb_drop_scope_new();
        MbDropScopeDesc sc_fn;
        MbDropLocalDesc lx, ly;
        MbLocalId id_x, id_y;
        MbDropSnapshot before, after_t, after_e;

        memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
        mb_dm_buf_puts(src, "static void drop_cond_reassign_test(bool cond) {\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_enter_scope(ds, &sc_fn));

        mb_dm_buf_puts(src, "    Guard x = { \"x1\" };\n");
        memset(&lx, 0, sizeof(lx));
        lx.name = "x"; lx.c_name = "x"; lx.c_type = "Guard";
        lx.glue_kind = MB_DROP_FN; lx.drop_fn = "drop_guard";
        lx.initial_state = MB_LOCAL_LIVE; lx.needs_dynamic_flag = true;
        id_x = mb_drop_declare_local(ds, &lx, src);

        mb_dm_buf_puts(src, "    Guard y = { \"y1\" };\n");
        memset(&ly, 0, sizeof(ly));
        ly.name = "y"; ly.c_name = "y"; ly.c_type = "Guard";
        ly.glue_kind = MB_DROP_FN; ly.drop_fn = "drop_guard";
        ly.initial_state = MB_LOCAL_LIVE; ly.needs_dynamic_flag = true;
        id_y = mb_drop_declare_local(ds, &ly, src);

        before = mb_drop_snapshot(ds);
        mb_dm_buf_puts(src, "    if (cond) {\n");
        mb_drop_set_indent(ds, 2u);
        mb_dm_buf_puts(src, "        consume_guard(x);\n");
        CHECK(mb_drop_mark_moved(ds, id_x, src));
        after_t = mb_drop_snapshot(ds);
        mb_dm_buf_puts(src, "    }\n");

        mb_drop_restore(ds, &before);
        after_e = mb_drop_snapshot(ds);
        CHECK(mb_drop_merge(ds, &after_t, &after_e) == 1u);
        CHECK(mb_drop_local_state(ds, id_x) == MB_LOCAL_MAYBE_LIVE);
        CHECK(mb_drop_local_state(ds, id_y) == MB_LOCAL_LIVE);

        mb_drop_set_indent(ds, 1u);
        /* Reassign MaybeLive x: drops x1 ONLY when !cond, then stores x2 */
        CHECK(mb_drop_emit_assign(ds, id_x, "make_guard(\"x2\")", src));
        /* Move y, then reassign Moved y: NEVER drops y1 before storing y2 */
        mb_dm_buf_puts(src, "    consume_guard(y);\n");
        CHECK(mb_drop_mark_moved(ds, id_y, src));
        CHECK(mb_drop_emit_assign(ds, id_y, "make_guard(\"y2\")", src));
        /* Normal scope exit drops y2, then x2 */
        CHECK(mb_drop_exit_scope(ds, src));
        mb_dm_buf_puts(src, "}\n\n");

        mb_drop_snapshot_free(&before);
        mb_drop_snapshot_free(&after_t);
        mb_drop_snapshot_free(&after_e);
        mb_drop_scope_free(ds);
    }

    /* 4. `?` early return on Result */
    {
        MbDropScope *ds = mb_drop_scope_new();
        MbDropScopeDesc sc_fn;
        MbDropLocalDesc la, lb;
        MbTrySpec tspec;

        memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
        mb_dm_buf_puts(src, "static ResI64 drop_try_test(bool fail) {\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_enter_scope(ds, &sc_fn));

        mb_dm_buf_puts(src, "    Guard a = { \"ta\" };\n");
        memset(&la, 0, sizeof(la));
        la.name = "a"; la.c_name = "a"; la.glue_kind = MB_DROP_FN;
        la.drop_fn = "drop_guard"; la.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &la, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "    Guard b = { \"tb\" };\n");
        lb = la; lb.name = "b"; lb.c_name = "b";
        CHECK(mb_drop_declare_local(ds, &lb, src) != MB_LOCAL_ID_NONE);

        memset(&tspec, 0, sizeof(tspec));
        tspec.kind = MB_TRY_RESULT;
        tspec.scrut_expr = "fallible_op(fail)";
        tspec.scrut_c_type = "ResI64";
        tspec.ok_tag_expr = "RES_OK";
        tspec.ok_payload_field = "val";
        tspec.err_payload_field = "err";
        tspec.ok_var = "v";
        tspec.ok_c_type = "int64_t";
        tspec.ret_c_type = "ResI64";
        tspec.ret_err_ctor_fn = "res_err";
        tspec.err_convert_fn = "wrap_err";
        CHECK(mb_drop_emit_try(ds, &tspec, src));

        CHECK(mb_drop_emit_return(ds, "ResI64", "res_ok(v + 5)", src));
        CHECK(mb_drop_exit_scope(ds, src));
        mb_dm_buf_puts(src, "}\n\n");
        mb_drop_scope_free(ds);
    }

    /* 5. `?` early return on Option + value-producing block exit */
    {
        MbDropScope *ds = mb_drop_scope_new();
        MbDropScopeDesc sc_fn, sc_blk;
        MbDropLocalDesc la, lb;
        MbTrySpec ospec;

        memset(&sc_fn, 0, sizeof(sc_fn)); sc_fn.kind = MB_SCOPE_FN;
        memset(&sc_blk, 0, sizeof(sc_blk)); sc_blk.kind = MB_SCOPE_BLOCK;
        mb_dm_buf_puts(src, "static OptI64 drop_try_opt_test(bool none) {\n");
        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_enter_scope(ds, &sc_fn));

        mb_dm_buf_puts(src, "    Guard oa = { \"oa\" };\n");
        memset(&la, 0, sizeof(la));
        la.name = "oa"; la.c_name = "oa"; la.glue_kind = MB_DROP_FN;
        la.drop_fn = "drop_guard"; la.initial_state = MB_LOCAL_LIVE;
        CHECK(mb_drop_declare_local(ds, &la, src) != MB_LOCAL_ID_NONE);

        mb_dm_buf_puts(src, "    int64_t bv = 0;\n");
        mb_dm_buf_puts(src, "    {\n");
        mb_drop_set_indent(ds, 2u);
        CHECK(mb_drop_enter_scope(ds, &sc_blk));
        mb_dm_buf_puts(src, "        Guard ob = { \"ob\" };\n");
        lb = la; lb.name = "ob"; lb.c_name = "ob";
        CHECK(mb_drop_declare_local(ds, &lb, src) != MB_LOCAL_ID_NONE);

        memset(&ospec, 0, sizeof(ospec));
        ospec.kind = MB_TRY_OPTION;
        ospec.scrut_expr = "maybe_op(none)";
        ospec.scrut_c_type = "OptI64";
        ospec.ok_tag_expr = "OPT_SOME";
        ospec.ok_payload_field = "val";
        ospec.ok_var = "u";
        ospec.ok_c_type = "int64_t";
        ospec.ret_c_type = "OptI64";
        ospec.ret_none_expr = "opt_none()";
        CHECK(mb_drop_emit_try(ds, &ospec, src));
        CHECK(mb_drop_exit_scope_with_value(ds, src, "bv", "int64_t", "eval_blk(&ob, u)"));
        mb_dm_buf_puts(src, "    }\n");

        mb_drop_set_indent(ds, 1u);
        CHECK(mb_drop_emit_return(ds, "OptI64", "opt_some(bv + 1)", src));
        CHECK(mb_drop_exit_scope(ds, src));
        mb_dm_buf_puts(src, "}\n\n");
        mb_drop_scope_free(ds);
    }
}

static void test_e2e_compile_and_run_generated_c99(void) {
    const char *c_path = "./mb_dm_e2e_test.c";
    const char *bin_path = "./mb_dm_e2e_bin";
    MbDmBuf src;
    FILE *fp;
    int rc;

    mb_dm_buf_init(&src);

    /* Prologue: types, trace buffer, helpers */
    mb_dm_buf_puts(&src,
        "#include <stdbool.h>\n"
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "#include <stdlib.h>\n"
        "#include <string.h>\n\n"
        "static char g_trace[4096];\n"
        "static size_t g_trace_len = 0u;\n"
        "static void trace_reset(void) { g_trace_len = 0u; g_trace[0] = '\\0'; }\n"
        "static void trace_add(const char *s) {\n"
        "    size_t n = strlen(s);\n"
        "    if (g_trace_len > 0u) { g_trace[g_trace_len++] = ','; }\n"
        "    memcpy(g_trace + g_trace_len, s, n);\n"
        "    g_trace_len += n;\n"
        "    g_trace[g_trace_len] = '\\0';\n"
        "}\n\n");

    mb_dm_buf_puts(&src,
        "typedef struct MbStr { const char *ptr; size_t len; } MbStr;\n"
        "typedef struct Pt { int64_t x; int64_t y; } Pt;\n"
        "typedef struct I64Slice { const int64_t *ptr; size_t len; } I64Slice;\n"
        "static int64_t sum_slice(I64Slice s) {\n"
        "    int64_t acc = 0; size_t i;\n"
        "    for (i = 0u; i < s.len; i += 1u) { acc += s.ptr[i]; }\n"
        "    return acc;\n"
        "}\n\n"
        "enum { Node__TAG_Zero = 0u, Node__TAG_Add = 1u, Node__TAG_Sub = 2u, Node__TAG_Pair = 3u };\n"
        "typedef struct Node {\n"
        "    uint32_t tag;\n"
        "    union {\n"
        "        struct { int64_t _0; } Add;\n"
        "        struct { int64_t _0; } Sub;\n"
        "        struct { int64_t a; int64_t b; } Pair;\n"
        "    } data;\n"
        "} Node;\n\n");

    mb_dm_buf_puts(&src,
        "typedef struct Guard { const char *name; } Guard;\n"
        "static Guard make_guard(const char *name) {\n"
        "    Guard g; g.name = name;\n"
        "    trace_add(\"mk:\"); g_trace_len -= 1u; /* concat */\n"
        "    {\n"
        "        size_t n = strlen(name);\n"
        "        g_trace[g_trace_len++] = ':';\n"
        "        memcpy(g_trace + g_trace_len, name, n);\n"
        "        g_trace_len += n; g_trace[g_trace_len] = '\\0';\n"
        "    }\n"
        "    return g;\n"
        "}\n"
        "static void drop_guard(Guard *g) {\n"
        "    char buf[64];\n"
        "    snprintf(buf, sizeof(buf), \"drop:%s\", g->name);\n"
        "    trace_add(buf);\n"
        "}\n"
        "static void drop_guard_alloc(Guard g, int64_t *arena) {\n"
        "    char buf[64];\n"
        "    snprintf(buf, sizeof(buf), \"drop:%s@%ld\", g.name, (long)*arena);\n"
        "    trace_add(buf);\n"
        "}\n"
        "static void consume_guard(Guard g) {\n"
        "    char buf[64];\n"
        "    snprintf(buf, sizeof(buf), \"move:%s\", g.name);\n"
        "    trace_add(buf);\n"
        "}\n"
        "static int64_t eval_ret(const Guard *a, const Guard *c, int64_t v) {\n"
        "    (void)a; (void)c; trace_add(\"eval:ret\"); return v;\n"
        "}\n"
        "static int64_t eval_brk(const Guard *ib, int64_t iter) {\n"
        "    (void)ib; trace_add(\"eval:brk\"); return iter * 10;\n"
        "}\n\n");

    mb_dm_buf_puts(&src,
        "enum { RES_OK = 0u, RES_ERR = 1u };\n"
        "typedef struct ResI64 { uint32_t tag; int64_t val; int64_t err; } ResI64;\n"
        "static ResI64 res_ok(int64_t v) { ResI64 r; r.tag = RES_OK; r.val = v; r.err = 0; return r; }\n"
        "static ResI64 res_err(int64_t e) { ResI64 r; r.tag = RES_ERR; r.val = 0; r.err = e; return r; }\n"
        "static int64_t wrap_err(int64_t e) { trace_add(\"wrap:err\"); return e + 100; }\n"
        "static ResI64 fallible_op(bool fail) {\n"
        "    trace_add(fail ? \"op:err\" : \"op:ok\");\n"
        "    return fail ? res_err(7) : res_ok(35);\n"
        "}\n"
        "enum { OPT_NONE = 0u, OPT_SOME = 1u };\n"
        "typedef struct OptI64 { uint32_t tag; int64_t val; } OptI64;\n"
        "static OptI64 opt_some(int64_t v) { OptI64 o; o.tag = OPT_SOME; o.val = v; return o; }\n"
        "static OptI64 opt_none(void) { OptI64 o; o.tag = OPT_NONE; o.val = 0; return o; }\n"
        "static OptI64 maybe_op(bool none) {\n"
        "    trace_add(none ? \"opt:none\" : \"opt:some\");\n"
        "    return none ? opt_none() : opt_some(50);\n"
        "}\n"
        "static int64_t eval_blk(const Guard *g, int64_t v) {\n"
        "    (void)g; trace_add(\"eval:blk\"); return v * 2;\n"
        "}\n\n");

    emit_e2e_match_enum_guard_fn(&src);
    emit_e2e_match_slice_fn(&src);
    emit_e2e_match_char_str_fn(&src);
    emit_e2e_drop_functions(&src);

    /* Generated main() checking every single runtime output and drop trace */
    mb_dm_buf_puts(&src,
        "#define ASSERT_EQ(a, b) do { if ((a) != (b)) { "
        "fprintf(stderr, \"E2E FAIL line %d: %ld != %ld\\n\", __LINE__, (long)(a), (long)(b)); "
        "return 1; } } while (0)\n"
        "#define ASSERT_TRACE(exp) do { if (strcmp(g_trace, (exp)) != 0) { "
        "fprintf(stderr, \"E2E TRACE FAIL line %d: got '%s' expected '%s'\\n\", __LINE__, g_trace, (exp)); "
        "return 1; } } while (0)\n\n"
        "int main(void) {\n"
        "    /* 1. Enum + Or-Pattern + Guard Fallthrough */\n"
        "    Node n0 = { Node__TAG_Zero, { { 0 } } };\n"
        "    Node n1 = { Node__TAG_Add,  { { 200 } } };\n"
        "    Node n2 = { Node__TAG_Add,  { { 50 } } };\n"
        "    Node n3 = { Node__TAG_Sub,  { { 150 } } };\n"
        "    Node n4 = { Node__TAG_Sub,  { { 10 } } };\n"
        "    Node n5 = { Node__TAG_Pair, { { 0 } } };\n"
        "    Node n6 = { Node__TAG_Pair, { { 0 } } };\n"
        "    n5.data.Pair.a = 1; n5.data.Pair.b = 5;\n"
        "    n6.data.Pair.a = 1; n6.data.Pair.b = -3;\n"
        "    ASSERT_EQ(eval_node(n0), -1);\n"
        "    ASSERT_EQ(eval_node(n1), 2000);\n"
        "    ASSERT_EQ(eval_node(n2), 51);\n"
        "    ASSERT_EQ(eval_node(n3), 1500);\n"
        "    ASSERT_EQ(eval_node(n4), 9);\n"
        "    ASSERT_EQ(eval_node(n5), 1005);\n"
        "    ASSERT_EQ(eval_node(n6), 97);\n\n");

    mb_dm_buf_puts(&src,
        "    /* 2. Slice Patterns + Subslice + Ref Binding + Guard Fallthrough */\n"
        "    static const int64_t a1[1] = { 21 };\n"
        "    static const int64_t a2[2] = { 1, 9 };\n"
        "    static const int64_t a4[4] = { 1, 10, 20, 9 };\n"
        "    static const int64_t a5[5] = { 3, 4, 5, 6, 7 };\n"
        "    I64Slice s0 = { NULL, 0u };\n"
        "    I64Slice s1 = { a1, 1u };\n"
        "    I64Slice s2 = { a2, 2u };\n"
        "    I64Slice s4 = { a4, 4u };\n"
        "    I64Slice s5 = { a5, 5u };\n"
        "    ASSERT_EQ(eval_slice(s0), 0);\n"
        "    ASSERT_EQ(eval_slice(s1), 42);\n"
        "    ASSERT_EQ(eval_slice(s2), 109);\n"
        "    ASSERT_EQ(eval_slice(s4), 1030);\n"
        "    ASSERT_EQ(eval_slice(s5), 310);\n\n");

    mb_dm_buf_puts(&src,
        "    /* 3. Char ranges, MbStr literals & Struct/@-bind/ref-mut */\n"
        "    ASSERT_EQ(classify_char((uint32_t)'5'), 1);\n"
        "    ASSERT_EQ(classify_char((uint32_t)'m'), 2);\n"
        "    ASSERT_EQ(classify_char((uint32_t)'_'), 3);\n"
        "    ASSERT_EQ(classify_char((uint32_t)'!'), 0);\n"
        "    { MbStr ms1 = { \"match\", 5u }; ASSERT_EQ(classify_str(ms1), 10); }\n"
        "    { MbStr ms2 = { \"drop\",  4u }; ASSERT_EQ(classify_str(ms2), 20); }\n"
        "    { MbStr ms3 = { \"\",      0u }; ASSERT_EQ(classify_str(ms3), 30); }\n"
        "    { MbStr ms4 = { \"other\", 5u }; ASSERT_EQ(classify_str(ms4), 0); }\n"
        "    { Pt p1 = { 15, 2 }; ASSERT_EQ(eval_pt(p1), 37); }\n"
        "    { Pt p2 = { 5, 2 };  ASSERT_EQ(eval_pt(p2), 3); }\n\n");

    mb_dm_buf_puts(&src,
        "    /* 4. Drop return eval order + DropWith<Alloc> */\n"
        "    trace_reset();\n"
        "    ASSERT_EQ(drop_return_test(), 123);\n"
        "    ASSERT_TRACE(\"eval:ret,drop:c@77,drop:a\");\n\n"
        "    /* 5. Labeled loop continue 'outer + break 'outer expr */\n"
        "    trace_reset();\n"
        "    ASSERT_EQ(drop_loop_test(), 20);\n"
        "    ASSERT_TRACE(\"drop:ib,drop:ob,eval:brk,drop:ib,drop:ob,drop:hdr,drop:fn\");\n\n"
        "    /* 6. Conditional move + drop flags + reassignment */\n"
        "    trace_reset();\n"
        "    drop_cond_reassign_test(true);\n"
        "    ASSERT_TRACE(\"move:x1,mk:x2,move:y1,mk:y2,drop:y2,drop:x2\");\n"
        "    trace_reset();\n"
        "    drop_cond_reassign_test(false);\n"
        "    ASSERT_TRACE(\"mk:x2,drop:x1,move:y1,mk:y2,drop:y2,drop:x2\");\n\n"
        "    /* 7. ? early return on Result & Option + block-tail eval order */\n"
        "    trace_reset();\n"
        "    { ResI64 r = drop_try_test(true); ASSERT_EQ(r.tag, RES_ERR); ASSERT_EQ(r.err, 107); }\n"
        "    ASSERT_TRACE(\"op:err,wrap:err,drop:tb,drop:ta\");\n"
        "    trace_reset();\n"
        "    { ResI64 r = drop_try_test(false); ASSERT_EQ(r.tag, RES_OK); ASSERT_EQ(r.val, 40); }\n"
        "    ASSERT_TRACE(\"op:ok,drop:tb,drop:ta\");\n"
        "    trace_reset();\n"
        "    { OptI64 o = drop_try_opt_test(true); ASSERT_EQ(o.tag, OPT_NONE); }\n"
        "    ASSERT_TRACE(\"opt:none,drop:ob,drop:oa\");\n"
        "    trace_reset();\n"
        "    { OptI64 o = drop_try_opt_test(false); ASSERT_EQ(o.tag, OPT_SOME); ASSERT_EQ(o.val, 101); }\n"
        "    ASSERT_TRACE(\"opt:some,eval:blk,drop:ob,drop:oa\");\n\n"
        "    return 0;\n"
        "}\n");

    CHECK(!src.oom);

    fp = fopen(c_path, "wb");
    CHECK(fp != NULL);
    CHECK(fwrite(mb_dm_buf_cstr(&src), 1u, src.len, fp) == src.len);
    CHECK(fclose(fp) == 0);

    rc = system("cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion "
                "./mb_dm_e2e_test.c -o ./mb_dm_e2e_bin");
    if (rc != 0) {
        fprintf(stderr, "E2E C99 compile failed (rc=%d). Generated source:\n%s\n",
                rc, mb_dm_buf_cstr(&src));
    }
    CHECK(rc == 0);

    rc = system(bin_path);
    CHECK(rc == 0);

    (void)remove(c_path);
    (void)remove(bin_path);
    mb_dm_buf_free(&src);
}

int main(void) {
    printf("Running mblaze drop_match test suite...\n");
    RUN_TEST(test_match_int_and_ranges);
    RUN_TEST(test_match_char_and_bool);
    RUN_TEST(test_match_string_literals);
    RUN_TEST(test_match_enum_variants_and_exhaustiveness);
    RUN_TEST(test_match_nested_or_patterns_and_bindings);
    RUN_TEST(test_match_guard_fallthrough_no_duplication);
    RUN_TEST(test_match_slice_patterns);
    RUN_TEST(test_drop_basic_reverse_order_and_copy_elision);
    RUN_TEST(test_drop_return_eval_order);
    RUN_TEST(test_drop_break_continue_labeled_loops);
    RUN_TEST(test_drop_conditional_move_flags_and_reassignment);
    RUN_TEST(test_drop_try_option_and_result);
    RUN_TEST(test_drop_block_value_and_deferred_flags);
    RUN_TEST(test_e2e_compile_and_run_generated_c99);
    printf("All %u/%u drop_match tests passed!\n",
           (unsigned)g_tests_passed, (unsigned)g_tests_run);
    return 0;
}
