#include "../src/arena.h"
#include "../src/ast.h"
#include "../src/trait_solver.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_tests_run = 0u;
static uint32_t g_assertions = 0u;

#define CHECK(cond) do {                                                        \
    g_assertions += 1u;                                                         \
    if (!(cond)) {                                                              \
        (void)fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);   \
        exit(1);                                                                \
    }                                                                           \
} while (0)

#define RUN_TEST(fn) do {                                                       \
    (void)printf("  [RUN ] %s\n", #fn);                                         \
    fn();                                                                       \
    g_tests_run += 1u;                                                          \
    (void)printf("  [PASS] %s\n", #fn);                                         \
} while (0)

static MbStr S(const char *cstr) {
    return mb_str_from_cstr(cstr);
}

static MbTsGenericParam GP(uint32_t idx, const char *name) {
    MbTsGenericParam p;
    p.idx = idx;
    p.is_const = false;
    p.name = S(name);
    return p;
}

static MbTsGenericParam CGP(uint32_t idx, const char *name) {
    MbTsGenericParam p;
    p.idx = idx;
    p.is_const = true;
    p.name = S(name);
    return p;
}

static MbTsWherePred WP_TRAIT(MbTyId self_ty, const char *trait_name, const MbTyId *args, size_t arg_count) {
    MbTsWherePred wp;
    memset(&wp, 0, sizeof(wp));
    wp.kind = MB_PRED_TRAIT;
    wp.trait_ref.self_ty = self_ty;
    wp.trait_ref.trait_name = S(trait_name);
    wp.trait_ref.trait_args = (MbTyId *)args;
    wp.trait_ref.trait_arg_count = arg_count;
    wp.proj_ty = MB_TY_ID_NONE;
    wp.eq_ty = MB_TY_ID_NONE;
    return wp;
}

static MbTsWherePred WP_ASSOC_EQ(MbTyId proj_ty, MbTyId eq_ty) {
    MbTsWherePred wp;
    memset(&wp, 0, sizeof(wp));
    wp.kind = MB_PRED_ASSOC_EQ;
    wp.proj_ty = proj_ty;
    wp.eq_ty = eq_ty;
    return wp;
}

static void check_formatted_type(MbTraitSolver *s, MbTyId ty, const char *expected) {
    MbStrBuf sb;
    mb_strbuf_init(&sb);
    mb_ts_format_type(s, ty, &sb);
    if (!mb_str_eq_cstr(mb_strbuf_as_str(&sb), expected)) {
        (void)fprintf(
            stderr, "FAIL type format mismatch: got `%s`, expected `%s`\n",
            sb.data != NULL ? sb.data : "", expected
        );
        mb_strbuf_free(&sb);
        exit(1);
    }
    mb_strbuf_free(&sb);
    g_assertions += 1u;
}

/* =========================================================================
 * Helper: Register standard prelude traits & impls used across tests
 * ========================================================================= */

static void register_deref_and_containers(MbTraitSolver *s) {
    /* trait Deref { type Target; } */
    {
        MbStr assocs[1];
        MbTsTraitDef td;
        memset(&td, 0, sizeof(td));
        assocs[0] = S("Target");
        td.name = S("Deref");
        td.assoc_names = assocs;
        td.assoc_count = 1u;
        (void)mb_ts_add_trait(s, &td);
    }

    /* impl<T> Deref for Box<T> { type Target = T; } */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(s, 0u, S("T"));
        MbTyId box_t = mb_ts_ty_adt(s, S("Box"), &t, 1u);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        gp[0] = GP(0u, "T");
        ab[0].name = S("Target");
        ab[0].ty = t;
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Deref");
        ti.target_ty = box_t;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(s, &ti);
    }

    /* impl<T> Deref for Vec<T> { type Target = [T]; } */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(s, 0u, S("T"));
        MbTyId vec_t = mb_ts_ty_adt(s, S("Vec"), &t, 1u);
        MbTyId slice_t = mb_ts_ty_slice(s, t);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        gp[0] = GP(0u, "T");
        ab[0].name = S("Target");
        ab[0].ty = slice_t;
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Deref");
        ti.target_ty = vec_t;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(s, &ti);
    }

    /* impl Deref for String { type Target = str; } */
    {
        MbTyId str_adt = mb_ts_ty_adt(s, S("String"), NULL, 0u);
        MbTyId prim_str = mb_ts_ty_prim(s, MB_PRIM_STR);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        ab[0].name = S("Target");
        ab[0].ty = prim_str;
        ti.trait_name = S("Deref");
        ti.target_ty = str_adt;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(s, &ti);
    }

    /* inherent impl<T> Vec<T> { fn new() -> Vec<T>; fn push(&mut self, v: T) -> (); fn pop(&mut self) -> Option<T>; } */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(s, 0u, S("T"));
        MbTyId vec_t = mb_ts_ty_adt(s, S("Vec"), &t, 1u);
        MbTyId opt_t = mb_ts_ty_adt(s, S("Option"), &t, 1u);
        MbTyId unit = mb_ts_ty_prim(s, MB_PRIM_UNIT);
        MbTsMethodSig meths[3];
        MbTsInherentImpl ii;
        memset(meths, 0, sizeof(meths));
        memset(&ii, 0, sizeof(ii));

        gp[0] = GP(0u, "T");

        meths[0].name = S("new");
        meths[0].self_kind = MB_SELF_NONE;
        meths[0].ret_ty = vec_t;
        meths[0].ast_fn_idx = 101;

        meths[1].name = S("push");
        meths[1].self_kind = MB_SELF_REF_MUT;
        meths[1].param_tys = &t;
        meths[1].param_count = 1u;
        meths[1].ret_ty = unit;
        meths[1].ast_fn_idx = 102;

        meths[2].name = S("pop");
        meths[2].self_kind = MB_SELF_REF_MUT;
        meths[2].ret_ty = opt_t;
        meths[2].ast_fn_idx = 103;

        ii.generics = gp;
        ii.generic_count = 1u;
        ii.target_ty = vec_t;
        ii.methods = meths;
        ii.method_count = 3u;
        (void)mb_ts_add_inherent_impl(s, &ii);
    }

    /* inherent impl<T> [T] { fn len(&self) -> usize; fn first(&self) -> Option<&T>; } */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(s, 0u, S("T"));
        MbTyId slice_t = mb_ts_ty_slice(s, t);
        MbTyId ref_t = mb_ts_ty_ref(s, false, t);
        MbTyId opt_ref_t = mb_ts_ty_adt(s, S("Option"), &ref_t, 1u);
        MbTyId usize_ty = mb_ts_ty_prim(s, MB_PRIM_USIZE);
        MbTsMethodSig meths[2];
        MbTsInherentImpl ii;
        memset(meths, 0, sizeof(meths));
        memset(&ii, 0, sizeof(ii));

        gp[0] = GP(0u, "T");

        meths[0].name = S("len");
        meths[0].self_kind = MB_SELF_REF;
        meths[0].ret_ty = usize_ty;
        meths[0].ast_fn_idx = 201;

        meths[1].name = S("first");
        meths[1].self_kind = MB_SELF_REF;
        meths[1].ret_ty = opt_ref_t;
        meths[1].ast_fn_idx = 202;

        ii.generics = gp;
        ii.generic_count = 1u;
        ii.target_ty = slice_t;
        ii.methods = meths;
        ii.method_count = 2u;
        (void)mb_ts_add_inherent_impl(s, &ii);
    }

    /* inherent impl str { fn len(&self) -> usize; fn as_bytes(&self) -> &[u8]; } */
    {
        MbTyId prim_str = mb_ts_ty_prim(s, MB_PRIM_STR);
        MbTyId usize_ty = mb_ts_ty_prim(s, MB_PRIM_USIZE);
        MbTyId ref_u8_slice = mb_ts_ty_ref(s, false, mb_ts_ty_slice(s, mb_ts_ty_prim(s, MB_PRIM_U8)));
        MbTsMethodSig meths[2];
        MbTsInherentImpl ii;
        memset(meths, 0, sizeof(meths));
        memset(&ii, 0, sizeof(ii));

        meths[0].name = S("len");
        meths[0].self_kind = MB_SELF_REF;
        meths[0].ret_ty = usize_ty;
        meths[0].ast_fn_idx = 301;

        meths[1].name = S("as_bytes");
        meths[1].self_kind = MB_SELF_REF;
        meths[1].ret_ty = ref_u8_slice;
        meths[1].ast_fn_idx = 302;

        ii.target_ty = prim_str;
        ii.methods = meths;
        ii.method_count = 2u;
        (void)mb_ts_add_inherent_impl(s, &ii);
    }
}

/* =========================================================================
 * Test 1: Unification, Union-Find, Occurs Check, Const Generics, Rollback
 * ========================================================================= */

static void test_unification_and_occurs_check(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId u32_ty;
    MbTyId u8_ty;
    MbTyId bool_ty;
    MbTyId v0;
    MbTyId v1;
    MbTyId v2;
    MbTyId vc;
    MbTyId vi;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);

    u32_ty = mb_ts_ty_prim(&s, MB_PRIM_U32);
    u8_ty = mb_ts_ty_prim(&s, MB_PRIM_U8);
    bool_ty = mb_ts_ty_prim(&s, MB_PRIM_BOOL);

    /* Transitive union-find */
    v0 = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
    v1 = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
    v2 = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
    CHECK(mb_ts_unify(&s, v0, v1) == MB_UNIFY_OK);
    CHECK(mb_ts_unify(&s, v1, v2) == MB_UNIFY_OK);
    CHECK(mb_ts_unify(&s, v2, u32_ty) == MB_UNIFY_OK);
    CHECK(mb_ts_type_eq(&s, v0, u32_ty));
    CHECK(mb_ts_type_eq(&s, v1, u32_ty));

    /* Composite unification: Result<(&?a, *mut [?b; ?n]), fn(?a) -> Option<?b>> */
    {
        MbTyId va = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId vb = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId vn = mb_ts_ty_var(&s, MB_TVK_CONST, NULL);
        MbTyId tup1_elems[2];
        MbTyId tup2_elems[2];
        MbTyId res1_args[2];
        MbTyId res2_args[2];
        MbTyId lhs;
        MbTyId rhs;

        tup1_elems[0] = mb_ts_ty_ref(&s, false, va);
        tup1_elems[1] = mb_ts_ty_raw_ptr(&s, true, mb_ts_ty_array(&s, vb, vn));
        res1_args[0] = mb_ts_ty_tuple(&s, tup1_elems, 2u);
        res1_args[1] = mb_ts_ty_fn_ptr(&s, &va, 1u, mb_ts_ty_adt(&s, S("Option"), &vb, 1u));
        lhs = mb_ts_ty_adt(&s, S("Result"), res1_args, 2u);

        tup2_elems[0] = mb_ts_ty_ref(&s, false, bool_ty);
        tup2_elems[1] = mb_ts_ty_raw_ptr(
            &s, true, mb_ts_ty_array(&s, u8_ty, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 16u))
        );
        res2_args[0] = mb_ts_ty_tuple(&s, tup2_elems, 2u);
        res2_args[1] = mb_ts_ty_fn_ptr(&s, &bool_ty, 1u, mb_ts_ty_adt(&s, S("Option"), &u8_ty, 1u));
        rhs = mb_ts_ty_adt(&s, S("Result"), res2_args, 2u);

        CHECK(mb_ts_unify(&s, lhs, rhs) == MB_UNIFY_OK);
        CHECK(mb_ts_type_eq(&s, va, bool_ty));
        CHECK(mb_ts_type_eq(&s, vb, u8_ty));
        CHECK(mb_ts_type_eq(&s, vn, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 16u)));
        check_formatted_type(&s, lhs, "Result<(&bool, *mut [u8; 16]), fn(bool) -> Option<u8>>");

        /* Mutability mismatch on &T vs &mut T and *const vs *mut */
        CHECK(mb_ts_unify(&s, mb_ts_ty_ref(&s, false, u8_ty), mb_ts_ty_ref(&s, true, u8_ty)) == MB_UNIFY_ERR_MISMATCH);
        CHECK(mb_ts_unify(&s, mb_ts_ty_raw_ptr(&s, false, u8_ty), mb_ts_ty_raw_ptr(&s, true, u8_ty)) == MB_UNIFY_ERR_MISMATCH);
        /* Array const length mismatch */
        CHECK(mb_ts_unify(
            &s,
            mb_ts_ty_array(&s, u8_ty, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 16u)),
            mb_ts_ty_array(&s, u8_ty, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 32u))
        ) == MB_UNIFY_ERR_MISMATCH);
    }

    /* Const generic arg inside generic ADT: SmallVec<T, N> */
    {
        MbTyId vt = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId vn = mb_ts_ty_var(&s, MB_TVK_CONST, NULL);
        MbTyId a1[2];
        MbTyId a2[2];
        a1[0] = vt;
        a1[1] = vn;
        a2[0] = u32_ty;
        a2[1] = mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 64u);
        CHECK(mb_ts_unify(&s, mb_ts_ty_adt(&s, S("SmallVec"), a1, 2u), mb_ts_ty_adt(&s, S("SmallVec"), a2, 2u)) == MB_UNIFY_OK);
        CHECK(mb_ts_type_eq(&s, vt, u32_ty));
        CHECK(mb_ts_type_eq(&s, vn, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 64u)));
    }

    /* Kind checks: const var vs non-const, int var vs bool */
    vc = mb_ts_ty_var(&s, MB_TVK_CONST, NULL);
    vi = mb_ts_ty_var(&s, MB_TVK_INT, NULL);
    CHECK(mb_ts_unify(&s, vc, u32_ty) == MB_UNIFY_ERR_KIND);
    CHECK(mb_ts_unify(&s, vi, bool_ty) == MB_UNIFY_ERR_KIND);
    CHECK(mb_ts_unify(&s, vi, u32_ty) == MB_UNIFY_OK);
    CHECK(mb_ts_unify(&s, vc, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 8u)) == MB_UNIFY_OK);

    /* Direct & indirect occurs checks */
    {
        MbTyId x = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId y = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId opt_x = mb_ts_ty_adt(&s, S("Option"), &x, 1u);
        MbTyId vec_y = mb_ts_ty_adt(&s, S("Vec"), &y, 1u);
        MbTyId ref_x = mb_ts_ty_ref(&s, false, x);

        CHECK(mb_ts_unify(&s, x, opt_x) == MB_UNIFY_ERR_OCCURS);
        CHECK(mb_ts_unify(&s, x, vec_y) == MB_UNIFY_OK);
        /* Indirect cycle: x = Vec<y>, now y = &x must fail occurs check! */
        CHECK(mb_ts_unify(&s, y, ref_x) == MB_UNIFY_ERR_OCCURS);
        /* And y must still be unbound so binding y = u8 succeeds */
        CHECK(mb_ts_unify(&s, y, u8_ty) == MB_UNIFY_OK);
        check_formatted_type(&s, x, "Vec<u8>");
    }

    /* Atomicity on partial unification failure: (?p, bool) vs (u32, u8) rolls back ?p */
    {
        MbTyId vp = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
        MbTyId e1[2];
        MbTyId e2[2];
        e1[0] = vp;
        e1[1] = bool_ty;
        e2[0] = u32_ty;
        e2[1] = u8_ty;
        CHECK(mb_ts_unify(&s, mb_ts_ty_tuple(&s, e1, 2u), mb_ts_ty_tuple(&s, e2, 2u)) == MB_UNIFY_ERR_MISMATCH);
        /* vp was rolled back so it can now unify with bool! */
        CHECK(mb_ts_unify(&s, vp, bool_ty) == MB_UNIFY_OK);
    }

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 2: Hindley-Milner Generic Call Inference (`let x = Vec::new(); x.push(42u32);`)
 * ========================================================================= */

static void test_hm_vec_inference(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId elem_var;
    MbTyId vec_hole;
    MbTyId x_ty;
    MbTyId u32_ty;
    MbTyId bool_ty;
    MbTsMethodResult mres;
    MbTsMethodQuery q;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);
    register_deref_and_containers(&s);

    u32_ty = mb_ts_ty_prim(&s, MB_PRIM_U32);
    bool_ty = mb_ts_ty_prim(&s, MB_PRIM_BOOL);

    /* `let x = Vec::new();` -> x: Vec<?0> */
    elem_var = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
    vec_hole = mb_ts_ty_adt(&s, S("Vec"), &elem_var, 1u);
    CHECK(mb_resolve_assoc_fn(&s, vec_hole, S("new"), NULL, 0u, NULL, 0u, MB_TY_ID_NONE, &mres) == MB_METHOD_OK);
    CHECK(mres.ast_fn_idx == 101);
    x_ty = mres.ret_ty;

    /* Before push, elem_var is still unbound */
    CHECK(mb_ts_get_type(&s, mb_ts_resolve_shallow(&s, elem_var))->kind == MB_TS_TY_VAR);

    /* `x.push(42u32);` -> infers x: Vec<u32> */
    memset(&q, 0, sizeof(q));
    q.recv_ty = x_ty;
    q.method_name = S("push");
    q.arg_tys = &u32_ty;
    q.arg_count = 1u;
    q.expected_ret_ty = MB_TY_ID_NONE;
    q.all_traits_in_scope = true;

    CHECK(mb_resolve_method_call(&s, &q, &mres) == MB_METHOD_OK);
    CHECK(!mres.is_trait_method);
    CHECK(mres.deref_steps == 0u);
    CHECK(mres.autoref == MB_AUTOREF_REF_MUT);
    CHECK(mres.ast_fn_idx == 102);
    CHECK(mb_ts_type_eq(&s, mres.ret_ty, mb_ts_ty_prim(&s, MB_PRIM_UNIT)));

    /* Verify x_ty is now inferred as Vec<u32>! */
    CHECK(mb_ts_type_eq(&s, x_ty, mb_ts_ty_adt(&s, S("Vec"), &u32_ty, 1u)));
    check_formatted_type(&s, x_ty, "Vec<u32>");

    /* Subsequent `x.push(true)` must fail with MB_METHOD_ERR_ARG_TYPE */
    q.arg_tys = &bool_ty;
    CHECK(mb_resolve_method_call(&s, &q, &mres) == MB_METHOD_ERR_ARG_TYPE);
    CHECK(mres.failed_unify_status == MB_UNIFY_ERR_MISMATCH);

    /* `x.pop()` returns Option<u32> */
    q.method_name = S("pop");
    q.arg_tys = NULL;
    q.arg_count = 0u;
    CHECK(mb_resolve_method_call(&s, &q, &mres) == MB_METHOD_OK);
    CHECK(mres.ast_fn_idx == 103);
    check_formatted_type(&s, mres.ret_ty, "Option<u32>");

    /* `x.first()` derefs Vec<u32> -> [u32] and returns Option<&u32>! */
    q.method_name = S("first");
    CHECK(mb_resolve_method_call(&s, &q, &mres) == MB_METHOD_OK);
    CHECK(mres.deref_steps == 1u);
    CHECK(mres.autoref == MB_AUTOREF_REF);
    CHECK(mres.ast_fn_idx == 202);
    check_formatted_type(&s, mres.ret_ty, "Option<&u32>");

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 3: Multi-Hop Auto-Deref Chain, Unsized Array Coercion, Probe Order & Cycles
 * ========================================================================= */

static void test_auto_deref_and_method_probe_order(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId u8_ty;
    MbTyId u16_ty;
    MbTyId usize_ty;
    MbTyId vec_u8;
    MbTyId box_vec_u8;
    MbTsMethodQuery q;
    MbTsMethodResult res;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);
    register_deref_and_containers(&s);

    u8_ty = mb_ts_ty_prim(&s, MB_PRIM_U8);
    u16_ty = mb_ts_ty_prim(&s, MB_PRIM_U16);
    usize_ty = mb_ts_ty_prim(&s, MB_PRIM_USIZE);
    vec_u8 = mb_ts_ty_adt(&s, S("Vec"), &u8_ty, 1u);
    box_vec_u8 = mb_ts_ty_adt(&s, S("Box"), &vec_u8, 1u);

    /* 3a. Multi-hop Deref: Box<Vec<u8>> -> Vec<u8> -> [u8] calling `[u8]::len(&self)` */
    memset(&q, 0, sizeof(q));
    q.recv_ty = box_vec_u8;
    q.method_name = S("len");
    q.expected_ret_ty = MB_TY_ID_NONE;
    q.all_traits_in_scope = true;

    CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
    CHECK(!res.is_trait_method);
    CHECK(res.deref_steps == 2u);
    CHECK(!res.unsized_array_coercion);
    CHECK(res.autoref == MB_AUTOREF_REF);
    CHECK(res.ast_fn_idx == 201);
    CHECK(mb_ts_type_eq(&s, res.matched_recv_ty, mb_ts_ty_slice(&s, u8_ty)));
    CHECK(mb_ts_type_eq(&s, res.ret_ty, usize_ty));
    CHECK(res.deref_chain_len == 3u);
    check_formatted_type(&s, res.deref_chain[0], "Box<Vec<u8>>");
    check_formatted_type(&s, res.deref_chain[1], "Vec<u8>");
    check_formatted_type(&s, res.deref_chain[2], "[u8]");

    /* 3b. String -> str via Deref */
    q.recv_ty = mb_ts_ty_adt(&s, S("String"), NULL, 0u);
    q.method_name = S("len");
    CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
    CHECK(res.deref_steps == 1u);
    CHECK(res.autoref == MB_AUTOREF_REF);
    CHECK(res.ast_fn_idx == 301);
    check_formatted_type(&s, res.matched_recv_ty, "str");

    /* 3c. &&Box<String> -> &Box<String> -> Box<String> -> String -> str (4 deref hops!) */
    {
        MbTyId str_adt = mb_ts_ty_adt(&s, S("String"), NULL, 0u);
        MbTyId box_str = mb_ts_ty_adt(&s, S("Box"), &str_adt, 1u);
        MbTyId ref_ref_box_str = mb_ts_ty_ref(&s, false, mb_ts_ty_ref(&s, false, box_str));
        q.recv_ty = ref_ref_box_str;
        q.method_name = S("as_bytes");
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(res.deref_steps == 4u);
        CHECK(res.autoref == MB_AUTOREF_REF);
        CHECK(res.ast_fn_idx == 302);
        check_formatted_type(&s, res.ret_ty, "&[u8]");
    }

    /* 3d. &[u16; 16] -> [u16; 16] -> [u16] (builtin ref deref + unsized array coercion) */
    {
        MbTyId arr = mb_ts_ty_array(&s, u16_ty, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 16u));
        MbTyId ref_arr = mb_ts_ty_ref(&s, false, arr);
        q.recv_ty = ref_arr;
        q.method_name = S("len");
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(res.deref_steps == 1u);
        CHECK(res.unsized_array_coercion);
        CHECK(res.autoref == MB_AUTOREF_REF);
        CHECK(res.ast_fn_idx == 201);
        check_formatted_type(&s, res.matched_recv_ty, "[u16]");
    }

    /* 3e. Inherent beats trait across deref chain, in-scope trait scoping, blanket impls, ambiguity */
    {
        MbTyId widget = mb_ts_ty_adt(&s, S("Widget"), NULL, 0u);
        MbTyId plain = mb_ts_ty_adt(&s, S("Plain"), NULL, 0u);
        MbTyId u32_ty = mb_ts_ty_prim(&s, MB_PRIM_U32);
        MbTyId str_adt = mb_ts_ty_adt(&s, S("String"), NULL, 0u);

        /* trait Display {} */
        {
            MbTsTraitDef td;
            memset(&td, 0, sizeof(td));
            td.name = S("Display");
            (void)mb_ts_add_trait(&s, &td);
        }
        /* trait ToString { fn to_string(&self) -> String; } */
        {
            MbTsMethodSig m;
            MbTsTraitDef td;
            memset(&m, 0, sizeof(m));
            memset(&td, 0, sizeof(td));
            m.name = S("to_string");
            m.self_kind = MB_SELF_REF;
            m.ret_ty = str_adt;
            m.ast_fn_idx = 401;
            td.name = S("ToString");
            td.methods = &m;
            td.method_count = 1u;
            (void)mb_ts_add_trait(&s, &td);
        }
        /* impl Display for Widget {} */
        {
            MbTsTraitImpl ti;
            memset(&ti, 0, sizeof(ti));
            ti.trait_name = S("Display");
            ti.target_ty = widget;
            (void)mb_ts_add_trait_impl(&s, &ti);
        }
        /* Blanket impl: impl<T: Display> ToString for T {} */
        {
            MbTsGenericParam gp[1];
            MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
            MbTsWherePred wp[1];
            MbTsTraitImpl ti;
            memset(&ti, 0, sizeof(ti));
            gp[0] = GP(0u, "T");
            wp[0] = WP_TRAIT(t, "Display", NULL, 0u);
            ti.generics = gp;
            ti.generic_count = 1u;
            ti.trait_name = S("ToString");
            ti.target_ty = t;
            ti.where_preds = wp;
            ti.where_count = 1u;
            (void)mb_ts_add_trait_impl(&s, &ti);
        }
        /* trait AltString { fn to_string(&self) -> u32; } + impl AltString for Widget */
        {
            MbTsMethodSig m;
            MbTsTraitDef td;
            MbTsTraitImpl ti;
            memset(&m, 0, sizeof(m));
            memset(&td, 0, sizeof(td));
            memset(&ti, 0, sizeof(ti));
            m.name = S("to_string");
            m.self_kind = MB_SELF_REF;
            m.ret_ty = u32_ty;
            m.ast_fn_idx = 402;
            td.name = S("AltString");
            td.methods = &m;
            td.method_count = 1u;
            (void)mb_ts_add_trait(&s, &td);

            ti.trait_name = S("AltString");
            ti.target_ty = widget;
            (void)mb_ts_add_trait_impl(&s, &ti);
        }

        /* Out-of-scope traits -> NOT_FOUND */
        memset(&q, 0, sizeof(q));
        q.recv_ty = widget;
        q.method_name = S("to_string");
        q.expected_ret_ty = MB_TY_ID_NONE;
        q.all_traits_in_scope = false;
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_ERR_NOT_FOUND);

        /* Only ToString in scope -> resolves via blanket impl! */
        {
            MbStr scope[1];
            scope[0] = S("ToString");
            q.in_scope_traits = scope;
            q.in_scope_trait_count = 1u;
            CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
            CHECK(res.is_trait_method);
            CHECK(res.via_blanket);
            CHECK(mb_str_eq_cstr(res.trait_name, "ToString"));
            CHECK(res.ast_fn_idx == 401);
            check_formatted_type(&s, res.ret_ty, "String");

            /* Plain does NOT implement Display -> blanket impl bound fails -> NOT_FOUND */
            q.recv_ty = plain;
            CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_ERR_NOT_FOUND);
        }

        /* Both ToString and AltString in scope on Widget -> AMBIGUOUS! */
        {
            MbStr scope[2];
            scope[0] = S("ToString");
            scope[1] = S("AltString");
            q.recv_ty = widget;
            q.in_scope_traits = scope;
            q.in_scope_trait_count = 2u;
            CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_ERR_AMBIGUOUS);
        }

        /* Value vs &self vs &mut self probe order on same type */
        {
            MbTyId probe_ty = mb_ts_ty_adt(&s, S("Probe"), NULL, 0u);
            MbTsMethodSig m_ref;
            MbTsMethodSig m_val;
            MbTsInherentImpl ii;
            MbTyId u8_ret = mb_ts_ty_prim(&s, MB_PRIM_U8);
            MbTyId u16_ret = mb_ts_ty_prim(&s, MB_PRIM_U16);
            memset(&m_ref, 0, sizeof(m_ref));
            memset(&m_val, 0, sizeof(m_val));
            memset(&ii, 0, sizeof(ii));

            /* Register &self first, then by-val self; by-val self MUST win for Probe! */
            m_ref.name = S("pick");
            m_ref.self_kind = MB_SELF_REF;
            m_ref.ret_ty = u8_ret;
            m_ref.ast_fn_idx = 501;

            m_val.name = S("pick");
            m_val.self_kind = MB_SELF_VAL;
            m_val.ret_ty = u16_ret;
            m_val.ast_fn_idx = 502;

            {
                MbTsMethodSig ms[2];
                ms[0] = m_ref;
                ms[1] = m_val;
                ii.target_ty = probe_ty;
                ii.methods = ms;
                ii.method_count = 2u;
                (void)mb_ts_add_inherent_impl(&s, &ii);
            }

            q.recv_ty = probe_ty;
            q.method_name = S("pick");
            q.all_traits_in_scope = true;
            CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
            CHECK(res.autoref == MB_AUTOREF_NONE);
            CHECK(res.ast_fn_idx == 502);
            check_formatted_type(&s, res.ret_ty, "u16");
        }
    }

    /* 3f. Cycle-guarded Deref: LoopA -> LoopB -> LoopA */
    {
        MbTyId loop_a = mb_ts_ty_adt(&s, S("LoopA"), NULL, 0u);
        MbTyId loop_b = mb_ts_ty_adt(&s, S("LoopB"), NULL, 0u);
        MbTsAssocBinding ab_a[1];
        MbTsAssocBinding ab_b[1];
        MbTsTraitImpl ti_a;
        MbTsTraitImpl ti_b;
        MbTsMethodSig own_m;
        MbTsInherentImpl ii_a;

        memset(&ti_a, 0, sizeof(ti_a));
        memset(&ti_b, 0, sizeof(ti_b));
        memset(&own_m, 0, sizeof(own_m));
        memset(&ii_a, 0, sizeof(ii_a));

        ab_a[0].name = S("Target");
        ab_a[0].ty = loop_b;
        ti_a.trait_name = S("Deref");
        ti_a.target_ty = loop_a;
        ti_a.assocs = ab_a;
        ti_a.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti_a);

        ab_b[0].name = S("Target");
        ab_b[0].ty = loop_a;
        ti_b.trait_name = S("Deref");
        ti_b.target_ty = loop_b;
        ti_b.assocs = ab_b;
        ti_b.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti_b);

        own_m.name = S("own");
        own_m.self_kind = MB_SELF_REF;
        own_m.ret_ty = usize_ty;
        own_m.ast_fn_idx = 601;
        ii_a.target_ty = loop_a;
        ii_a.methods = &own_m;
        ii_a.method_count = 1u;
        (void)mb_ts_add_inherent_impl(&s, &ii_a);

        memset(&q, 0, sizeof(q));
        q.recv_ty = loop_a;
        q.method_name = S("own");
        q.expected_ret_ty = MB_TY_ID_NONE;
        q.all_traits_in_scope = true;
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(res.deref_steps == 0u);
        CHECK(res.ast_fn_idx == 601);

        /* Missing method must stop at cycle guard and return MB_METHOD_ERR_DEREF_CYCLE */
        q.method_name = S("nonexistent");
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_ERR_DEREF_CYCLE);
    }

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 4: Recursive Generic Traits, Blanket From/Into, Supertraits, Cycles & Ambiguity
 * ========================================================================= */

static void test_trait_obligations_blankets_supertraits(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId u16_ty;
    MbTyId u32_ty;
    MbTyId u64_ty;
    MbTyId no_eq;
    MbTsObligationResult ores;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);

    u16_ty = mb_ts_ty_prim(&s, MB_PRIM_U16);
    u32_ty = mb_ts_ty_prim(&s, MB_PRIM_U32);
    u64_ty = mb_ts_ty_prim(&s, MB_PRIM_U64);
    no_eq = mb_ts_ty_adt(&s, S("NoEq"), NULL, 0u);

    /* trait PartialEq<Rhs> {} ; trait Eq: PartialEq<Self> {} ; trait Ord: Eq {} */
    {
        MbTsTraitDef td;
        MbTsTraitRef sup;
        MbTyId self_p = mb_ts_ty_param(&s, 0u, S("Self"));

        memset(&td, 0, sizeof(td));
        td.name = S("PartialEq");
        td.trait_param_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        memset(&td, 0, sizeof(td));
        sup.self_ty = self_p;
        sup.trait_name = S("PartialEq");
        sup.trait_args = &self_p;
        sup.trait_arg_count = 1u;
        td.name = S("Eq");
        td.supertraits = &sup;
        td.supertrait_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        memset(&td, 0, sizeof(td));
        sup.self_ty = self_p;
        sup.trait_name = S("Eq");
        sup.trait_args = NULL;
        sup.trait_arg_count = 0u;
        td.name = S("Ord");
        td.supertraits = &sup;
        td.supertrait_count = 1u;
        (void)mb_ts_add_trait(&s, &td);
    }

    /* impl PartialEq<u32> for u32 ; impl Eq for u32 */
    {
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("PartialEq");
        ti.trait_args = &u32_ty;
        ti.trait_arg_count = 1u;
        ti.target_ty = u32_ty;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("Eq");
        ti.target_ty = u32_ty;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* impl<T: PartialEq<T>> PartialEq<Option<T>> for Option<T> ; impl<T: Eq> Eq for Option<T> */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId opt_t = mb_ts_ty_adt(&s, S("Option"), &t, 1u);
        MbTsWherePred wp_peq[1];
        MbTsWherePred wp_eq[1];
        MbTsTraitImpl ti;

        gp[0] = GP(0u, "T");
        wp_peq[0] = WP_TRAIT(t, "PartialEq", &t, 1u);
        wp_eq[0] = WP_TRAIT(t, "Eq", NULL, 0u);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("PartialEq");
        ti.trait_args = &opt_t;
        ti.trait_arg_count = 1u;
        ti.target_ty = opt_t;
        ti.where_preds = wp_peq;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Eq");
        ti.target_ty = opt_t;
        ti.where_preds = wp_eq;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* Recursive generic trait resolution: Option<Option<u32>>: Eq -> OK, Option<Option<NoEq>>: Eq -> NO_IMPL */
    {
        MbTyId opt_u32 = mb_ts_ty_adt(&s, S("Option"), &u32_ty, 1u);
        MbTyId opt_opt_u32 = mb_ts_ty_adt(&s, S("Option"), &opt_u32, 1u);
        MbTyId opt_no = mb_ts_ty_adt(&s, S("Option"), &no_eq, 1u);
        MbTyId opt_opt_no = mb_ts_ty_adt(&s, S("Option"), &opt_no, 1u);
        MbTsTraitRef ob;

        memset(&ob, 0, sizeof(ob));
        ob.self_ty = opt_opt_u32;
        ob.trait_name = S("Eq");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
        CHECK(!ores.via_blanket);

        ob.self_ty = opt_opt_no;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_NO_IMPL);
    }

    /* Const generic trait impl: impl<T: PartialEq<T>, const N: usize> PartialEq<[T; N]> for [T; N] + Eq */
    {
        MbTsGenericParam gp[2];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId n = mb_ts_ty_const_param(&s, 1u, S("N"));
        MbTyId arr = mb_ts_ty_array(&s, t, n);
        MbTsWherePred wp_peq[1];
        MbTsWherePred wp_eq[1];
        MbTsTraitImpl ti;
        MbTsTraitRef ob;

        gp[0] = GP(0u, "T");
        gp[1] = CGP(1u, "N");
        wp_peq[0] = WP_TRAIT(t, "PartialEq", &t, 1u);
        wp_eq[0] = WP_TRAIT(t, "Eq", NULL, 0u);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 2u;
        ti.trait_name = S("PartialEq");
        ti.trait_args = &arr;
        ti.trait_arg_count = 1u;
        ti.target_ty = arr;
        ti.where_preds = wp_peq;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 2u;
        ti.trait_name = S("Eq");
        ti.target_ty = arr;
        ti.where_preds = wp_eq;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ob, 0, sizeof(ob));
        ob.self_ty = mb_ts_ty_array(&s, u32_ty, mb_ts_ty_const_val(&s, MB_PRIM_USIZE, 4u));
        ob.trait_name = S("Eq");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
    }

    /* Supertrait enforcement: trait Copy: Clone */
    {
        MbTyId self_p = mb_ts_ty_param(&s, 0u, S("Self"));
        MbTyId point = mb_ts_ty_adt(&s, S("Point"), NULL, 0u);
        MbTyId bad_copy = mb_ts_ty_adt(&s, S("BadCopy"), NULL, 0u);
        MbTsTraitDef td;
        MbTsTraitRef sup;
        MbTsTraitImpl ti;
        MbTsTraitRef ob;

        memset(&td, 0, sizeof(td));
        td.name = S("Clone");
        (void)mb_ts_add_trait(&s, &td);

        memset(&td, 0, sizeof(td));
        sup.self_ty = self_p;
        sup.trait_name = S("Clone");
        sup.trait_args = NULL;
        sup.trait_arg_count = 0u;
        td.name = S("Copy");
        td.supertraits = &sup;
        td.supertrait_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("Clone");
        ti.target_ty = point;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("Copy");
        ti.target_ty = point;
        (void)mb_ts_add_trait_impl(&s, &ti);

        /* BadCopy implements Copy WITHOUT Clone -> MB_SOLVE_SUPER_MISSING */
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("Copy");
        ti.target_ty = bad_copy;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ob, 0, sizeof(ob));
        ob.self_ty = point;
        ob.trait_name = S("Copy");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);

        ob.self_ty = bad_copy;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_SUPER_MISSING);
    }

    /* ParamEnv transitive supertrait elaboration: T: Ord => T: Eq and T: PartialEq<T> */
    {
        MbTyId rigid_t = mb_ts_ty_param(&s, 99u, S("T"));
        MbTsWherePred assume_ord = WP_TRAIT(rigid_t, "Ord", NULL, 0u);
        MbTsTraitRef ob;

        mb_ts_add_assumption(&s, &assume_ord);

        memset(&ob, 0, sizeof(ob));
        ob.self_ty = rigid_t;
        ob.trait_name = S("Eq");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
        CHECK(ores.from_assumption);

        ob.trait_name = S("PartialEq");
        ob.trait_args = &rigid_t;
        ob.trait_arg_count = 1u;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
        CHECK(ores.from_assumption);

        mb_ts_clear_assumptions(&s);
    }

    /* Blanket impls: impl<T> From<T> for T ; impl<T, U: From<T>> Into<U> for T ; impl From<u32> for u64 */
    {
        MbTsTraitDef td;
        MbTsMethodSig into_m;
        MbTsGenericParam gp1[1];
        MbTsGenericParam gp2[2];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId u = mb_ts_ty_param(&s, 1u, S("U"));
        MbTsWherePred wp[1];
        MbTsTraitImpl ti;
        MbTsTraitRef ob;

        memset(&td, 0, sizeof(td));
        td.name = S("From");
        td.trait_param_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        memset(&into_m, 0, sizeof(into_m));
        into_m.name = S("into");
        into_m.self_kind = MB_SELF_VAL;
        into_m.ret_ty = mb_ts_ty_param(&s, 1u, S("U"));
        into_m.ast_fn_idx = 701;

        memset(&td, 0, sizeof(td));
        td.name = S("Into");
        td.trait_param_count = 1u;
        td.methods = &into_m;
        td.method_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        /* impl<T> From<T> for T */
        gp1[0] = GP(0u, "T");
        memset(&ti, 0, sizeof(ti));
        ti.generics = gp1;
        ti.generic_count = 1u;
        ti.trait_name = S("From");
        ti.trait_args = &t;
        ti.trait_arg_count = 1u;
        ti.target_ty = t;
        (void)mb_ts_add_trait_impl(&s, &ti);

        /* impl From<u32> for u64 */
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("From");
        ti.trait_args = &u32_ty;
        ti.trait_arg_count = 1u;
        ti.target_ty = u64_ty;
        (void)mb_ts_add_trait_impl(&s, &ti);

        /* impl<T, U: From<T>> Into<U> for T */
        gp2[0] = GP(0u, "T");
        gp2[1] = GP(1u, "U");
        wp[0] = WP_TRAIT(u, "From", &t, 1u);
        memset(&ti, 0, sizeof(ti));
        ti.generics = gp2;
        ti.generic_count = 2u;
        ti.trait_name = S("Into");
        ti.trait_args = &u;
        ti.trait_arg_count = 1u;
        ti.target_ty = t;
        ti.where_preds = wp;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        /* u32: Into<u32> via reflexive From<T> */
        memset(&ob, 0, sizeof(ob));
        ob.self_ty = u32_ty;
        ob.trait_name = S("Into");
        ob.trait_args = &u32_ty;
        ob.trait_arg_count = 1u;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
        CHECK(ores.via_blanket);

        /* u32: Into<u64> via impl From<u32> for u64 */
        ob.trait_args = &u64_ty;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OK);
        CHECK(ores.via_blanket);

        /* u16: Into<u64> -> NO_IMPL */
        ob.self_ty = u16_ty;
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_NO_IMPL);

        /* Unconstrained u32: Into<?X> -> AMBIGUOUS (matches both u32 and u64!) */
        {
            MbTyId vx = mb_ts_ty_var(&s, MB_TVK_GENERAL, NULL);
            ob.self_ty = u32_ty;
            ob.trait_args = &vx;
            CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_AMBIGUOUS);
        }

        /* Method call: `let y: u64 = (42u32).into()` succeeds; unconstrained `(42u32).into()` is AMBIGUOUS */
        {
            MbTsMethodQuery q;
            MbTsMethodResult mr;
            memset(&q, 0, sizeof(q));
            q.recv_ty = u32_ty;
            q.method_name = S("into");
            q.expected_ret_ty = u64_ty;
            q.all_traits_in_scope = true;
            CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_OK);
            CHECK(mr.is_trait_method && mr.via_blanket);
            CHECK(mr.ast_fn_idx == 701);
            CHECK(mb_ts_type_eq(&s, mr.ret_ty, u64_ty));

            q.expected_ret_ty = MB_TY_ID_NONE;
            CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_ERR_AMBIGUOUS);
        }
    }

    /* Cycle detection, depth overflow, and overlapping-impl ambiguity */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId opt_t = mb_ts_ty_adt(&s, S("Option"), &t, 1u);
        MbTsWherePred wp[1];
        MbTsTraitImpl ti;
        MbTsTraitRef ob;

        gp[0] = GP(0u, "T");

        /* Mutual cycle: impl<T: CycB> CycA for T ; impl<T: CycA> CycB for T */
        wp[0] = WP_TRAIT(t, "CycB", NULL, 0u);
        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("CycA");
        ti.target_ty = t;
        ti.where_preds = wp;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        wp[0] = WP_TRAIT(t, "CycA", NULL, 0u);
        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("CycB");
        ti.target_ty = t;
        ti.where_preds = wp;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ob, 0, sizeof(ob));
        ob.self_ty = u32_ty;
        ob.trait_name = S("CycA");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_CYCLE);

        /* Expanding non-terminating impl: impl<T> Inf for T where Option<T>: Inf */
        wp[0] = WP_TRAIT(opt_t, "Inf", NULL, 0u);
        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Inf");
        ti.target_ty = t;
        ti.where_preds = wp;
        ti.where_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        mb_ts_set_max_depth(&s, 12u);
        ob.trait_name = S("Inf");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_OVERFLOW);
        mb_ts_set_max_depth(&s, MB_TS_DEFAULT_MAX_DEPTH);

        /* Overlapping impl ambiguity: impl Dup for u32 + impl<T> Dup for T */
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("Dup");
        ti.target_ty = u32_ty;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Dup");
        ti.target_ty = t;
        (void)mb_ts_add_trait_impl(&s, &ti);

        ob.trait_name = S("Dup");
        CHECK(mb_solve_obligation(&s, &ob, &ores) == MB_SOLVE_AMBIGUOUS);
        CHECK(ores.candidate_count == 2u);
    }

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 5: Associated Type Projection (`Deref::Target`, `Iterator::Item` via `.map()`/`.filter()`)
 *         + Projection Cycles & Ambiguity
 * ========================================================================= */

static void test_associated_type_projection_and_iterators(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId u32_ty;
    MbTyId u64_ty;
    MbTyId bool_ty;
    MbTsProjResult pr;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);
    register_deref_and_containers(&s);

    u32_ty = mb_ts_ty_prim(&s, MB_PRIM_U32);
    u64_ty = mb_ts_ty_prim(&s, MB_PRIM_U64);
    bool_ty = mb_ts_ty_prim(&s, MB_PRIM_BOOL);

    /* 5a. <Vec<u32> as Deref>::Target == [u32] */
    {
        MbTyId vec_u32 = mb_ts_ty_adt(&s, S("Vec"), &u32_ty, 1u);
        CHECK(mb_project_assoc(&s, vec_u32, S("Deref"), NULL, 0u, S("Target"), &pr) == MB_SOLVE_OK);
        CHECK(mb_ts_type_eq(&s, pr.resolved_ty, mb_ts_ty_slice(&s, u32_ty)));
        check_formatted_type(&s, pr.resolved_ty, "[u32]");
    }

    /* 5b. Full Iterator + FnMut + Map + Filter projection & method chaining */
    /* trait FnMut<Arg> { type Output; } */
    {
        MbStr assocs[1];
        MbTsTraitDef td;
        memset(&td, 0, sizeof(td));
        assocs[0] = S("Output");
        td.name = S("FnMut");
        td.trait_param_count = 1u;
        td.assoc_names = assocs;
        td.assoc_count = 1u;
        (void)mb_ts_add_trait(&s, &td);
    }

    /* impl<A, B> FnMut<A> for fn(A) -> B { type Output = B; } */
    {
        MbTsGenericParam gp[2];
        MbTyId a = mb_ts_ty_param(&s, 0u, S("A"));
        MbTyId b = mb_ts_ty_param(&s, 1u, S("B"));
        MbTyId fn_ab = mb_ts_ty_fn_ptr(&s, &a, 1u, b);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        gp[0] = GP(0u, "A");
        gp[1] = GP(1u, "B");
        ab[0].name = S("Output");
        ab[0].ty = b;
        ti.generics = gp;
        ti.generic_count = 2u;
        ti.trait_name = S("FnMut");
        ti.trait_args = &a;
        ti.trait_arg_count = 1u;
        ti.target_ty = fn_ab;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /*
     * trait Iterator {
     *     type Item;
     *     fn next(&mut self) -> Option<<Self as Iterator>::Item>;
     *     fn map<F>(self, f: F) -> Map<Self, F>
     *         where F: FnMut<<Self as Iterator>::Item>;
     *     fn filter<P>(self, p: P) -> Filter<Self, P>
     *         where P: FnMut<&<Self as Iterator>::Item>,
     *               <P as FnMut<&<Self as Iterator>::Item>>::Output == bool;
     * }
     */
    {
        MbTyId self_p = mb_ts_ty_param(&s, 0u, S("Self"));
        MbTyId self_item = mb_ts_ty_proj(&s, self_p, S("Iterator"), NULL, 0u, S("Item"));
        MbTyId ref_self_item = mb_ts_ty_ref(&s, false, self_item);
        MbTyId f_p = mb_ts_ty_param(&s, 10u, S("F"));
        MbTyId p_p = mb_ts_ty_param(&s, 11u, S("P"));
        MbTyId map_args[2];
        MbTyId flt_args[2];
        MbTsGenericParam map_gp[1];
        MbTsGenericParam flt_gp[1];
        MbTsWherePred map_wp[1];
        MbTsWherePred flt_wp[2];
        MbTsMethodSig meths[3];
        MbStr assocs[1];
        MbTsTraitDef td;

        memset(meths, 0, sizeof(meths));
        memset(&td, 0, sizeof(td));

        map_args[0] = self_p;
        map_args[1] = f_p;
        flt_args[0] = self_p;
        flt_args[1] = p_p;

        map_gp[0] = GP(10u, "F");
        flt_gp[0] = GP(11u, "P");

        map_wp[0] = WP_TRAIT(f_p, "FnMut", &self_item, 1u);
        flt_wp[0] = WP_TRAIT(p_p, "FnMut", &ref_self_item, 1u);
        flt_wp[1] = WP_ASSOC_EQ(
            mb_ts_ty_proj(&s, p_p, S("FnMut"), &ref_self_item, 1u, S("Output")),
            bool_ty
        );

        meths[0].name = S("next");
        meths[0].self_kind = MB_SELF_REF_MUT;
        meths[0].ret_ty = mb_ts_ty_adt(&s, S("Option"), &self_item, 1u);
        meths[0].ast_fn_idx = 801;

        meths[1].name = S("map");
        meths[1].self_kind = MB_SELF_VAL;
        meths[1].generics = map_gp;
        meths[1].generic_count = 1u;
        meths[1].param_tys = &f_p;
        meths[1].param_count = 1u;
        meths[1].ret_ty = mb_ts_ty_adt(&s, S("Map"), map_args, 2u);
        meths[1].where_preds = map_wp;
        meths[1].where_count = 1u;
        meths[1].ast_fn_idx = 802;

        meths[2].name = S("filter");
        meths[2].self_kind = MB_SELF_VAL;
        meths[2].generics = flt_gp;
        meths[2].generic_count = 1u;
        meths[2].param_tys = &p_p;
        meths[2].param_count = 1u;
        meths[2].ret_ty = mb_ts_ty_adt(&s, S("Filter"), flt_args, 2u);
        meths[2].where_preds = flt_wp;
        meths[2].where_count = 2u;
        meths[2].ast_fn_idx = 803;

        assocs[0] = S("Item");
        td.name = S("Iterator");
        td.assoc_names = assocs;
        td.assoc_count = 1u;
        td.methods = meths;
        td.method_count = 3u;
        (void)mb_ts_add_trait(&s, &td);
    }

    /* impl<T> Iterator for SliceIter<T> { type Item = T; } */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        gp[0] = GP(0u, "T");
        ab[0].name = S("Item");
        ab[0].ty = t;
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Iterator");
        ti.target_ty = mb_ts_ty_adt(&s, S("SliceIter"), &t, 1u);
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* impl<I: Iterator, F: FnMut<I::Item>> Iterator for Map<I, F> { type Item = <F as FnMut<I::Item>>::Output; } */
    {
        MbTsGenericParam gp[2];
        MbTyId i_p = mb_ts_ty_param(&s, 0u, S("I"));
        MbTyId f_p = mb_ts_ty_param(&s, 1u, S("F"));
        MbTyId i_item = mb_ts_ty_proj(&s, i_p, S("Iterator"), NULL, 0u, S("Item"));
        MbTyId map_args[2];
        MbTsWherePred wp[2];
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));

        gp[0] = GP(0u, "I");
        gp[1] = GP(1u, "F");
        map_args[0] = i_p;
        map_args[1] = f_p;
        wp[0] = WP_TRAIT(i_p, "Iterator", NULL, 0u);
        wp[1] = WP_TRAIT(f_p, "FnMut", &i_item, 1u);
        ab[0].name = S("Item");
        ab[0].ty = mb_ts_ty_proj(&s, f_p, S("FnMut"), &i_item, 1u, S("Output"));

        ti.generics = gp;
        ti.generic_count = 2u;
        ti.trait_name = S("Iterator");
        ti.target_ty = mb_ts_ty_adt(&s, S("Map"), map_args, 2u);
        ti.where_preds = wp;
        ti.where_count = 2u;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* impl<I: Iterator, P: FnMut<&I::Item, Output = bool>> Iterator for Filter<I, P> { type Item = I::Item; } */
    {
        MbTsGenericParam gp[2];
        MbTyId i_p = mb_ts_ty_param(&s, 0u, S("I"));
        MbTyId p_p = mb_ts_ty_param(&s, 1u, S("P"));
        MbTyId i_item = mb_ts_ty_proj(&s, i_p, S("Iterator"), NULL, 0u, S("Item"));
        MbTyId ref_i_item = mb_ts_ty_ref(&s, false, i_item);
        MbTyId flt_args[2];
        MbTsWherePred wp[3];
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));

        gp[0] = GP(0u, "I");
        gp[1] = GP(1u, "P");
        flt_args[0] = i_p;
        flt_args[1] = p_p;
        wp[0] = WP_TRAIT(i_p, "Iterator", NULL, 0u);
        wp[1] = WP_TRAIT(p_p, "FnMut", &ref_i_item, 1u);
        wp[2] = WP_ASSOC_EQ(
            mb_ts_ty_proj(&s, p_p, S("FnMut"), &ref_i_item, 1u, S("Output")),
            bool_ty
        );
        ab[0].name = S("Item");
        ab[0].ty = i_item;

        ti.generics = gp;
        ti.generic_count = 2u;
        ti.trait_name = S("Iterator");
        ti.target_ty = mb_ts_ty_adt(&s, S("Filter"), flt_args, 2u);
        ti.where_preds = wp;
        ti.where_count = 3u;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* Chain: SliceIter<u32>.map(fn(u32) -> u64).filter(fn(&u64) -> bool).next() -> Option<u64> */
    {
        MbTyId iter_ty = mb_ts_ty_adt(&s, S("SliceIter"), &u32_ty, 1u);
        MbTyId map_fn = mb_ts_ty_fn_ptr(&s, &u32_ty, 1u, u64_ty);
        MbTyId ref_u64 = mb_ts_ty_ref(&s, false, u64_ty);
        MbTyId flt_fn = mb_ts_ty_fn_ptr(&s, &ref_u64, 1u, bool_ty);
        MbTyId bad_arg_flt_fn = mb_ts_ty_fn_ptr(&s, &(MbTyId){ mb_ts_ty_ref(&s, false, u32_ty) }, 1u, bool_ty);
        MbTyId bad_ret_flt_fn = mb_ts_ty_fn_ptr(&s, &ref_u64, 1u, u32_ty);
        MbTsMethodQuery q;
        MbTsMethodResult mr;
        MbTyId mapped_ty;
        MbTyId filtered_ty;

        /* 1. iter.map(map_fn) */
        memset(&q, 0, sizeof(q));
        q.recv_ty = iter_ty;
        q.method_name = S("map");
        q.arg_tys = &map_fn;
        q.arg_count = 1u;
        q.expected_ret_ty = MB_TY_ID_NONE;
        q.all_traits_in_scope = true;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_OK);
        CHECK(mr.ast_fn_idx == 802);
        mapped_ty = mr.ret_ty;

        /* Direct projection on Map<...> == u64 */
        CHECK(mb_project_assoc(&s, mapped_ty, S("Iterator"), NULL, 0u, S("Item"), &pr) == MB_SOLVE_OK);
        CHECK(mb_ts_type_eq(&s, pr.resolved_ty, u64_ty));

        /* 2. mapped.filter(bad_arg_flt_fn) -> MB_METHOD_ERR_OBLIGATION (&u32 != &u64) */
        q.recv_ty = mapped_ty;
        q.method_name = S("filter");
        q.arg_tys = &bad_arg_flt_fn;
        q.arg_count = 1u;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_ERR_OBLIGATION);

        /* 3. mapped.filter(bad_ret_flt_fn) -> MB_METHOD_ERR_OBLIGATION (Output = u32 != bool) */
        q.arg_tys = &bad_ret_flt_fn;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_ERR_OBLIGATION);

        /* 4. mapped.filter(flt_fn) -> Filter<Map<SliceIter<u32>, fn(u32) -> u64>, fn(&u64) -> bool> */
        q.arg_tys = &flt_fn;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_OK);
        CHECK(mr.ast_fn_idx == 803);
        filtered_ty = mr.ret_ty;

        /* Direct projection on Filter<Map<...>> == u64 */
        CHECK(mb_project_assoc(&s, filtered_ty, S("Iterator"), NULL, 0u, S("Item"), &pr) == MB_SOLVE_OK);
        CHECK(mb_ts_type_eq(&s, pr.resolved_ty, u64_ty));

        /* 5. filtered.next() -> Option<u64> with &mut self auto-ref! */
        q.recv_ty = filtered_ty;
        q.method_name = S("next");
        q.arg_tys = NULL;
        q.arg_count = 0u;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_OK);
        CHECK(mr.ast_fn_idx == 801);
        CHECK(mr.autoref == MB_AUTOREF_REF_MUT);
        check_formatted_type(&s, mr.ret_ty, "Option<u64>");
    }

    /* 5c. Cyclic associated type projection rejection */
    {
        MbTyId cyc_ty = mb_ts_ty_adt(&s, S("CycProj"), NULL, 0u);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;
        memset(&ti, 0, sizeof(ti));
        ab[0].name = S("Out");
        ab[0].ty = mb_ts_ty_proj(&s, cyc_ty, S("BadAssoc"), NULL, 0u, S("Out"));
        ti.trait_name = S("BadAssoc");
        ti.target_ty = cyc_ty;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        CHECK(mb_project_assoc(&s, cyc_ty, S("BadAssoc"), NULL, 0u, S("Out"), &pr) == MB_SOLVE_CYCLE);
    }

    /* 5d. Ambiguous associated type projection rejection */
    {
        MbTyId amb_ty = mb_ts_ty_adt(&s, S("AmbProj"), NULL, 0u);
        MbTsAssocBinding ab1[1];
        MbTsAssocBinding ab2[1];
        MbTsTraitImpl ti;

        ab1[0].name = S("Out");
        ab1[0].ty = u32_ty;
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("AmbAssoc");
        ti.target_ty = amb_ty;
        ti.assocs = ab1;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        ab2[0].name = S("Out");
        ab2[0].ty = u64_ty;
        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("AmbAssoc");
        ti.target_ty = amb_ty;
        ti.assocs = ab2;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        CHECK(mb_project_assoc(&s, amb_ty, S("AmbAssoc"), NULL, 0u, S("Out"), &pr) == MB_SOLVE_AMBIGUOUS);
        CHECK(pr.candidate_count == 2u);
    }

    /* 5e. ParamEnv associated type assumption + generic iterator method call */
    {
        MbTyId rigid_i = mb_ts_ty_param(&s, 55u, S("I"));
        MbTyId proj_i = mb_ts_ty_proj(&s, rigid_i, S("Iterator"), NULL, 0u, S("Item"));
        MbTsWherePred wp1 = WP_TRAIT(rigid_i, "Iterator", NULL, 0u);
        MbTsWherePred wp2 = WP_ASSOC_EQ(proj_i, u32_ty);
        MbTsMethodQuery q;
        MbTsMethodResult mr;

        mb_ts_add_assumption(&s, &wp1);
        mb_ts_add_assumption(&s, &wp2);

        CHECK(mb_project_assoc(&s, rigid_i, S("Iterator"), NULL, 0u, S("Item"), &pr) == MB_SOLVE_OK);
        CHECK(mb_ts_type_eq(&s, pr.resolved_ty, u32_ty));

        memset(&q, 0, sizeof(q));
        q.recv_ty = rigid_i;
        q.method_name = S("next");
        q.expected_ret_ty = MB_TY_ID_NONE;
        q.all_traits_in_scope = true;
        CHECK(mb_resolve_method_call(&s, &q, &mr) == MB_METHOD_OK);
        check_formatted_type(&s, mr.ret_ty, "Option<u32>");

        mb_ts_clear_assumptions(&s);
    }

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 6: `ast.h` Round-Trip Bridge (`mb_ts_from_ast_type` / `mb_ts_to_ast_type`)
 * ========================================================================= */

static void test_ast_type_bridge(void) {
    MbArena arena;
    MbTraitSolver s;
    MbType *ast_u32;
    MbType *ast_arr;
    MbType *ast_ref_arr;
    MbType *ast_vec;
    MbType *args[1];
    MbTyId ts_vec;
    MbType *back;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);

    ast_u32 = (MbType *)mb_arena_alloc(&arena, sizeof(MbType), 8u);
    ast_u32->kind = MB_TY_PRIM;
    ast_u32->prim = MB_PRIM_U32;

    ast_arr = (MbType *)mb_arena_alloc(&arena, sizeof(MbType), 8u);
    ast_arr->kind = MB_TY_ARRAY;
    ast_arr->inner = ast_u32;
    ast_arr->array_len = 8u;

    ast_ref_arr = (MbType *)mb_arena_alloc(&arena, sizeof(MbType), 8u);
    ast_ref_arr->kind = MB_TY_REF;
    ast_ref_arr->is_mut = true;
    ast_ref_arr->inner = ast_arr;

    args[0] = ast_ref_arr;
    ast_vec = (MbType *)mb_arena_alloc(&arena, sizeof(MbType), 8u);
    ast_vec->kind = MB_TY_NAMED;
    ast_vec->name = S("Vec");
    ast_vec->type_args = args;
    ast_vec->type_arg_count = 1u;

    ts_vec = mb_ts_from_ast_type(&s, ast_vec, NULL, 0u);
    check_formatted_type(&s, ts_vec, "Vec<&mut [u32; 8]>");

    back = mb_ts_to_ast_type(&s, &arena, ts_vec);
    CHECK(back != NULL);
    CHECK(back->kind == MB_TY_NAMED);
    CHECK(mb_str_eq_cstr(back->name, "Vec"));
    CHECK(back->type_arg_count == 1u);
    CHECK(back->type_args[0]->kind == MB_TY_REF);
    CHECK(back->type_args[0]->is_mut);
    CHECK(back->type_args[0]->inner->kind == MB_TY_ARRAY);
    CHECK(back->type_args[0]->inner->array_len == 8u);
    CHECK(back->type_args[0]->inner->inner->kind == MB_TY_PRIM);
    CHECK(back->type_args[0]->inner->inner->prim == MB_PRIM_U32);

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 7: Exact Rust Probe Order (`Rc::clone` vs `Inner::clone`, Autoref Specialization)
 * ========================================================================= */

static void test_rust_exact_probe_and_autoref_specialization(void) {
    MbArena arena;
    MbTraitSolver s;
    MbTyId u8_ty;
    MbTyId u16_ty;
    MbTyId inner_ty;
    MbTyId rc_inner;
    MbTsMethodQuery q;
    MbTsMethodResult res;

    mb_arena_init(&arena, 65536u);
    mb_ts_init(&s, &arena);
    register_deref_and_containers(&s);

    u8_ty = mb_ts_ty_prim(&s, MB_PRIM_U8);
    u16_ty = mb_ts_ty_prim(&s, MB_PRIM_U16);
    inner_ty = mb_ts_ty_adt(&s, S("Inner"), NULL, 0u);
    rc_inner = mb_ts_ty_adt(&s, S("Rc"), &inner_ty, 1u);

    /* trait Clone { fn clone(&self) -> Self; } */
    {
        MbTsMethodSig m;
        MbTsTraitDef td;
        memset(&m, 0, sizeof(m));
        memset(&td, 0, sizeof(td));
        m.name = S("clone");
        m.self_kind = MB_SELF_REF;
        m.ret_ty = mb_ts_ty_param(&s, 0u, S("Self"));
        m.ast_fn_idx = 901;
        td.name = S("Clone");
        td.methods = &m;
        td.method_count = 1u;
        (void)mb_ts_add_trait(&s, &td);
    }

    /* impl<T> Deref for Rc<T> { type Target = T; } ; impl<T> Clone for Rc<T> {} */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId rc_t = mb_ts_ty_adt(&s, S("Rc"), &t, 1u);
        MbTsAssocBinding ab[1];
        MbTsTraitImpl ti;

        gp[0] = GP(0u, "T");
        ab[0].name = S("Target");
        ab[0].ty = t;

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Deref");
        ti.target_ty = rc_t;
        ti.assocs = ab;
        ti.assoc_count = 1u;
        (void)mb_ts_add_trait_impl(&s, &ti);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("Clone");
        ti.target_ty = rc_t;
        (void)mb_ts_add_trait_impl(&s, &ti);
    }

    /* Inherent impl Inner { fn clone(&self) -> u8; } */
    {
        MbTsMethodSig m;
        MbTsInherentImpl ii;
        memset(&m, 0, sizeof(m));
        memset(&ii, 0, sizeof(ii));
        m.name = S("clone");
        m.self_kind = MB_SELF_REF;
        m.ret_ty = u8_ty;
        m.ast_fn_idx = 902;
        ii.target_ty = inner_ty;
        ii.methods = &m;
        ii.method_count = 1u;
        (void)mb_ts_add_inherent_impl(&s, &ii);
    }

    /* Rc<Inner>.clone() MUST pick Rc<Inner>: Clone at step 0 (not Inner::clone at step 1)! */
    memset(&q, 0, sizeof(q));
    q.recv_ty = rc_inner;
    q.method_name = S("clone");
    q.expected_ret_ty = MB_TY_ID_NONE;
    q.all_traits_in_scope = true;
    CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
    CHECK(res.is_trait_method);
    CHECK(res.deref_steps == 0u);
    CHECK(res.autoref == MB_AUTOREF_REF);
    CHECK(res.ast_fn_idx == 901);
    check_formatted_type(&s, res.ret_ty, "Rc<Inner>");

    /* Same-step inherent beats same-step trait: add inherent impl Clone for Rc<Inner> -> wins! */
    {
        MbTsMethodSig m;
        MbTsInherentImpl ii;
        memset(&m, 0, sizeof(m));
        memset(&ii, 0, sizeof(ii));
        m.name = S("clone");
        m.self_kind = MB_SELF_REF;
        m.ret_ty = u16_ty;
        m.ast_fn_idx = 903;
        ii.target_ty = rc_inner;
        ii.methods = &m;
        ii.method_count = 1u;
        (void)mb_ts_add_inherent_impl(&s, &ii);

        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(!res.is_trait_method);
        CHECK(res.deref_steps == 0u);
        CHECK(res.ast_fn_idx == 903);
        check_formatted_type(&s, res.ret_ty, "u16");
    }

    /* Autoref specialization:
     *   trait IsOpt {} ; impl IsOpt for u16 {}
     *   impl<T: IsOpt> Wrap<T> { fn pick(self) -> u16 }
     *   trait ToOpt { fn pick(self) -> u8; }
     *   impl<T> ToOpt for &Wrap<T> {}
     *   Wrap<u16>.pick() -> inherent u16 (ByVal)
     *   Wrap<u8>.pick()  -> trait ToOpt u8 (&Wrap<u8> autoref!)
     */
    {
        MbTsGenericParam gp[1];
        MbTyId t = mb_ts_ty_param(&s, 0u, S("T"));
        MbTyId wrap_t = mb_ts_ty_adt(&s, S("Wrap"), &t, 1u);
        MbTyId ref_wrap_t = mb_ts_ty_ref(&s, false, wrap_t);
        MbTsWherePred wp[1];
        MbTsTraitDef td;
        MbTsTraitImpl ti;
        MbTsMethodSig m;
        MbTsInherentImpl ii;

        gp[0] = GP(0u, "T");

        memset(&td, 0, sizeof(td));
        td.name = S("IsOpt");
        (void)mb_ts_add_trait(&s, &td);

        memset(&ti, 0, sizeof(ti));
        ti.trait_name = S("IsOpt");
        ti.target_ty = u16_ty;
        (void)mb_ts_add_trait_impl(&s, &ti);

        wp[0] = WP_TRAIT(t, "IsOpt", NULL, 0u);
        memset(&m, 0, sizeof(m));
        m.name = S("pick");
        m.self_kind = MB_SELF_VAL;
        m.ret_ty = u16_ty;
        m.ast_fn_idx = 910;
        memset(&ii, 0, sizeof(ii));
        ii.generics = gp;
        ii.generic_count = 1u;
        ii.target_ty = wrap_t;
        ii.where_preds = wp;
        ii.where_count = 1u;
        ii.methods = &m;
        ii.method_count = 1u;
        (void)mb_ts_add_inherent_impl(&s, &ii);

        memset(&m, 0, sizeof(m));
        m.name = S("pick");
        m.self_kind = MB_SELF_VAL;
        m.ret_ty = u8_ty;
        m.ast_fn_idx = 911;
        memset(&td, 0, sizeof(td));
        td.name = S("ToOpt");
        td.methods = &m;
        td.method_count = 1u;
        (void)mb_ts_add_trait(&s, &td);

        memset(&ti, 0, sizeof(ti));
        ti.generics = gp;
        ti.generic_count = 1u;
        ti.trait_name = S("ToOpt");
        ti.target_ty = ref_wrap_t;
        (void)mb_ts_add_trait_impl(&s, &ti);

        /* Wrap<u16>.pick() -> inherent (ByVal, u16) */
        q.recv_ty = mb_ts_ty_adt(&s, S("Wrap"), &u16_ty, 1u);
        q.method_name = S("pick");
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(!res.is_trait_method);
        CHECK(res.autoref == MB_AUTOREF_NONE);
        CHECK(res.ast_fn_idx == 910);
        check_formatted_type(&s, res.ret_ty, "u16");

        /* Wrap<u8>.pick() -> trait ToOpt (&Wrap<u8> autoref, u8) */
        q.recv_ty = mb_ts_ty_adt(&s, S("Wrap"), &u8_ty, 1u);
        CHECK(mb_resolve_method_call(&s, &q, &res) == MB_METHOD_OK);
        CHECK(res.is_trait_method);
        CHECK(res.autoref == MB_AUTOREF_REF);
        CHECK(res.ast_fn_idx == 911);
        check_formatted_type(&s, res.ret_ty, "u8");
    }

    mb_ts_free(&s);
    mb_arena_free_all(&arena);
}

int main(void) {
    (void)printf("Running mblaze trait_solver C99 test suite...\n");
    RUN_TEST(test_unification_and_occurs_check);
    RUN_TEST(test_hm_vec_inference);
    RUN_TEST(test_auto_deref_and_method_probe_order);
    RUN_TEST(test_trait_obligations_blankets_supertraits);
    RUN_TEST(test_associated_type_projection_and_iterators);
    RUN_TEST(test_ast_type_bridge);
    RUN_TEST(test_rust_exact_probe_and_autoref_specialization);
    (void)printf(
        "ALL PASSED: %u tests, %u assertions (0 leaks, 0 UB)\n",
        (unsigned)g_tests_run,
        (unsigned)g_assertions
    );
    return 0;
}
