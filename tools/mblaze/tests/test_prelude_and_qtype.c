#include "arena.h"
#include "ast.h"
#include "core_prelude.h"
#include "lexer.h"
#include "macro.h"
#include "parser.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_checks = 0u;
static uint32_t g_failures = 0u;

#define CHECK(cond)                                                            \
    do {                                                                       \
        ++g_checks;                                                            \
        if (!(cond)) {                                                         \
            ++g_failures;                                                      \
            (void)fprintf(stderr, "FAIL %s:%d: %s\n",                          \
                          __FILE__, __LINE__, #cond);                          \
        }                                                                      \
    } while (0)

#define CHECK_STR_EQ(actual, expected)                                         \
    do {                                                                       \
        const char *_act = (actual);                                           \
        const char *_exp = (expected);                                         \
        ++g_checks;                                                            \
        if (_act == NULL || _exp == NULL || strcmp(_act, _exp) != 0) {         \
            ++g_failures;                                                      \
            (void)fprintf(stderr, "FAIL %s:%d: got \"%s\", expected \"%s\"\n", \
                          __FILE__, __LINE__,                                  \
                          _act != NULL ? _act : "<NULL>",                      \
                          _exp != NULL ? _exp : "<NULL>");                     \
        }                                                                      \
    } while (0)

/* -------------------------------------------------------------------------
 * 1. Cluster 9: core_prelude new types, receivers, methods & C99 emission
 * ------------------------------------------------------------------------- */

static void test_cluster9_types(void) {
    const MbCoreTypeInfo *t;

    t = mb_core_lookup_type("core::str::SplitAsciiWhitespace<'a>");
    CHECK(t != NULL && t->id == MB_CORE_TY_SPLIT_ASCII_WHITESPACE);
    CHECK(mb_core_lookup_type("std::str::SplitAsciiWhitespace") == t);
    CHECK(mb_core_lookup_type("SplitAsciiWhitespace") == t);
    if (t != NULL) {
        CHECK(t->default_recv == MB_RECV_ITER);
        CHECK_STR_EQ(t->c99_type, "MbStrSplitIter");
    }

    t = mb_core_lookup_type("core::str::Split<'a, char>");
    CHECK(t != NULL && t->id == MB_CORE_TY_SPLIT);
    CHECK(mb_core_lookup_type("std::str::Split") == t);
    CHECK(mb_core_lookup_type("core::slice::Split") == t);
    CHECK(mb_core_lookup_type("Split") == t);

    t = mb_core_lookup_type("core::cell::OnceCell<u32>");
    CHECK(t != NULL && t->id == MB_CORE_TY_ONCE_CELL);
    CHECK(mb_core_lookup_type("std::cell::OnceCell") == t);
    CHECK(mb_core_lookup_type("OnceCell") == t);
    if (t != NULL) {
        CHECK(t->default_recv == MB_RECV_ONCE_CELL);
        CHECK_STR_EQ(t->c99_type, "MbOnceCell");
    }

    t = mb_core_lookup_type("core::net::Ipv4Addr");
    CHECK(t != NULL && t->id == MB_CORE_TY_IPV4_ADDR);
    CHECK(mb_core_lookup_type("std::net::Ipv4Addr") == t);
    CHECK(mb_core_lookup_type("Ipv4Addr") == t);
    if (t != NULL) {
        CHECK(t->known_size == 4u && t->known_align == 1u && t->is_copy_default);
        CHECK(t->default_recv == MB_RECV_IPV4_ADDR);
    }

    t = mb_core_lookup_type("std::thread::LocalKey<Cell<u32>>");
    CHECK(t != NULL && t->id == MB_CORE_TY_LOCAL_KEY);
    CHECK(mb_core_lookup_type("LocalKey") == t);
    CHECK(mb_core_lookup_type("core::thread::LocalKey") == NULL);
    if (t != NULL) {
        CHECK(t->default_recv == MB_RECV_LOCAL_KEY);
    }

    t = mb_core_lookup_type("core::panic::Location<'static>");
    CHECK(t != NULL && t->id == MB_CORE_TY_LOCATION);
    CHECK(mb_core_lookup_type("std::panic::Location") == t);
    CHECK(mb_core_lookup_type("Location") == t);
    if (t != NULL) {
        CHECK(t->default_recv == MB_RECV_LOCATION);
        CHECK_STR_EQ(t->c99_type, "MbLocation");
    }

    t = mb_core_lookup_type("alloc::string::String");
    CHECK(t != NULL && t->id == MB_CORE_TY_STRING);
    if (t != NULL) {
        CHECK(t->default_recv == MB_RECV_STRING);
    }
}

static void test_cluster9_methods(void) {
    const MbCoreMethodInfo *m;
    const MbCoreTraitInfo *tr;
    MbCoreEmitCtx ctx;
    char buf[256];
    size_t n;

    /* LocalKey */
    m = mb_core_lookup_method(MB_RECV_LOCAL_KEY, "try_with");
    CHECK(m != NULL && m->self_mode == MB_CORE_SELF_REF && m->min_args == 1u && m->max_args == 1u);
    CHECK(mb_core_lookup_method(MB_RECV_LOCAL_KEY, "with") != NULL);

    /* Location */
    m = mb_core_lookup_method(MB_RECV_LOCATION, "caller");
    CHECK(m != NULL && m->self_mode == MB_CORE_SELF_ASSOC && m->min_args == 0u);
    memset(&ctx, 0, sizeof(ctx));
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "MbLocation__new(__FILE__, sizeof(__FILE__) - 1u, (uint32_t)__LINE__, 1u)");
    CHECK(mb_core_lookup_method(MB_RECV_LOCATION, "file") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_LOCATION, "line") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_LOCATION, "column") != NULL);

    /* NonNull::without_provenance & ptr::without_provenance[_mut] */
    {
        const char *args[1] = { "addr" };
        m = mb_core_lookup_method(MB_RECV_NON_NULL, "without_provenance");
        CHECK(m != NULL && m->self_mode == MB_CORE_SELF_ASSOC && m->min_args == 1u);
        memset(&ctx, 0, sizeof(ctx));
        ctx.elem_c_type = "uint8_t";
        ctx.args = args;
        ctx.arg_count = 1u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "((uint8_t *)(uintptr_t)(addr))");

        CHECK(mb_core_lookup_method(MB_RECV_PTR, "without_provenance") != NULL);
        CHECK(mb_core_lookup_method(MB_RECV_PTR, "without_provenance_mut") != NULL);
    }

    /* Option::as_deref / as_deref_mut / unwrap_or_else */
    CHECK(mb_core_lookup_method(MB_RECV_OPTION, "as_deref") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_OPTION, "as_deref_mut") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_OPTION, "unwrap_or_else") != NULL);

    /* slice::try_into, slice::cmp, str::split_ascii_whitespace, str::cmp */
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "try_into") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_MUT_SLICE, "try_into") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "cmp") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_STR, "split_ascii_whitespace") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_STR, "cmp") != NULL);

    /* char::to_digit, char::cmp, char::clamp */
    CHECK(mb_core_lookup_method(MB_RECV_CHAR, "to_digit") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_CHAR, "cmp") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_CHAR, "clamp") != NULL);

    /* Ord::clamp, Ord::cmp, abs_diff, checked_next_multiple_of */
    tr = mb_core_lookup_trait("core::cmp::Ord");
    CHECK(tr != NULL && mb_core_trait_has_primary_method(tr, "cmp") &&
          mb_core_trait_has_primary_method(tr, "clamp"));
    CHECK(mb_core_lookup_method(MB_RECV_INT, "clamp") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_INT, "cmp") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_INT, "abs_diff") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_INT, "checked_next_multiple_of") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_INT, "next_multiple_of") != NULL);

    /* String::from, String::new, String::from_str_in + Deref fallback to str */
    m = mb_core_lookup_method(MB_RECV_STRING, "new");
    CHECK(m != NULL && m->self_mode == MB_CORE_SELF_ASSOC && m->min_args == 0u);
    CHECK(mb_core_lookup_method(MB_RECV_STRING, "from") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_STRING, "from_str_in") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_STRING, "as_str") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_STRING, "len") != NULL);
    CHECK(mb_core_lookup_method_exact(MB_RECV_STRING, "len") == NULL);

    /* OnceCell & Ipv4Addr */
    CHECK(mb_core_lookup_method(MB_RECV_ONCE_CELL, "new") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_ONCE_CELL, "get_or_init") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_IPV4_ADDR, "new") != NULL);
    CHECK(mb_core_lookup_method(MB_RECV_IPV4_ADDR, "octets") != NULL);
}

/* -------------------------------------------------------------------------
 * 2. Cluster 10a: parser qualified `<Type [as Trait]>::assoc` AST tests
 * ------------------------------------------------------------------------- */

static bool parse_snippet(MbArena *arena, const char *src, MbModule *out_mod) {
    MbTokenList toks;
    MbMacroEnv menv;
    bool ok;
    memset(&toks, 0, sizeof(toks));
    memset(&menv, 0, sizeof(menv));
    if (!mb_lex_all(arena, "<test>", src, strlen(src), &toks, stderr)) {
        return false;
    }
    mb_macro_env_init(&menv);
    ok = mb_parse_module(arena, "<test>", &toks, &menv, out_mod, stderr);
    mb_macro_env_free(&menv);
    return ok;
}

static const MbExpr *fn_tail_expr(const MbModule *mod, size_t fn_idx) {
    if (fn_idx >= mod->item_count || mod->items[fn_idx] == NULL ||
        mod->items[fn_idx]->kind != MB_ITEM_FN || mod->items[fn_idx]->body == NULL) {
        return NULL;
    }
    return mod->items[fn_idx]->body->tail;
}

static void test_cluster10a_parser_qtype(void) {
    static const char *const k_src =
        "fn f0(c: &[u8]) { <&[u8; 16]>::try_from(c) }\n"
        "fn f1(c: &mut [u8]) { <&mut [u8; 4]>::try_from(c) }\n"
        "fn f2() { <&[u8; 16]>::try_from }\n"
        "fn f3() { <[u8]>::first_chunk::<16> }\n"
        "fn f4(b: &[u8]) { <[u8]>::first_chunk::<16>(b) }\n"
        "fn f5() { <[u32]>::len }\n"
        "fn f6() { <[_]>::len }\n"
        "fn f7() { <str as Ord>::cmp }\n"
        "fn f8(x: u64) { <f64>::from_bits(x) }\n"
        "fn f9(x: u32) { <char>::from_u32(x) }\n"
        "fn f10() { <u8>::MAX }\n"
        "fn f11() { <core::num::NonZeroU32>::new(1) }\n"
        "fn f12() { <<T as A>::B as C>::qux(1) }\n"
        "fn f13() { <Self as Trait>::Assoc::new() }\n";

    MbArena arena;
    MbModule mod;
    const MbExpr *e;

    mb_arena_init(&arena, 65536u);
    memset(&mod, 0, sizeof(mod));
    CHECK(parse_snippet(&arena, k_src, &mod));
    CHECK(mod.item_count == 14u);

    /* f0: <&[u8; 16]>::try_from(c) -> c.try_into::<&[u8; 16]>() */
    e = fn_tail_expr(&mod, 0u);
    CHECK(e != NULL && e->kind == MB_EXPR_METHOD_CALL);
    if (e != NULL && e->kind == MB_EXPR_METHOD_CALL) {
        CHECK(mb_str_eq_cstr(e->name, "try_into"));
        CHECK(e->arg_count == 0u && e->type_arg_count == 1u);
        CHECK(e->type_args[0]->kind == MB_TY_REF && !e->type_args[0]->is_mut);
        CHECK(e->type_args[0]->inner->kind == MB_TY_ARRAY &&
              e->type_args[0]->inner->array_len == 16u);
    }

    /* f1: <&mut [u8; 4]>::try_from(c) -> c.try_into::<&mut [u8; 4]>() */
    e = fn_tail_expr(&mod, 1u);
    CHECK(e != NULL && e->kind == MB_EXPR_METHOD_CALL);
    if (e != NULL && e->kind == MB_EXPR_METHOD_CALL) {
        CHECK(mb_str_eq_cstr(e->name, "try_into"));
        CHECK(e->type_arg_count == 1u && e->type_args[0]->kind == MB_TY_REF &&
              e->type_args[0]->is_mut);
        CHECK(e->type_args[0]->inner->kind == MB_TY_ARRAY &&
              e->type_args[0]->inner->array_len == 4u);
    }

    /* f2: <&[u8; 16]>::try_from as fn value -> |__mb_q0| __mb_q0.try_into::<&[u8; 16]>() */
    e = fn_tail_expr(&mod, 2u);
    CHECK(e != NULL && e->kind == MB_EXPR_CLOSURE && e->closure_param_count == 1u);
    if (e != NULL && e->kind == MB_EXPR_CLOSURE && e->lhs != NULL) {
        CHECK(e->lhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->lhs->name, "try_into"));
        CHECK(e->lhs->type_arg_count == 1u && e->lhs->type_args[0]->kind == MB_TY_REF);
    }

    /* f3: <[u8]>::first_chunk::<16> as fn value -> |__mb_q0| __mb_q0.first_chunk::<16>() */
    e = fn_tail_expr(&mod, 3u);
    CHECK(e != NULL && e->kind == MB_EXPR_CLOSURE && e->closure_param_count == 1u);
    if (e != NULL && e->kind == MB_EXPR_CLOSURE && e->lhs != NULL) {
        CHECK(e->lhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->lhs->name, "first_chunk"));
        CHECK(e->lhs->type_arg_count == 1u && e->lhs->type_args[0]->kind == MB_TY_CONST_VAL &&
              e->lhs->type_args[0]->array_len == 16u);
    }

    /* f4: <[u8]>::first_chunk::<16>(b) direct call -> b.first_chunk::<16>() */
    e = fn_tail_expr(&mod, 4u);
    CHECK(e != NULL && e->kind == MB_EXPR_METHOD_CALL);
    if (e != NULL && e->kind == MB_EXPR_METHOD_CALL) {
        CHECK(mb_str_eq_cstr(e->name, "first_chunk") && e->arg_count == 0u);
        CHECK(e->lhs != NULL && e->lhs->kind == MB_EXPR_IDENT && mb_str_eq_cstr(e->lhs->name, "b"));
        CHECK(e->type_arg_count == 1u && e->type_args[0]->array_len == 16u);
    }

    /* f5: <[u32]>::len -> |__mb_q0| __mb_q0.len() */
    e = fn_tail_expr(&mod, 5u);
    CHECK(e != NULL && e->kind == MB_EXPR_CLOSURE && e->lhs != NULL &&
          e->lhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->lhs->name, "len"));

    /* f6: <[_]>::len -> |__mb_q0| __mb_q0.len() */
    e = fn_tail_expr(&mod, 6u);
    CHECK(e != NULL && e->kind == MB_EXPR_CLOSURE && e->lhs != NULL &&
          e->lhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->lhs->name, "len"));

    /* f7: <str as Ord>::cmp stays MB_EXPR_PATH with __qtype + cast_ty=str for resolve.c */
    e = fn_tail_expr(&mod, 7u);
    CHECK(e != NULL && e->kind == MB_EXPR_PATH && e->path_seg_count == 2u);
    if (e != NULL && e->kind == MB_EXPR_PATH) {
        CHECK(mb_str_eq_cstr(e->path_segs[0], "__qtype"));
        CHECK(mb_str_eq_cstr(e->path_segs[1], "cmp"));
        CHECK(e->cast_ty != NULL && e->cast_ty->kind == MB_TY_PRIM &&
              e->cast_ty->prim == MB_PRIM_STR);
    }

    /* f8: <f64>::from_bits(x) -> callee path_segs = ["f64", "from_bits"] + cast_ty=f64 */
    e = fn_tail_expr(&mod, 8u);
    CHECK(e != NULL && e->kind == MB_EXPR_CALL && e->callee != NULL &&
          e->callee->kind == MB_EXPR_PATH && e->callee->path_seg_count == 2u);
    if (e != NULL && e->callee != NULL && e->callee->path_seg_count == 2u) {
        CHECK(mb_str_eq_cstr(e->callee->path_segs[0], "f64"));
        CHECK(mb_str_eq_cstr(e->callee->path_segs[1], "from_bits"));
        CHECK(e->callee->cast_ty != NULL && e->callee->cast_ty->prim == MB_PRIM_F64);
    }

    /* f9: <char>::from_u32(x) -> callee path_segs = ["char", "from_u32"] + cast_ty=char */
    e = fn_tail_expr(&mod, 9u);
    CHECK(e != NULL && e->kind == MB_EXPR_CALL && e->callee != NULL &&
          e->callee->path_seg_count == 2u && mb_str_eq_cstr(e->callee->path_segs[0], "char"));

    /* f10: <u8>::MAX -> path_segs = ["u8", "MAX"] + cast_ty=u8 */
    e = fn_tail_expr(&mod, 10u);
    CHECK(e != NULL && e->kind == MB_EXPR_PATH && e->path_seg_count == 2u &&
          mb_str_eq_cstr(e->path_segs[0], "u8") && mb_str_eq_cstr(e->path_segs[1], "MAX"));

    /* f11: <core::num::NonZeroU32>::new(1) -> preserves all 4 segments */
    e = fn_tail_expr(&mod, 11u);
    CHECK(e != NULL && e->kind == MB_EXPR_CALL && e->callee != NULL &&
          e->callee->path_seg_count == 4u);
    if (e != NULL && e->callee != NULL && e->callee->path_seg_count == 4u) {
        CHECK(mb_str_eq_cstr(e->callee->path_segs[0], "core"));
        CHECK(mb_str_eq_cstr(e->callee->path_segs[1], "num"));
        CHECK(mb_str_eq_cstr(e->callee->path_segs[2], "NonZeroU32"));
        CHECK(mb_str_eq_cstr(e->callee->path_segs[3], "new"));
    }

    /* f12: <<T as A>::B as C>::qux(1) -> nested << parses cleanly with MB_TY_ASSOC_PROJ */
    e = fn_tail_expr(&mod, 12u);
    CHECK(e != NULL && e->kind == MB_EXPR_CALL && e->callee != NULL &&
          e->callee->cast_ty != NULL && e->callee->cast_ty->kind == MB_TY_ASSOC_PROJ);

    /* f13: <Self as Trait>::Assoc::new() -> chained :: creates MB_TY_ASSOC_PROJ */
    e = fn_tail_expr(&mod, 13u);
    CHECK(e != NULL && e->kind == MB_EXPR_CALL && e->callee != NULL &&
          e->callee->cast_ty != NULL && e->callee->cast_ty->kind == MB_TY_ASSOC_PROJ);
    if (e != NULL && e->callee != NULL && e->callee->path_seg_count == 2u) {
        CHECK(mb_str_eq_cstr(e->callee->path_segs[1], "new"));
    }

    mb_arena_free_all(&arena);
}

int main(void) {
    test_cluster9_types();
    test_cluster9_methods();
    test_cluster10a_parser_qtype();

    if (g_failures != 0u) {
        (void)fprintf(stderr, "test_prelude_and_qtype: %lu/%lu checks FAILED\n",
                      (unsigned long)g_failures,
                      (unsigned long)g_checks);
        return EXIT_FAILURE;
    }

    (void)printf("test_prelude_and_qtype: ALL %lu checks PASSED\n",
                 (unsigned long)g_checks);
    return EXIT_SUCCESS;
}
