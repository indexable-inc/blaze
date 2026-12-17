#include "../src/arena.h"
#include "../src/ast.h"
#include "../src/const_eval.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Minimal test harness & AST builder helpers (strict ISO C99)
 * ========================================================================= */

static int g_tests_run = 0;
static int g_tests_failed = 0;

#define CHECK(cond, msg)                                                      \
    do {                                                                      \
        g_tests_run += 1;                                                     \
        if (!(cond)) {                                                        \
            g_tests_failed += 1;                                              \
            (void)fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__,   \
                          (msg));                                             \
        }                                                                     \
    } while (0)

static MbSpan sp(uint32_t line) {
    MbSpan s;
    s.line = line;
    s.col = 1u;
    s.offset = 0u;
    s.len = 1u;
    return s;
}

static MbType *ty_prim(MbArena *a, MbPrimKind p) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_PRIM;
    t->prim = p;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbType *ty_named(MbArena *a, const char *name) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_NAMED;
    t->name = mb_str_from_cstr(name);
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbType *ty_param(MbArena *a, const char *name) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_TYPE_PARAM;
    t->name = mb_str_from_cstr(name);
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbType *ty_array_const(MbArena *a, MbType *elem, const char *len_const) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_ARRAY;
    t->inner = elem;
    t->array_len_const = mb_str_from_cstr(len_const);
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbType *ty_array_fixed(MbArena *a, MbType *elem, uint64_t len) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_ARRAY;
    t->inner = elem;
    t->array_len = len;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbType *ty_ref(MbArena *a, MbType *inner, bool is_mut) {
    MbType *t = (MbType *)mb_arena_alloc(a, sizeof(MbType), 8u);
    t->kind = MB_TY_REF;
    t->inner = inner;
    t->is_mut = is_mut;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    t->dyn_trait_idx = -1;
    return t;
}

static MbExpr *ex_int(MbArena *a, uint64_t val, MbPrimKind suffix) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_INT;
    e->span = sp(1u);
    e->int_val = val;
    e->int_suffix = suffix;
    return e;
}

static MbExpr *ex_bool(MbArena *a, bool b) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_BOOL;
    e->span = sp(1u);
    e->bool_val = b;
    return e;
}

static MbExpr *ex_char(MbArena *a, uint32_t ch) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_CHAR;
    e->span = sp(1u);
    e->char_val = ch;
    return e;
}

static MbExpr *ex_str(MbArena *a, const char *s) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_STR;
    e->span = sp(1u);
    e->str_val = mb_str_from_cstr(s);
    return e;
}

static MbExpr *ex_ident(MbArena *a, const char *name) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_IDENT;
    e->span = sp(1u);
    e->name = mb_str_from_cstr(name);
    return e;
}

static MbExpr *ex_path2(MbArena *a, const char *s0, const char *s1) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_PATH;
    e->span = sp(1u);
    e->path_segs = (MbStr *)mb_arena_alloc_array(a, 2u, sizeof(MbStr), 8u);
    e->path_segs[0] = mb_str_from_cstr(s0);
    e->path_segs[1] = mb_str_from_cstr(s1);
    e->path_seg_count = 2u;
    return e;
}

static MbExpr *ex_un(MbArena *a, MbUnOp op, MbExpr *lhs) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_UNARY;
    e->span = sp(1u);
    e->un_op = op;
    e->lhs = lhs;
    return e;
}

static MbExpr *ex_bin(MbArena *a, MbBinOp op, MbExpr *lhs, MbExpr *rhs) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_BINARY;
    e->span = sp(1u);
    e->bin_op = op;
    e->lhs = lhs;
    e->rhs = rhs;
    return e;
}

static MbExpr *ex_cast(MbArena *a, MbExpr *lhs, MbType *dst_ty) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_CAST;
    e->span = sp(1u);
    e->lhs = lhs;
    e->cast_ty = dst_ty;
    return e;
}

static MbExpr *ex_call(MbArena *a, MbExpr *callee, MbExpr **args, size_t arg_count) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_CALL;
    e->span = sp(1u);
    e->callee = callee;
    e->arg_count = arg_count;
    if (arg_count > 0u) {
        e->args = (MbExpr **)mb_arena_alloc_array(a, arg_count, sizeof(MbExpr *), 8u);
        memcpy(e->args, args, arg_count * sizeof(MbExpr *));
    }
    return e;
}

static MbExpr *ex_method(MbArena *a, MbExpr *recv, const char *method, MbExpr **args, size_t arg_count) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_METHOD_CALL;
    e->span = sp(1u);
    e->lhs = recv;
    e->name = mb_str_from_cstr(method);
    e->arg_count = arg_count;
    if (arg_count > 0u) {
        e->args = (MbExpr **)mb_arena_alloc_array(a, arg_count, sizeof(MbExpr *), 8u);
        memcpy(e->args, args, arg_count * sizeof(MbExpr *));
    }
    return e;
}

static MbExpr *ex_index(MbArena *a, MbExpr *base, MbExpr *idx) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_INDEX;
    e->span = sp(1u);
    e->lhs = base;
    e->rhs = idx;
    return e;
}

static MbExpr *ex_block(MbArena *a, MbStmt **stmts, size_t stmt_count, MbExpr *tail) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_BLOCK;
    e->span = sp(1u);
    e->stmt_count = stmt_count;
    if (stmt_count > 0u) {
        e->stmts = (MbStmt **)mb_arena_alloc_array(a, stmt_count, sizeof(MbStmt *), 8u);
        memcpy(e->stmts, stmts, stmt_count * sizeof(MbStmt *));
    }
    e->tail = tail;
    return e;
}

static MbStmt *st_let(MbArena *a, const char *name, bool is_mut, MbType *ty, MbExpr *init) {
    MbStmt *s = (MbStmt *)mb_arena_alloc(a, sizeof(MbStmt), 8u);
    s->kind = MB_STMT_LET;
    s->span = sp(1u);
    s->name = mb_str_from_cstr(name);
    s->is_mut = is_mut;
    s->ty = ty;
    s->init = init;
    s->has_semi = true;
    return s;
}

static MbStmt *st_expr(MbArena *a, MbExpr *expr) {
    MbStmt *s = (MbStmt *)mb_arena_alloc(a, sizeof(MbStmt), 8u);
    s->kind = MB_STMT_EXPR;
    s->span = sp(1u);
    s->expr = expr;
    s->has_semi = true;
    return s;
}

static MbExpr *ex_if(MbArena *a, MbExpr *cond, MbExpr *then_b, MbExpr *else_b) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_IF;
    e->span = sp(1u);
    e->cond = cond;
    e->then_branch = then_b;
    e->else_branch = else_b;
    return e;
}

static MbExpr *ex_while(MbArena *a, MbExpr *cond, MbExpr *body) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_WHILE;
    e->span = sp(1u);
    e->cond = cond;
    e->then_branch = body;
    return e;
}

static MbExpr *ex_loop(MbArena *a, MbExpr *body) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_LOOP;
    e->span = sp(1u);
    e->then_branch = body;
    return e;
}

static MbExpr *ex_break(MbArena *a, MbExpr *val) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_BREAK;
    e->span = sp(1u);
    e->lhs = val;
    return e;
}

static MbExpr *ex_continue(MbArena *a) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_CONTINUE;
    e->span = sp(1u);
    return e;
}

static MbExpr *ex_return(MbArena *a, MbExpr *val) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(a, sizeof(MbExpr), 8u);
    e->kind = MB_EXPR_RETURN;
    e->span = sp(1u);
    e->lhs = val;
    return e;
}

static MbItem *make_const_fn(
    MbArena *a,
    const char *name,
    MbParam *params,
    size_t param_count,
    MbType *ret_ty,
    MbExpr *body
) {
    MbItem *it = (MbItem *)mb_arena_alloc(a, sizeof(MbItem), 8u);
    it->kind = MB_ITEM_FN;
    it->span = sp(1u);
    it->is_const_fn = true;
    it->name = mb_str_from_cstr(name);
    it->param_count = param_count;
    if (param_count > 0u) {
        it->params = (MbParam *)mb_arena_alloc_array(a, param_count, sizeof(MbParam), 8u);
        memcpy(it->params, params, param_count * sizeof(MbParam));
    }
    it->ret_ty = ret_ty;
    it->body = body;
    return it;
}

static MbPat *pat_wild(MbArena *a) {
    MbPat *p = (MbPat *)mb_arena_alloc(a, sizeof(MbPat), 8u);
    p->kind = MB_PAT_WILDCARD;
    return p;
}

static MbPat *pat_int(MbArena *a, uint64_t val, bool is_neg) {
    MbPat *p = (MbPat *)mb_arena_alloc(a, sizeof(MbPat), 8u);
    p->kind = MB_PAT_INT;
    p->int_val = val;
    p->is_neg = is_neg;
    return p;
}

static MbPat *pat_range(MbArena *a, uint64_t lo, uint64_t hi, bool inclusive) {
    MbPat *p = (MbPat *)mb_arena_alloc(a, sizeof(MbPat), 8u);
    p->kind = MB_PAT_RANGE;
    p->int_val = lo;
    p->range_end_val = hi;
    p->range_inclusive = inclusive;
    return p;
}

static MbPat *pat_ident(MbArena *a, const char *name) {
    MbPat *p = (MbPat *)mb_arena_alloc(a, sizeof(MbPat), 8u);
    p->kind = MB_PAT_IDENT;
    p->name = mb_str_from_cstr(name);
    return p;
}

static bool is_valid_c99_ident(MbStr s) {
    size_t i;
    if (s.len == 0u || s.ptr == NULL) {
        return false;
    }
    for (i = 0u; i < s.len; i += 1u) {
        unsigned char c = (unsigned char)s.ptr[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c == '_') || (i > 0u && c >= '0' && c <= '9');
        if (!ok) {
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Test 1: Multi-level const arithmetic + const fn align_up
 *   PAGE_SIZE = 1 << 12  (4096)
 *   N = 130
 *   WORDS = (N + 63) / 64  (3)
 *   const fn align_up(n: usize, a: usize) -> usize { (n + (a - 1)) & !(a - 1) }
 *   ALIGNED = align_up(5000, PAGE_SIZE)  (8192)
 * ========================================================================= */

static void test_multilevel_const_and_align_up(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;
    uint64_t uval = 0u;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* PAGE_SIZE: usize = 1 << 12 */
    (void)mb_const_env_register_const(
        &env,
        mb_str_from_cstr("PAGE_SIZE"),
        ty_prim(&arena, MB_PRIM_USIZE),
        ex_bin(&arena, MB_BIN_SHL, ex_int(&arena, 1u, MB_PRIM_NONE), ex_int(&arena, 12u, MB_PRIM_NONE))
    );

    /* BITSET_N: usize = 130 */
    (void)mb_const_env_register_const(
        &env,
        mb_str_from_cstr("BITSET_N"),
        ty_prim(&arena, MB_PRIM_USIZE),
        ex_int(&arena, 130u, MB_PRIM_NONE)
    );

    /* WORDS: usize = (BITSET_N + 63) / 64 */
    (void)mb_const_env_register_const(
        &env,
        mb_str_from_cstr("WORDS"),
        ty_prim(&arena, MB_PRIM_USIZE),
        ex_bin(
            &arena,
            MB_BIN_DIV,
            ex_bin(&arena, MB_BIN_ADD, ex_ident(&arena, "BITSET_N"), ex_int(&arena, 63u, MB_PRIM_NONE)),
            ex_int(&arena, 64u, MB_PRIM_NONE)
        )
    );

    /* const fn align_up(n: usize, a: usize) -> usize { (n + (a - 1)) & !(a - 1) } */
    {
        MbParam params[2];
        MbExpr *a_minus_1;
        MbExpr *body;
        MbItem *fn_item;

        memset(params, 0, sizeof(params));
        params[0].name = mb_str_from_cstr("n");
        params[0].ty = ty_prim(&arena, MB_PRIM_USIZE);
        params[1].name = mb_str_from_cstr("a");
        params[1].ty = ty_prim(&arena, MB_PRIM_USIZE);

        a_minus_1 = ex_bin(&arena, MB_BIN_SUB, ex_ident(&arena, "a"), ex_int(&arena, 1u, MB_PRIM_NONE));
        body = ex_bin(
            &arena,
            MB_BIN_BIT_AND,
            ex_bin(&arena, MB_BIN_ADD, ex_ident(&arena, "n"), a_minus_1),
            ex_un(
                &arena,
                MB_UN_NOT,
                ex_bin(&arena, MB_BIN_SUB, ex_ident(&arena, "a"), ex_int(&arena, 1u, MB_PRIM_NONE))
            )
        );
        fn_item = make_const_fn(&arena, "align_up", params, 2u, ty_prim(&arena, MB_PRIM_USIZE), body);
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("align_up"), fn_item);
    }

    /* ALIGNED_BUF: usize = align_up(5000, PAGE_SIZE) */
    {
        MbExpr *args[2];
        args[0] = ex_int(&arena, 5000u, MB_PRIM_NONE);
        args[1] = ex_ident(&arena, "PAGE_SIZE");
        (void)mb_const_env_register_const(
            &env,
            mb_str_from_cstr("ALIGNED_BUF"),
            ty_prim(&arena, MB_PRIM_USIZE),
            ex_call(&arena, ex_ident(&arena, "align_up"), args, 2u)
        );
    }

    CHECK(mb_const_eval_const(&env, mb_str_from_cstr("PAGE_SIZE"), &out), "eval PAGE_SIZE");
    CHECK(mb_cval_as_u64(&out, &uval) && uval == 4096u, "PAGE_SIZE == 4096");

    CHECK(mb_const_eval_const(&env, mb_str_from_cstr("WORDS"), &out), "eval WORDS");
    CHECK(mb_cval_as_u64(&out, &uval) && uval == 3u, "WORDS == (130 + 63) / 64 == 3");

    CHECK(mb_const_eval_const(&env, mb_str_from_cstr("ALIGNED_BUF"), &out), "eval ALIGNED_BUF");
    CHECK(mb_cval_as_u64(&out, &uval) && uval == 8192u, "align_up(5000, 4096) == 8192");

    /* Direct align_up(4096, 4096) == 4096 and align_up(1, 64) == 64 */
    {
        MbConstVal cargs[2];
        cargs[0] = mb_cval_u64(4096u, MB_PRIM_USIZE);
        cargs[1] = mb_cval_u64(4096u, MB_PRIM_USIZE);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("align_up"), cargs, 2u, &out), "align_up exact");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 4096u, "align_up(4096, 4096) == 4096");

        cargs[0] = mb_cval_u64(1u, MB_PRIM_USIZE);
        cargs[1] = mb_cval_u64(64u, MB_PRIM_USIZE);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("align_up"), cargs, 2u, &out), "align_up 1..64");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 64u, "align_up(1, 64) == 64");
    }

    /* Repeat array literal: [0u8; PAGE_SIZE / 8] -> 512 zero bytes */
    {
        MbExpr *arr = (MbExpr *)mb_arena_alloc(&arena, sizeof(MbExpr), 8u);
        arr->kind = MB_EXPR_ARRAY_LIT;
        arr->span = sp(10u);
        arr->is_array_repeat = true;
        arr->elem_count = 1u;
        arr->elems = (MbExpr **)mb_arena_alloc_array(&arena, 1u, sizeof(MbExpr *), 8u);
        arr->elems[0] = ex_int(&arena, 0u, MB_PRIM_U8);
        arr->repeat_count_expr = ex_bin(
            &arena, MB_BIN_DIV, ex_ident(&arena, "PAGE_SIZE"), ex_int(&arena, 8u, MB_PRIM_NONE)
        );

        CHECK(mb_const_eval_expr(&env, arr, &out), "eval [0u8; PAGE_SIZE / 8]");
        CHECK(out.kind == MB_CVAL_ARRAY && out.v.arr.len == 512u, "[0u8; PAGE_SIZE / 8].len == 512");
        CHECK(out.v.arr.elems[0].kind == MB_CVAL_U64 && out.v.arr.elems[0].v.u64 == 0u, "arr[0] == 0u8");
        CHECK(out.v.arr.elems[511].kind == MB_CVAL_U64 && out.v.arr.elems[511].v.u64 == 0u, "arr[511] == 0u8");
    }

    /* Cyclic const detection: A = B; B = A; */
    (void)mb_const_env_register_const(&env, mb_str_from_cstr("CYC_A"), NULL, ex_ident(&arena, "CYC_B"));
    (void)mb_const_env_register_const(&env, mb_str_from_cstr("CYC_B"), NULL, ex_ident(&arena, "CYC_A"));
    mb_const_env_clear_err(&env);
    CHECK(!mb_const_eval_const(&env, mb_str_from_cstr("CYC_A"), &out), "cyclic const fails");
    CHECK(env.last_err.kind == MB_CERR_CYCLE, "cyclic const error == MB_CERR_CYCLE");

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 2: const fn recursion (fib), while loop (next_pow2),
 *         loop/break/continue, match, and local let mut array mutation
 * ========================================================================= */

static void test_const_fn_loops_recursion_match(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;
    uint64_t uval = 0u;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* const fn fib(n: u64) -> u64 { if n <= 1 { n } else { fib(n - 1) + fib(n - 2) } } */
    {
        MbParam p;
        MbExpr *args1[1];
        MbExpr *args2[1];
        MbExpr *body;
        MbItem *fn_item;

        memset(&p, 0, sizeof(p));
        p.name = mb_str_from_cstr("n");
        p.ty = ty_prim(&arena, MB_PRIM_U64);

        args1[0] = ex_bin(&arena, MB_BIN_SUB, ex_ident(&arena, "n"), ex_int(&arena, 1u, MB_PRIM_NONE));
        args2[0] = ex_bin(&arena, MB_BIN_SUB, ex_ident(&arena, "n"), ex_int(&arena, 2u, MB_PRIM_NONE));
        body = ex_if(
            &arena,
            ex_bin(&arena, MB_BIN_LE, ex_ident(&arena, "n"), ex_int(&arena, 1u, MB_PRIM_NONE)),
            ex_ident(&arena, "n"),
            ex_bin(
                &arena,
                MB_BIN_ADD,
                ex_call(&arena, ex_ident(&arena, "fib"), args1, 1u),
                ex_call(&arena, ex_ident(&arena, "fib"), args2, 1u)
            )
        );
        fn_item = make_const_fn(&arena, "fib", &p, 1u, ty_prim(&arena, MB_PRIM_U64), body);
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("fib"), fn_item);
    }

    {
        MbConstVal arg = mb_cval_u64(10u, MB_PRIM_U64);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("fib"), &arg, 1u, &out), "eval fib(10)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 55u, "fib(10) == 55");

        arg = mb_cval_u64(0u, MB_PRIM_U64);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("fib"), &arg, 1u, &out), "eval fib(0)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 0u, "fib(0) == 0");

        arg = mb_cval_u64(12u, MB_PRIM_U64);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("fib"), &arg, 1u, &out), "eval fib(12)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 144u, "fib(12) == 144");
    }

    /* const fn next_pow2(n: usize) -> usize {
     *     if n <= 1 { return 1; }
     *     let mut p: usize = 1;
     *     while p < n { p <<= 1; }
     *     p
     * }
     */
    {
        MbParam p;
        MbStmt *stmts[3];
        MbExpr *while_body;
        MbExpr *body;
        MbItem *fn_item;

        memset(&p, 0, sizeof(p));
        p.name = mb_str_from_cstr("n");
        p.ty = ty_prim(&arena, MB_PRIM_USIZE);

        stmts[0] = st_expr(
            &arena,
            ex_if(
                &arena,
                ex_bin(&arena, MB_BIN_LE, ex_ident(&arena, "n"), ex_int(&arena, 1u, MB_PRIM_NONE)),
                ex_return(&arena, ex_int(&arena, 1u, MB_PRIM_USIZE)),
                NULL
            )
        );
        stmts[1] = st_let(&arena, "p", true, ty_prim(&arena, MB_PRIM_USIZE), ex_int(&arena, 1u, MB_PRIM_NONE));
        while_body = ex_bin(&arena, MB_BIN_SHL_ASSIGN, ex_ident(&arena, "p"), ex_int(&arena, 1u, MB_PRIM_NONE));
        stmts[2] = st_expr(
            &arena,
            ex_while(
                &arena,
                ex_bin(&arena, MB_BIN_LT, ex_ident(&arena, "p"), ex_ident(&arena, "n")),
                while_body
            )
        );
        body = ex_block(&arena, stmts, 3u, ex_ident(&arena, "p"));
        fn_item = make_const_fn(&arena, "next_pow2", &p, 1u, ty_prim(&arena, MB_PRIM_USIZE), body);
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("next_pow2"), fn_item);
    }

    {
        MbConstVal arg = mb_cval_u64(19u, MB_PRIM_USIZE);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("next_pow2"), &arg, 1u, &out), "eval next_pow2(19)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 32u, "next_pow2(19) == 32");

        arg = mb_cval_u64(16u, MB_PRIM_USIZE);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("next_pow2"), &arg, 1u, &out), "eval next_pow2(16)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 16u, "next_pow2(16) == 16");

        arg = mb_cval_u64(0u, MB_PRIM_USIZE);
        CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("next_pow2"), &arg, 1u, &out), "eval next_pow2(0)");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 1u, "next_pow2(0) == 1");
    }

    /* const fn sum_odds(limit: u64) -> u64 using loop + break val + continue */
    {
        MbParam p;
        MbStmt *fn_stmts[2];
        MbStmt *loop_stmts[3];
        MbExpr *loop_expr;
        MbExpr *body;
        MbItem *fn_item;

        memset(&p, 0, sizeof(p));
        p.name = mb_str_from_cstr("limit");
        p.ty = ty_prim(&arena, MB_PRIM_U64);

        fn_stmts[0] = st_let(&arena, "i", true, ty_prim(&arena, MB_PRIM_U64), ex_int(&arena, 0u, MB_PRIM_NONE));
        fn_stmts[1] = st_let(&arena, "acc", true, ty_prim(&arena, MB_PRIM_U64), ex_int(&arena, 0u, MB_PRIM_NONE));

        /* loop { if i >= limit { break acc; } i += 1; if (i & 1) == 0 { continue; } acc += i; } */
        loop_stmts[0] = st_expr(
            &arena,
            ex_if(
                &arena,
                ex_bin(&arena, MB_BIN_GE, ex_ident(&arena, "i"), ex_ident(&arena, "limit")),
                ex_break(&arena, ex_ident(&arena, "acc")),
                NULL
            )
        );
        loop_stmts[1] = st_expr(
            &arena,
            ex_bin(&arena, MB_BIN_ADD_ASSIGN, ex_ident(&arena, "i"), ex_int(&arena, 1u, MB_PRIM_NONE))
        );
        loop_stmts[2] = st_expr(
            &arena,
            ex_if(
                &arena,
                ex_bin(
                    &arena,
                    MB_BIN_EQ,
                    ex_bin(&arena, MB_BIN_BIT_AND, ex_ident(&arena, "i"), ex_int(&arena, 1u, MB_PRIM_NONE)),
                    ex_int(&arena, 0u, MB_PRIM_NONE)
                ),
                ex_continue(&arena),
                ex_bin(&arena, MB_BIN_ADD_ASSIGN, ex_ident(&arena, "acc"), ex_ident(&arena, "i"))
            )
        );
        loop_expr = ex_loop(&arena, ex_block(&arena, loop_stmts, 3u, NULL));
        body = ex_block(&arena, fn_stmts, 2u, loop_expr);
        fn_item = make_const_fn(&arena, "sum_odds", &p, 1u, ty_prim(&arena, MB_PRIM_U64), body);
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("sum_odds"), fn_item);

        {
            /* 1 + 3 + 5 + 7 + 9 = 25 */
            MbConstVal arg = mb_cval_u64(10u, MB_PRIM_U64);
            CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("sum_odds"), &arg, 1u, &out), "eval sum_odds(10)");
            CHECK(mb_cval_as_u64(&out, &uval) && uval == 25u, "sum_odds(10) == 25");
        }
    }

    /* const fn classify(x: u64) -> u64 using match (int, range, or-pat, wildcard) */
    {
        MbParam p;
        MbExpr *m = (MbExpr *)mb_arena_alloc(&arena, sizeof(MbExpr), 8u);
        MbMatchArm *arms = (MbMatchArm *)mb_arena_alloc_array(&arena, 4u, sizeof(MbMatchArm), 8u);
        MbPat *or_pat = (MbPat *)mb_arena_alloc(&arena, sizeof(MbPat), 8u);
        MbItem *fn_item;

        memset(&p, 0, sizeof(p));
        p.name = mb_str_from_cstr("x");
        p.ty = ty_prim(&arena, MB_PRIM_U64);

        or_pat->kind = MB_PAT_OR;
        or_pat->sub_pat_count = 2u;
        or_pat->sub_pats = (MbPat **)mb_arena_alloc_array(&arena, 2u, sizeof(MbPat *), 8u);
        or_pat->sub_pats[0] = pat_int(&arena, 10u, false);
        or_pat->sub_pats[1] = pat_int(&arena, 20u, false);

        arms[0].pat = pat_int(&arena, 0u, false);
        arms[0].body = ex_int(&arena, 100u, MB_PRIM_U64);
        arms[1].pat = pat_range(&arena, 1u, 5u, true);
        arms[1].body = ex_int(&arena, 200u, MB_PRIM_U64);
        arms[2].pat = or_pat;
        arms[2].body = ex_int(&arena, 300u, MB_PRIM_U64);
        arms[3].pat = pat_wild(&arena);
        arms[3].body = ex_int(&arena, 999u, MB_PRIM_U64);

        m->kind = MB_EXPR_MATCH;
        m->span = sp(1u);
        m->lhs = ex_ident(&arena, "x");
        m->arms = arms;
        m->arm_count = 4u;

        fn_item = make_const_fn(&arena, "classify", &p, 1u, ty_prim(&arena, MB_PRIM_U64), m);
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("classify"), fn_item);

        {
            MbConstVal arg = mb_cval_u64(0u, MB_PRIM_U64);
            CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("classify"), &arg, 1u, &out), "match 0");
            CHECK(mb_cval_as_u64(&out, &uval) && uval == 100u, "classify(0) == 100");

            arg = mb_cval_u64(3u, MB_PRIM_U64);
            CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("classify"), &arg, 1u, &out), "match 1..=5");
            CHECK(mb_cval_as_u64(&out, &uval) && uval == 200u, "classify(3) == 200");

            arg = mb_cval_u64(20u, MB_PRIM_U64);
            CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("classify"), &arg, 1u, &out), "match 10 | 20");
            CHECK(mb_cval_as_u64(&out, &uval) && uval == 300u, "classify(20) == 300");

            arg = mb_cval_u64(77u, MB_PRIM_U64);
            CHECK(mb_const_eval_fn_call(&env, mb_str_from_cstr("classify"), &arg, 1u, &out), "match _");
            CHECK(mb_cval_as_u64(&out, &uval) && uval == 999u, "classify(77) == 999");
        }
    }

    /* Local array value semantics (copy-on-write): mutating b[0] does not mutate a[0] */
    {
        MbExpr *arr_lit = (MbExpr *)mb_arena_alloc(&arena, sizeof(MbExpr), 8u);
        MbStmt *stmts[3];
        MbExpr *blk;

        arr_lit->kind = MB_EXPR_ARRAY_LIT;
        arr_lit->elem_count = 3u;
        arr_lit->elems = (MbExpr **)mb_arena_alloc_array(&arena, 3u, sizeof(MbExpr *), 8u);
        arr_lit->elems[0] = ex_int(&arena, 10u, MB_PRIM_U64);
        arr_lit->elems[1] = ex_int(&arena, 20u, MB_PRIM_U64);
        arr_lit->elems[2] = ex_int(&arena, 30u, MB_PRIM_U64);

        stmts[0] = st_let(&arena, "a", true, NULL, arr_lit);
        stmts[1] = st_let(&arena, "b", true, NULL, ex_ident(&arena, "a"));
        stmts[2] = st_expr(
            &arena,
            ex_bin(
                &arena,
                MB_BIN_ASSIGN,
                ex_index(&arena, ex_ident(&arena, "b"), ex_int(&arena, 0u, MB_PRIM_USIZE)),
                ex_int(&arena, 99u, MB_PRIM_U64)
            )
        );
        /* Return a[0] + b[0] == 10 + 99 == 109 */
        blk = ex_block(
            &arena,
            stmts,
            3u,
            ex_bin(
                &arena,
                MB_BIN_ADD,
                ex_index(&arena, ex_ident(&arena, "a"), ex_int(&arena, 0u, MB_PRIM_USIZE)),
                ex_index(&arena, ex_ident(&arena, "b"), ex_int(&arena, 0u, MB_PRIM_USIZE))
            )
        );
        CHECK(mb_const_eval_expr(&env, blk, &out), "eval array value copy semantics");
        CHECK(mb_cval_as_u64(&out, &uval) && uval == 109u, "a[0] + b[0] == 109 (no aliasing)");
    }

    /* Enum variant match with ident binding: match Option::Some(42) { Some(v) => v + 1, None => 0 } */
    {
        MbExpr *some_arg[1];
        MbExpr *some_call;
        MbExpr *m = (MbExpr *)mb_arena_alloc(&arena, sizeof(MbExpr), 8u);
        MbMatchArm *arms = (MbMatchArm *)mb_arena_alloc_array(&arena, 2u, sizeof(MbMatchArm), 8u);
        MbPat *p_some = (MbPat *)mb_arena_alloc(&arena, sizeof(MbPat), 8u);
        MbPat *p_none = (MbPat *)mb_arena_alloc(&arena, sizeof(MbPat), 8u);

        some_arg[0] = ex_int(&arena, 42u, MB_PRIM_U64);
        some_call = ex_call(&arena, ex_path2(&arena, "Option", "Some"), some_arg, 1u);

        p_some->kind = MB_PAT_VARIANT;
        p_some->var_kind = MB_VAR_TUPLE;
        p_some->name = mb_str_from_cstr("Some");
        p_some->sub_pat_count = 1u;
        p_some->sub_pats = (MbPat **)mb_arena_alloc_array(&arena, 1u, sizeof(MbPat *), 8u);
        p_some->sub_pats[0] = pat_ident(&arena, "v");

        p_none->kind = MB_PAT_VARIANT;
        p_none->var_kind = MB_VAR_UNIT;
        p_none->name = mb_str_from_cstr("None");

        arms[0].pat = p_some;
        arms[0].body = ex_bin(&arena, MB_BIN_ADD, ex_ident(&arena, "v"), ex_int(&arena, 1u, MB_PRIM_U64));
        arms[1].pat = p_none;
        arms[1].body = ex_int(&arena, 0u, MB_PRIM_U64);

        m->kind = MB_EXPR_MATCH;
        m->span = sp(1u);
        m->lhs = some_call;
        m->arms = arms;
        m->arm_count = 2u;

        CHECK(mb_const_eval_expr(&env, m, &out) && mb_cval_as_u64(&out, &uval) && uval == 43u,
              "match Option::Some(42) { Some(v) => v + 1, None => 0 } == 43");
    }

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 3: 128-bit arithmetic, casts, wrapping/checked methods, short-circuit
 * ========================================================================= */

static void test_i128_u128_casts_and_arith(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;
    uint64_t uval = 0u;
    int64_t ival = 0;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* (1u128 << 80) + (1u128 << 40) */
    {
        MbExpr *e = ex_bin(
            &arena,
            MB_BIN_ADD,
            ex_bin(&arena, MB_BIN_SHL, ex_int(&arena, 1u, MB_PRIM_U128), ex_int(&arena, 80u, MB_PRIM_U32)),
            ex_bin(&arena, MB_BIN_SHL, ex_int(&arena, 1u, MB_PRIM_U128), ex_int(&arena, 40u, MB_PRIM_U32))
        );
        CHECK(mb_const_eval_expr(&env, e, &out), "eval 128-bit shift+add");
        CHECK(out.kind == MB_CVAL_U128, "result is MB_CVAL_U128");
        CHECK(out.v.u128.hi == ((uint64_t)1u << 16u), "u128 hi == 1 << 16");
        CHECK(out.v.u128.lo == ((uint64_t)1u << 40u), "u128 lo == 1 << 40");
    }

    /* Direct 128-bit mul & divmod roundtrip across 64-bit boundary */
    {
        MbU128 a = mb_u128_make(0x00000001u, 0x23456789ABCDEF01ULL);
        MbU128 b = mb_u128_from_u64(0x100000001ULL);
        MbU128 prod;
        MbU128 q;
        MbU128 r;
        CHECK(mb_u128_checked_mul(a, b, &prod), "u128 checked_mul succeeds");
        CHECK(mb_u128_divmod(prod, b, &q, &r), "u128 divmod succeeds");
        CHECK(q.hi == a.hi && q.lo == a.lo && r.hi == 0u && r.lo == 0u, "u128 (a*b)/b == a");
    }

    /* Signed 128-bit negative mul & div & MIN/-1 overflow check */
    {
        MbI128 neg_a = mb_i128_from_i64(-1000000000000LL);
        MbI128 pos_b = mb_i128_from_i64(2000000000LL);
        MbI128 prod;
        MbI128 quot;
        MbI128 i128_min = mb_i128_make((uint64_t)1u << 63u, 0u);
        MbI128 neg_one = mb_i128_from_i64(-1);
        CHECK(mb_i128_checked_mul(neg_a, pos_b, &prod), "i128 signed mul succeeds");
        CHECK(mb_i128_checked_div(prod, pos_b, &quot), "i128 signed div succeeds");
        CHECK(quot.hi == neg_a.hi && quot.lo == neg_a.lo, "i128 (neg_a * pos_b) / pos_b == neg_a");
        CHECK(!mb_i128_checked_div(i128_min, neg_one, &quot), "i128::MIN / -1 overflows");
        CHECK(!mb_i128_checked_neg(i128_min, &quot), "-i128::MIN overflows");
    }

    /* Casts: (257u32 as u8) == 1u8, (-1i32 as u32) == 0xFFFFFFFFu32, (65u8 as char) == 'A', ('A' as u32) == 65 */
    {
        MbExpr *c1 = ex_cast(&arena, ex_int(&arena, 257u, MB_PRIM_U32), ty_prim(&arena, MB_PRIM_U8));
        MbExpr *c2 = ex_cast(&arena, ex_un(&arena, MB_UN_NEG, ex_int(&arena, 1u, MB_PRIM_I32)), ty_prim(&arena, MB_PRIM_U32));
        MbExpr *c3 = ex_cast(&arena, ex_int(&arena, 65u, MB_PRIM_U8), ty_prim(&arena, MB_PRIM_CHAR));
        MbExpr *c4 = ex_cast(&arena, ex_char(&arena, (uint32_t)'A'), ty_prim(&arena, MB_PRIM_U32));
        MbExpr *c5 = ex_bin(&arena, MB_BIN_LT, ex_char(&arena, (uint32_t)'A'), ex_char(&arena, (uint32_t)'Z'));
        CHECK(mb_const_eval_expr(&env, c1, &out) && mb_cval_as_u64(&out, &uval) && uval == 1u, "257u32 as u8 == 1");
        CHECK(mb_const_eval_expr(&env, c2, &out) && mb_cval_as_u64(&out, &uval) && uval == 0xFFFFFFFFu, "-1i32 as u32");
        CHECK(mb_const_eval_expr(&env, c3, &out) && out.kind == MB_CVAL_CHAR && out.v.ch == (uint32_t)'A', "65u8 as char == 'A'");
        CHECK(mb_const_eval_expr(&env, c4, &out) && mb_cval_as_u64(&out, &uval) && uval == 65u, "'A' as u32 == 65");
        CHECK(mb_const_eval_expr(&env, c5, &out) && out.kind == MB_CVAL_BOOL && out.v.b, "'A' < 'Z'");
    }

    /* Checked overflow on 255u8 + 1u8 vs wrapping_add == 0u8 vs checked_add == Option::None */
    {
        MbExpr *ovf = ex_bin(&arena, MB_BIN_ADD, ex_int(&arena, 255u, MB_PRIM_U8), ex_int(&arena, 1u, MB_PRIM_U8));
        MbExpr *arg1[1];
        MbExpr *wrap;
        MbExpr *chk;

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, ovf, &out), "255u8 + 1u8 fails checked overflow");
        CHECK(env.last_err.kind == MB_CERR_OVERFLOW, "255u8 + 1u8 -> MB_CERR_OVERFLOW");
        mb_const_env_clear_err(&env);

        arg1[0] = ex_int(&arena, 1u, MB_PRIM_U8);
        wrap = ex_method(&arena, ex_int(&arena, 255u, MB_PRIM_U8), "wrapping_add", arg1, 1u);
        CHECK(mb_const_eval_expr(&env, wrap, &out) && mb_cval_as_u64(&out, &uval) && uval == 0u, "255u8.wrapping_add(1) == 0");

        chk = ex_method(&arena, ex_int(&arena, 255u, MB_PRIM_U8), "checked_add", arg1, 1u);
        CHECK(mb_const_eval_expr(&env, chk, &out) && out.kind == MB_CVAL_ENUM &&
              mb_str_eq_cstr(out.v.en.variant_name, "None"), "255u8.checked_add(1) == None");
    }

    /* Short-circuit && skips div-by-zero on RHS: false && (10 / 0 == 1) == false */
    {
        MbExpr *sc = ex_bin(
            &arena,
            MB_BIN_AND,
            ex_bool(&arena, false),
            ex_bin(
                &arena,
                MB_BIN_EQ,
                ex_bin(&arena, MB_BIN_DIV, ex_int(&arena, 10u, MB_PRIM_U64), ex_int(&arena, 0u, MB_PRIM_U64)),
                ex_int(&arena, 1u, MB_PRIM_U64)
            )
        );
        CHECK(mb_const_eval_expr(&env, sc, &out) && out.kind == MB_CVAL_BOOL && !out.v.b, "short-circuit && avoids div0");
    }

    /* Primitive associated consts: u32::MAX, i8::MIN, u64::BITS */
    {
        CHECK(mb_const_eval_expr(&env, ex_path2(&arena, "u32", "MAX"), &out) &&
              mb_cval_as_u64(&out, &uval) && uval == 0xFFFFFFFFu, "u32::MAX");
        CHECK(mb_const_eval_expr(&env, ex_path2(&arena, "i8", "MIN"), &out) &&
              mb_cval_as_i64(&out, &ival) && ival == -128, "i8::MIN == -128");
        CHECK(mb_const_eval_expr(&env, ex_path2(&arena, "u64", "BITS"), &out) &&
              mb_cval_as_u64(&out, &uval) && uval == 64u, "u64::BITS == 64");
    }

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 4: Layout table queries: size_of<T>(), align_of<T>(), offset_of!(T, field)
 * ========================================================================= */

static void test_layout_queries(void) {
    MbArena arena;
    MbConstEnv env;
    MbItem *header;
    MbConstVal out;
    uint64_t val = 0u;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* struct Header { tag: u8, flags: u16, len: u64, crc: u32 }
     * Expected C layout (64-bit):
     *   tag:   off 0, size 1, align 1
     *   flags: off 2, size 2, align 2
     *   len:   off 8, size 8, align 8
     *   crc:   off 16, size 4, align 4
     *   total: size 24, align 8
     */
    header = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
    header->kind = MB_ITEM_STRUCT;
    header->name = mb_str_from_cstr("Header");
    header->field_count = 4u;
    header->fields = (MbFieldDecl *)mb_arena_alloc_array(&arena, 4u, sizeof(MbFieldDecl), 8u);
    header->fields[0].name = mb_str_from_cstr("tag");
    header->fields[0].ty = ty_prim(&arena, MB_PRIM_U8);
    header->fields[1].name = mb_str_from_cstr("flags");
    header->fields[1].ty = ty_prim(&arena, MB_PRIM_U16);
    header->fields[2].name = mb_str_from_cstr("len");
    header->fields[2].ty = ty_prim(&arena, MB_PRIM_U64);
    header->fields[3].name = mb_str_from_cstr("crc");
    header->fields[3].ty = ty_prim(&arena, MB_PRIM_U32);

    CHECK(mb_const_env_register_struct_layout(&env, header), "register Header layout");

    /* Direct API checks */
    CHECK(mb_const_size_of(&env, ty_named(&arena, "Header"), &val) && val == 24u, "size_of<Header> == 24");
    CHECK(mb_const_align_of(&env, ty_named(&arena, "Header"), &val) && val == 8u, "align_of<Header> == 8");
    CHECK(mb_const_offset_of(&env, ty_named(&arena, "Header"), mb_str_from_cstr("tag"), &val) && val == 0u, "offset(tag) == 0");
    CHECK(mb_const_offset_of(&env, ty_named(&arena, "Header"), mb_str_from_cstr("flags"), &val) && val == 2u, "offset(flags) == 2");
    CHECK(mb_const_offset_of(&env, ty_named(&arena, "Header"), mb_str_from_cstr("len"), &val) && val == 8u, "offset(len) == 8");
    CHECK(mb_const_offset_of(&env, ty_named(&arena, "Header"), mb_str_from_cstr("crc"), &val) && val == 16u, "offset(crc) == 16");

    /* Fat pointer (&str) vs thin pointer (&u8) */
    CHECK(mb_const_size_of(&env, ty_ref(&arena, ty_prim(&arena, MB_PRIM_STR), false), &val) && val == 16u, "size_of<&str> == 16");
    CHECK(mb_const_size_of(&env, ty_ref(&arena, ty_prim(&arena, MB_PRIM_U8), false), &val) && val == 8u, "size_of<&u8> == 8");

    /* Evaluated through const expressions: size_of::<Header>() + offset_of!(Header, len) */
    {
        MbExpr *sz_callee = ex_ident(&arena, "size_of");
        MbExpr *al_callee = ex_ident(&arena, "align_of");
        MbExpr *of_callee = ex_ident(&arena, "__mb_offset_of");
        MbExpr *of_args[1];
        MbExpr *sz_call;
        MbExpr *al_call;
        MbExpr *of_call;
        MbExpr *sum_expr;

        sz_callee->type_arg_count = 1u;
        sz_callee->type_args = (MbType **)mb_arena_alloc_array(&arena, 1u, sizeof(MbType *), 8u);
        sz_callee->type_args[0] = ty_named(&arena, "Header");

        al_callee->type_arg_count = 1u;
        al_callee->type_args = (MbType **)mb_arena_alloc_array(&arena, 1u, sizeof(MbType *), 8u);
        al_callee->type_args[0] = ty_named(&arena, "Header");

        of_callee->type_arg_count = 1u;
        of_callee->type_args = (MbType **)mb_arena_alloc_array(&arena, 1u, sizeof(MbType *), 8u);
        of_callee->type_args[0] = ty_named(&arena, "Header");
        of_args[0] = ex_str(&arena, "crc");

        sz_call = ex_call(&arena, sz_callee, NULL, 0u);
        al_call = ex_call(&arena, al_callee, NULL, 0u);
        of_call = ex_call(&arena, of_callee, of_args, 1u);

        /* 24 + 8 + 16 == 48 */
        sum_expr = ex_bin(&arena, MB_BIN_ADD, ex_bin(&arena, MB_BIN_ADD, sz_call, al_call), of_call);
        CHECK(mb_const_eval_expr(&env, sum_expr, &out) && mb_cval_as_u64(&out, &val) && val == 48u,
              "size_of + align_of + offset_of == 48");
    }

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 5: Const generic parameter binding, array length eval & deterministic mangling
 *   struct ArrayVec<T, const N: usize> { data: [T; N], len: usize }
 *   ArrayVec<u32, 16> -> "ArrayVec__u32__c16"
 *   [T; N + 1] under <T=u32, N=16> -> [u32; 17]
 * ========================================================================= */

static void test_const_generics_and_mangling(void) {
    MbArena arena;
    MbConstEnv env;
    MbItem *array_vec;
    MbGenericArg args1[2];
    MbGenericArg args2[2];
    MbStr mangled1;
    MbStr mangled2;
    MbTypeLayout layout1;
    MbTypeLayout layout2;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* struct ArrayVec<T, const N: usize> { data: [T; N], len: usize } */
    array_vec = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
    array_vec->kind = MB_ITEM_STRUCT;
    array_vec->name = mb_str_from_cstr("ArrayVec");
    array_vec->generic_count = 2u;
    array_vec->generics = (MbGenericParam *)mb_arena_alloc_array(&arena, 2u, sizeof(MbGenericParam), 8u);
    array_vec->generics[0].name = mb_str_from_cstr("T");
    array_vec->generics[1].name = mb_str_from_cstr("N");
    array_vec->field_count = 2u;
    array_vec->fields = (MbFieldDecl *)mb_arena_alloc_array(&arena, 2u, sizeof(MbFieldDecl), 8u);
    array_vec->fields[0].name = mb_str_from_cstr("data");
    array_vec->fields[0].ty = ty_array_const(&arena, ty_param(&arena, "T"), "N");
    array_vec->fields[1].name = mb_str_from_cstr("len");
    array_vec->fields[1].ty = ty_prim(&arena, MB_PRIM_USIZE);

    /* Instantiate ArrayVec<u32, 16> */
    args1[0] = mb_garg_type(ty_prim(&arena, MB_PRIM_U32));
    args1[1] = mb_garg_const(mb_cval_u64(16u, MB_PRIM_USIZE));

    CHECK(mb_const_instantiate_struct(&env, array_vec, args1, 2u, &mangled1, &layout1),
          "instantiate ArrayVec<u32, 16>");
    CHECK(mb_str_eq_cstr(mangled1, "ArrayVec__u32__c16"), "mangled key == ArrayVec__u32__c16");
    CHECK(is_valid_c99_ident(mangled1), "ArrayVec__u32__c16 is valid C99 ident");
    CHECK(layout1.size == 72u && layout1.align == 8u, "ArrayVec<u32, 16>: size 72, align 8");
    CHECK(layout1.field_count == 2u && layout1.fields[0].offset == 0u && layout1.fields[1].offset == 64u,
          "ArrayVec<u32, 16> offsets: data=0, len=64");

    /* Re-instantiating identical args hits mono cache deterministically */
    CHECK(mb_const_instantiate_struct(&env, array_vec, args1, 2u, &mangled2, &layout2),
          "re-instantiate ArrayVec<u32, 16>");
    CHECK(mb_str_eq(mangled1, mangled2) && env.mono_count == 1u, "mono table deduplicated");

    /* Instantiate ArrayVec<u8, 8> -> ArrayVec__u8__c8 (size 16, align 8) */
    args2[0] = mb_garg_type(ty_prim(&arena, MB_PRIM_U8));
    args2[1] = mb_garg_const(mb_cval_u64(8u, MB_PRIM_USIZE));
    CHECK(mb_const_instantiate_struct(&env, array_vec, args2, 2u, &mangled2, &layout2),
          "instantiate ArrayVec<u8, 8>");
    CHECK(mb_str_eq_cstr(mangled2, "ArrayVec__u8__c8"), "mangled key == ArrayVec__u8__c8");
    CHECK(layout2.size == 16u && layout2.align == 8u && env.mono_count == 2u,
          "ArrayVec<u8, 8>: size 16, align 8");

    /* Const generic expression array type: [T; N + 1] with T=u32, N=16 -> [u32; 17] */
    {
        MbTypeBinding tb;
        MbConstBinding cb;
        MbExpr *len_expr;
        MbType *inst_arr = NULL;
        uint64_t arr_sz = 0u;

        tb.name = mb_str_from_cstr("T");
        tb.ty = ty_prim(&arena, MB_PRIM_U32);
        cb.name = mb_str_from_cstr("N");
        cb.val = mb_cval_u64(16u, MB_PRIM_USIZE);

        CHECK(mb_const_env_push_generic_scope(&env, &tb, 1u, &cb, 1u), "push generic scope");
        len_expr = ex_bin(&arena, MB_BIN_ADD, ex_ident(&arena, "N"), ex_int(&arena, 1u, MB_PRIM_NONE));
        CHECK(mb_const_instantiate_array_type(&env, ty_param(&arena, "T"), len_expr, &inst_arr),
              "instantiate [T; N + 1]");
        CHECK(inst_arr != NULL && inst_arr->kind == MB_TY_ARRAY && inst_arr->array_len == 17u,
              "[T; N + 1] has concrete length 17");
        CHECK(inst_arr->inner->kind == MB_TY_PRIM && inst_arr->inner->prim == MB_PRIM_U32,
              "[T; N + 1] elem substituted to u32");
        CHECK(mb_const_size_of(&env, inst_arr, &arr_sz) && arr_sz == 68u, "size_of<[u32; 17]> == 68");
        mb_const_env_pop_generic_scope(&env);
    }

    /* Deterministic mangling across negative ints, bools, chars, strings, arrays */
    {
        MbGenericArg mixed[5];
        MbStr key;
        mixed[0] = mb_garg_const(mb_cval_i64(-7, MB_PRIM_I32));
        mixed[1] = mb_garg_const(mb_cval_bool(true));
        mixed[2] = mb_garg_const(mb_cval_char((uint32_t)'A'));
        mixed[3] = mb_garg_type(ty_array_fixed(&arena, ty_prim(&arena, MB_PRIM_U8), 4u));
        mixed[4] = mb_garg_const(mb_cval_str(mb_str_from_cstr("hi")));
        key = mb_const_mangle_inst_key(&env, mb_str_from_cstr("Packet"), mixed, 5u);
        CHECK(mb_str_eq_cstr(key, "Packet__cn7__ctrue__cch41__arr4_u8__cstr2_6869"),
              "deterministic mangling of mixed type+const generic args");
        CHECK(is_valid_c99_ident(key), "mixed mangled key is valid C99 identifier");
    }

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

/* =========================================================================
 * Test 6: Fuel-limit on infinite const fn loop, recursion limit,
 *         division-by-zero, shift overflow, OOB index, immutable assign (zero UB!)
 * ========================================================================= */

static void test_diagnostics_fuel_and_errors(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;

    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);

    /* 1. Infinite loop in const fn hits step fuel budget cleanly */
    {
        MbItem *spin = make_const_fn(
            &arena,
            "spin_forever",
            NULL,
            0u,
            ty_prim(&arena, MB_PRIM_U64),
            ex_loop(&arena, ex_block(&arena, NULL, 0u, NULL))
        );
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("spin_forever"), spin);
        mb_const_env_set_fuel_limit(&env, 500u);
        mb_const_env_reset_fuel(&env);
        mb_const_env_clear_err(&env);

        CHECK(!mb_const_eval_fn_call(&env, mb_str_from_cstr("spin_forever"), NULL, 0u, &out),
              "infinite const fn fails");
        CHECK(env.last_err.kind == MB_CERR_FUEL_EXHAUSTED, "infinite loop -> MB_CERR_FUEL_EXHAUSTED");
        CHECK(env.fuel_used == 500u, "fuel_used hit exact limit 500");
        CHECK(strlen(env.last_err.message) > 0u, "fuel error has diagnostic message");
    }

    /* 2. Infinite recursion hits call-depth limit cleanly */
    {
        MbParam p;
        MbExpr *rargs[1];
        MbItem *boom;

        memset(&p, 0, sizeof(p));
        p.name = mb_str_from_cstr("n");
        p.ty = ty_prim(&arena, MB_PRIM_U64);
        rargs[0] = ex_bin(&arena, MB_BIN_ADD, ex_ident(&arena, "n"), ex_int(&arena, 1u, MB_PRIM_NONE));
        boom = make_const_fn(
            &arena,
            "boom",
            &p,
            1u,
            ty_prim(&arena, MB_PRIM_U64),
            ex_call(&arena, ex_ident(&arena, "boom"), rargs, 1u)
        );
        (void)mb_const_env_register_fn(&env, mb_str_from_cstr("boom"), boom);
        mb_const_env_set_fuel_limit(&env, 100000u);
        mb_const_env_set_max_call_depth(&env, 32u);
        mb_const_env_reset_fuel(&env);
        mb_const_env_clear_err(&env);

        {
            MbConstVal arg = mb_cval_u64(0u, MB_PRIM_U64);
            CHECK(!mb_const_eval_fn_call(&env, mb_str_from_cstr("boom"), &arg, 1u, &out),
                  "unbounded recursion fails");
            CHECK(env.last_err.kind == MB_CERR_RECURSION_LIMIT, "recursion -> MB_CERR_RECURSION_LIMIT");
        }
    }

    /* 3. Division & remainder by zero (unsigned, signed, u128) — zero UB! */
    {
        MbExpr *d1 = ex_bin(&arena, MB_BIN_DIV, ex_int(&arena, 42u, MB_PRIM_U64), ex_int(&arena, 0u, MB_PRIM_U64));
        MbExpr *d2 = ex_bin(
            &arena,
            MB_BIN_REM,
            ex_int(&arena, 100u, MB_PRIM_I64),
            ex_bin(&arena, MB_BIN_SUB, ex_int(&arena, 5u, MB_PRIM_I64), ex_int(&arena, 5u, MB_PRIM_I64))
        );
        MbExpr *d3 = ex_bin(&arena, MB_BIN_DIV, ex_int(&arena, 99u, MB_PRIM_U128), ex_int(&arena, 0u, MB_PRIM_U128));

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, d1, &out) && env.last_err.kind == MB_CERR_DIV_BY_ZERO,
              "42u64 / 0 -> MB_CERR_DIV_BY_ZERO");

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, d2, &out) && env.last_err.kind == MB_CERR_DIV_BY_ZERO,
              "100i64 % (5 - 5) -> MB_CERR_DIV_BY_ZERO");

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, d3, &out) && env.last_err.kind == MB_CERR_DIV_BY_ZERO,
              "99u128 / 0 -> MB_CERR_DIV_BY_ZERO");
    }

    /* 4. Shift overflow: 1u32 << 32 -> MB_CERR_SHIFT_OVERFLOW */
    {
        MbExpr *sh = ex_bin(&arena, MB_BIN_SHL, ex_int(&arena, 1u, MB_PRIM_U32), ex_int(&arena, 32u, MB_PRIM_U32));
        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, sh, &out) && env.last_err.kind == MB_CERR_SHIFT_OVERFLOW,
              "1u32 << 32 -> MB_CERR_SHIFT_OVERFLOW");
    }

    /* 5. Negative array length fails cleanly */
    {
        uint64_t len = 0u;
        MbExpr *neg = ex_un(&arena, MB_UN_NEG, ex_int(&arena, 4u, MB_PRIM_I64));
        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_array_len(&env, neg, &len) && env.last_err.kind == MB_CERR_NEGATIVE_ARRAY_LEN,
              "negative array length -> MB_CERR_NEGATIVE_ARRAY_LEN");
    }

    /* 6. Immutable local reassignment fails cleanly */
    {
        MbStmt *stmts[2];
        MbExpr *blk;
        stmts[0] = st_let(&arena, "x", false, ty_prim(&arena, MB_PRIM_U64), ex_int(&arena, 1u, MB_PRIM_U64));
        stmts[1] = st_expr(&arena, ex_bin(&arena, MB_BIN_ASSIGN, ex_ident(&arena, "x"), ex_int(&arena, 2u, MB_PRIM_U64)));
        blk = ex_block(&arena, stmts, 2u, ex_ident(&arena, "x"));

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, blk, &out) && env.last_err.kind == MB_CERR_IMMUTABLE_ASSIGN,
              "immutable assign -> MB_CERR_IMMUTABLE_ASSIGN");
    }

    /* 7. Array index out-of-bounds fails cleanly */
    {
        MbExpr *arr = (MbExpr *)mb_arena_alloc(&arena, sizeof(MbExpr), 8u);
        MbExpr *idx_e;
        arr->kind = MB_EXPR_ARRAY_LIT;
        arr->elem_count = 2u;
        arr->elems = (MbExpr **)mb_arena_alloc_array(&arena, 2u, sizeof(MbExpr *), 8u);
        arr->elems[0] = ex_int(&arena, 1u, MB_PRIM_U64);
        arr->elems[1] = ex_int(&arena, 2u, MB_PRIM_U64);
        idx_e = ex_index(&arena, arr, ex_int(&arena, 5u, MB_PRIM_USIZE));

        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, idx_e, &out) && env.last_err.kind == MB_CERR_INDEX_OUT_OF_BOUNDS,
              "array[5] on len 2 -> MB_CERR_INDEX_OUT_OF_BOUNDS");
    }

    /* 8. Signed INT64_MIN / -1 fails with MB_CERR_OVERFLOW (zero UB!) */
    {
        MbExpr *min_div = ex_bin(
            &arena,
            MB_BIN_DIV,
            ex_path2(&arena, "i64", "MIN"),
            ex_un(&arena, MB_UN_NEG, ex_int(&arena, 1u, MB_PRIM_I64))
        );
        mb_const_env_clear_err(&env);
        CHECK(!mb_const_eval_expr(&env, min_div, &out) && env.last_err.kind == MB_CERR_OVERFLOW,
              "i64::MIN / -1 -> MB_CERR_OVERFLOW");
    }

    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

static bool cval_bytes_eq(const MbConstVal *val, const char *expected) {
    size_t len = strlen(expected);
    size_t i;
    if (val == NULL || val->kind != MB_CVAL_ARRAY || val->v.arr.len != len) {
        return false;
    }
    for (i = 0u; i < len; ++i) {
        uint64_t byte = 0u;
        const MbConstVal *elem = &val->v.arr.elems[i];
        if (elem->int_prim != MB_PRIM_U8 || !mb_cval_as_u64(elem, &byte) ||
            byte != (uint64_t)(unsigned char)expected[i]) {
            return false;
        }
    }
    return true;
}

static void test_const_text_views(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;
    MbExpr *text;
    MbExpr *args[1];
    MbExpr *trim;
    uint64_t offset;
    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);
    text = ex_str(&arena, "a\xe2\x82\xacz");
    args[0] = ex_int(&arena, 2u, MB_PRIM_USIZE);
    CHECK(mb_const_eval_expr(&env, ex_method(&arena, text, "floor_char_boundary", args, 1u), &out) &&
          mb_cval_as_u64(&out, &offset) && offset == 1u, "UTF-8 floor inside a three-byte scalar");
    CHECK(mb_const_eval_expr(&env, ex_method(&arena, text, "ceil_char_boundary", args, 1u), &out) &&
          mb_cval_as_u64(&out, &offset) && offset == 4u, "UTF-8 ceiling inside a three-byte scalar");
    text = ex_str(&arena, "\f\v\n");
    trim = ex_method(&arena, text, "trim_ascii", NULL, 0u);
    CHECK(mb_const_eval_expr(&env, trim, &out) && out.kind == MB_CVAL_STR &&
          mb_str_eq_cstr(out.v.str, "\v"), "trim_ascii preserves vertical tab");
    trim = ex_method(&arena, ex_method(&arena, text, "as_bytes", NULL, 0u), "trim_ascii_end", NULL, 0u);
    CHECK(mb_const_eval_expr(&env, trim, &out) && cval_bytes_eq(&out, "\f\v"),
          "byte trim_ascii_end preserves leading form feed");
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

static void test_reverse_chunks(void) {
    MbArena arena;
    MbConstEnv env;
    MbConstVal out;
    MbExpr *bytes;
    MbExpr *split;
    mb_arena_init(&arena, 65536u);
    mb_const_env_init(&env, &arena, NULL);
    bytes = ex_method(&arena, ex_str(&arena, "abcde"), "as_bytes", NULL, 0u);
    split = ex_method(&arena, bytes, "as_rchunks", NULL, 0u);
    split->rt_method = MB_RT_SLICE_AS_CHUNKS;
    split->resolved_array_len = 2u;
    if (mb_const_eval_expr(&env, split, &out) && out.kind == MB_CVAL_STRUCT &&
        out.v.st.is_tuple && out.v.st.field_count == 2u) {
        const MbConstVal *prefix = out.v.st.fields[0].val;
        const MbConstVal *chunks = out.v.st.fields[1].val;
        CHECK(cval_bytes_eq(prefix, "a"),
              "as_rchunks leaves the short prefix at the front");
        CHECK(chunks->kind == MB_CVAL_ARRAY && chunks->v.arr.len == 2u &&
              cval_bytes_eq(&chunks->v.arr.elems[0], "bc") &&
              cval_bytes_eq(&chunks->v.arr.elems[1], "de"),
              "as_rchunks preserves the order of complete chunks");
    } else {
        CHECK(false, "as_rchunks produces a pair");
    }
    split->resolved_array_len = 0u;
    mb_const_env_clear_err(&env);
    CHECK(!mb_const_eval_expr(&env, split, &out) && env.last_err.kind == MB_CERR_INDEX_OUT_OF_BOUNDS,
          "as_rchunks rejects zero width before division");
    env.max_array_elems = 1u;
    split->resolved_array_len = 2u;
    mb_const_env_clear_err(&env);
    CHECK(!mb_const_eval_expr(&env, split, &out) && env.last_err.kind == MB_CERR_LIMIT_EXCEEDED,
          "as_rchunks bounds materialized chunks even for byte strings");
    mb_const_env_clear_err(&env);
    bytes = ex_str(&arena, "ab");
    bytes->kind = MB_EXPR_BYTE_STR;
    CHECK(!mb_const_eval_expr(&env, ex_method(&arena, bytes, "each_ref", NULL, 0u), &out) &&
          env.last_err.kind == MB_CERR_LIMIT_EXCEEDED, "each_ref bounds materialized byte references");
    mb_const_env_free(&env);
    mb_arena_free_all(&arena);
}

int main(void) {
    test_const_text_views();
    test_reverse_chunks();
    test_multilevel_const_and_align_up();
    test_const_fn_loops_recursion_match();
    test_i128_u128_casts_and_arith();
    test_layout_queries();
    test_const_generics_and_mangling();
    test_diagnostics_fuel_and_errors();

    if (g_tests_failed > 0) {
        (void)fprintf(stderr, "test_const_eval: %d/%d checks FAILED\n", g_tests_failed, g_tests_run);
        return 1;
    }
    (void)printf("test_const_eval: PASS (%d/%d checks)\n", g_tests_run, g_tests_run);
    return 0;
}
