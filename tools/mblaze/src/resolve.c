#include "resolve.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbLocal {
    MbStr name;
    MbType *ty;
    bool is_mut;
    bool is_using;
    uint32_t depth;
} MbLocal;

typedef struct MbResolver {
    MbArena *arena;
    const char *filename;
    MbResolvedProgram *prog;
    FILE *err_out;
    bool had_error;

    MbLocal *locals;
    size_t local_len;
    size_t local_cap;
    uint32_t scope_depth;
    uint32_t loop_depth;

    MbItem *cur_fn;
    MbStr cur_impl_type;
} MbResolver;

static int mb_str_print_len(MbStr s) {
    if (s.len > 1000000u) {
        return 1000000;
    }
    return (int)s.len;
}

static void r_error(MbResolver *r, MbSpan sp, const char *msg) {
    if (r->had_error) {
        return;
    }
    r->had_error = true;
    if (r->err_out != NULL) {
        (void)fprintf(r->err_out, "%s:%lu:%lu: resolve error: %s\n",
                      r->filename != NULL ? r->filename : "<input>",
                      (unsigned long)sp.line,
                      (unsigned long)sp.col,
                      msg);
    }
}

static void r_error_sym(MbResolver *r, MbSpan sp, const char *prefix, MbStr sym) {
    if (r->had_error) {
        return;
    }
    r->had_error = true;
    if (r->err_out != NULL) {
        (void)fprintf(r->err_out, "%s:%lu:%lu: resolve error: %s '%.*s'\n",
                      r->filename != NULL ? r->filename : "<input>",
                      (unsigned long)sp.line,
                      (unsigned long)sp.col,
                      prefix,
                      mb_str_print_len(sym),
                      sym.ptr != NULL ? sym.ptr : "");
    }
}

static void r_error_sym2(MbResolver *r, MbSpan sp, const char *p1, MbStr s1, const char *p2, MbStr s2) {
    if (r->had_error) {
        return;
    }
    r->had_error = true;
    if (r->err_out != NULL) {
        (void)fprintf(r->err_out, "%s:%lu:%lu: resolve error: %s '%.*s' %s '%.*s'\n",
                      r->filename != NULL ? r->filename : "<input>",
                      (unsigned long)sp.line,
                      (unsigned long)sp.col,
                      p1,
                      mb_str_print_len(s1), s1.ptr != NULL ? s1.ptr : "",
                      p2,
                      mb_str_print_len(s2), s2.ptr != NULL ? s2.ptr : "");
    }
}

bool mb_prim_is_signed(MbPrimKind p) {
    return p == MB_PRIM_I8 || p == MB_PRIM_I16 || p == MB_PRIM_I32 ||
           p == MB_PRIM_I64 || p == MB_PRIM_ISIZE;
}

bool mb_prim_is_unsigned(MbPrimKind p) {
    return p == MB_PRIM_U8 || p == MB_PRIM_U16 || p == MB_PRIM_U32 ||
           p == MB_PRIM_U64 || p == MB_PRIM_USIZE;
}

bool mb_prim_is_int(MbPrimKind p) {
    return mb_prim_is_signed(p) || mb_prim_is_unsigned(p);
}

bool mb_type_is_unit(const MbType *ty) {
    return ty == NULL || (ty->kind == MB_TY_PRIM && ty->prim == MB_PRIM_UNIT);
}

bool mb_type_eq(const MbType *a, const MbType *b) {
    if (a == b) {
        return true;
    }
    if (mb_type_is_unit(a) && mb_type_is_unit(b)) {
        return true;
    }
    if (a == NULL || b == NULL) {
        return false;
    }
    if (a->kind != b->kind) {
        return false;
    }
    switch (a->kind) {
        case MB_TY_PRIM:
            return a->prim == b->prim;
        case MB_TY_NAMED:
            return mb_str_eq(a->name, b->name);
        case MB_TY_REF:
            return a->is_mut == b->is_mut && mb_type_eq(a->inner, b->inner);
        case MB_TY_SLICE:
            return a->is_mut == b->is_mut && mb_type_eq(a->inner, b->inner);
        case MB_TY_ARRAY:
            return a->array_len == b->array_len && mb_type_eq(a->inner, b->inner);
    }
    return false;
}

/* Allow &mut T -> &T and &mut [T] -> &[T] coercion in read-only positions */
static bool mb_type_compat(const MbType *expected, const MbType *actual) {
    if (mb_type_eq(expected, actual)) {
        return true;
    }
    if (expected == NULL || actual == NULL) {
        return false;
    }
    if (expected->kind == MB_TY_REF && actual->kind == MB_TY_REF &&
        !expected->is_mut && actual->is_mut) {
        return mb_type_eq(expected->inner, actual->inner);
    }
    if (expected->kind == MB_TY_SLICE && actual->kind == MB_TY_SLICE &&
        !expected->is_mut && actual->is_mut) {
        return mb_type_eq(expected->inner, actual->inner);
    }
    return false;
}

static MbType *make_prim_ty(MbResolver *r, MbPrimKind prim, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_PRIM;
    t->prim = prim;
    t->span = sp;
    t->resolved_sym_idx = -1;
    return t;
}

static MbType *make_named_ty(MbResolver *r, MbStr name, int32_t sym_idx, bool is_enum, bool is_bump, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_NAMED;
    t->name = name;
    t->span = sp;
    t->resolved_sym_idx = sym_idx;
    t->is_enum_ty = is_enum;
    t->is_builtin_bump = is_bump;
    return t;
}

static MbType *make_ref_ty(MbResolver *r, MbType *inner, bool is_mut, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_REF;
    t->is_mut = is_mut;
    t->inner = inner;
    t->span = sp;
    t->resolved_sym_idx = -1;
    return t;
}

static MbType *make_slice_ty(MbResolver *r, MbType *elem, bool is_mut, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_SLICE;
    t->is_mut = is_mut;
    t->inner = elem;
    t->span = sp;
    t->resolved_sym_idx = -1;
    return t;
}

static MbType *make_array_ty(MbResolver *r, MbType *elem, uint64_t len, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_ARRAY;
    t->inner = elem;
    t->array_len = len;
    t->span = sp;
    t->resolved_sym_idx = -1;
    return t;
}

static int32_t find_struct(const MbResolvedProgram *prog, MbStr name) {
    size_t i;
    for (i = 0u; i < prog->struct_count; i += 1u) {
        if (mb_str_eq(prog->structs[i]->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_enum(const MbResolvedProgram *prog, MbStr name) {
    size_t i;
    for (i = 0u; i < prog->enum_count; i += 1u) {
        if (mb_str_eq(prog->enums[i]->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_const(const MbResolvedProgram *prog, MbStr name) {
    size_t i;
    for (i = 0u; i < prog->const_count; i += 1u) {
        if (mb_str_eq(prog->consts[i]->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_free_fn(const MbResolvedProgram *prog, MbStr name) {
    size_t i;
    for (i = 0u; i < prog->fn_count; i += 1u) {
        if (prog->fns[i]->impl_type.len == 0u && mb_str_eq(prog->fns[i]->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_method(const MbResolvedProgram *prog, MbStr type_name, MbStr method_name) {
    size_t i;
    for (i = 0u; i < prog->fn_count; i += 1u) {
        if (mb_str_eq(prog->fns[i]->impl_type, type_name) &&
            mb_str_eq(prog->fns[i]->name, method_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_struct_field(const MbItem *st, MbStr name) {
    size_t i;
    for (i = 0u; i < st->field_count; i += 1u) {
        if (mb_str_eq(st->fields[i].name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_enum_variant(const MbItem *en, MbStr name) {
    size_t i;
    for (i = 0u; i < en->variant_count; i += 1u) {
        if (mb_str_eq(en->variants[i].name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static bool push_local(MbResolver *r, MbStr name, MbType *ty, bool is_mut, bool is_using) {
    if (r->local_len == r->local_cap) {
        size_t new_cap;
        MbLocal *nl;
        if (r->local_cap > SIZE_MAX / 2u) {
            return false;
        }
        new_cap = (r->local_cap == 0u) ? 32u : r->local_cap * 2u;
        if (new_cap > SIZE_MAX / sizeof(MbLocal)) {
            return false;
        }
        nl = (MbLocal *)realloc(r->locals, new_cap * sizeof(MbLocal));
        if (nl == NULL) {
            return false;
        }
        r->locals = nl;
        r->local_cap = new_cap;
    }
    r->locals[r->local_len].name = name;
    r->locals[r->local_len].ty = ty;
    r->locals[r->local_len].is_mut = is_mut;
    r->locals[r->local_len].is_using = is_using;
    r->locals[r->local_len].depth = r->scope_depth;
    r->local_len += 1u;
    return true;
}

static void pop_scope(MbResolver *r) {
    while (r->local_len > 0u && r->locals[r->local_len - 1u].depth == r->scope_depth) {
        r->local_len -= 1u;
    }
    if (r->scope_depth > 0u) {
        r->scope_depth -= 1u;
    }
}

static const MbLocal *find_local(const MbResolver *r, MbStr name) {
    size_t i = r->local_len;
    while (i > 0u) {
        i -= 1u;
        if (mb_str_eq(r->locals[i].name, name)) {
            return &r->locals[i];
        }
    }
    return NULL;
}

static bool eval_const_u64(MbResolver *r, const MbExpr *e, uint64_t *out) {
    if (e == NULL) {
        return false;
    }
    if (e->kind == MB_EXPR_INT) {
        *out = e->int_val;
        return true;
    }
    if (e->kind == MB_EXPR_IDENT) {
        int32_t ci = find_const(r->prog, e->name);
        if (ci >= 0 && r->prog->consts[ci]->has_resolved_const_int) {
            *out = r->prog->consts[ci]->resolved_const_u64;
            return true;
        }
        return false;
    }
    if (e->kind == MB_EXPR_BINARY) {
        uint64_t l = 0u;
        uint64_t rv = 0u;
        if (!eval_const_u64(r, e->lhs, &l) || !eval_const_u64(r, e->rhs, &rv)) {
            return false;
        }
        switch (e->bin_op) {
            case MB_BIN_ADD:
                if (l > UINT64_MAX - rv) { return false; }
                *out = l + rv;
                return true;
            case MB_BIN_SUB:
                if (l < rv) { return false; }
                *out = l - rv;
                return true;
            case MB_BIN_MUL:
                if (rv != 0u && l > UINT64_MAX / rv) { return false; }
                *out = l * rv;
                return true;
            case MB_BIN_DIV:
                if (rv == 0u) { return false; }
                *out = l / rv;
                return true;
            default:
                return false;
        }
    }
    return false;
}

static bool resolve_type(MbResolver *r, MbType *ty, MbStr self_type) {
    if (ty == NULL) {
        return true;
    }
    switch (ty->kind) {
        case MB_TY_PRIM:
            return true;
        case MB_TY_NAMED: {
            if (mb_str_eq_cstr(ty->name, "Self")) {
                if (self_type.len == 0u) {
                    r_error(r, ty->span, "'Self' is only valid inside an 'impl' block");
                    return false;
                }
                ty->name = self_type;
            }
            if (mb_str_eq_cstr(ty->name, "MbBumpAlloc")) {
                ty->is_builtin_bump = true;
                ty->resolved_sym_idx = -2;
                ty->is_enum_ty = false;
                return true;
            }
            {
                int32_t si = find_struct(r->prog, ty->name);
                if (si >= 0) {
                    ty->resolved_sym_idx = si;
                    ty->is_enum_ty = false;
                    return true;
                }
            }
            {
                int32_t ei = find_enum(r->prog, ty->name);
                if (ei >= 0) {
                    ty->resolved_sym_idx = ei;
                    ty->is_enum_ty = true;
                    return true;
                }
            }
            r_error_sym(r, ty->span, "unknown type", ty->name);
            return false;
        }
        case MB_TY_REF:
        case MB_TY_SLICE:
            return resolve_type(r, ty->inner, self_type);
        case MB_TY_ARRAY:
            if (!resolve_type(r, ty->inner, self_type)) {
                return false;
            }
            if (ty->array_len_const.len > 0u) {
                int32_t ci = find_const(r->prog, ty->array_len_const);
                if (ci < 0 || !r->prog->consts[ci]->has_resolved_const_int) {
                    r_error_sym(r, ty->span, "unknown or non-constant array length", ty->array_len_const);
                    return false;
                }
                ty->array_len = r->prog->consts[ci]->resolved_const_u64;
            }
            if (ty->array_len == 0u) {
                r_error(r, ty->span, "zero-length arrays are not permitted in ISO C99 Stage-0");
                return false;
            }
            return true;
    }
    return false;
}

static bool resolve_using_for_call(MbResolver *r, MbExpr *call_expr, const MbItem *callee) {
    size_t i;
    if (callee->using_count == 0u) {
        return true;
    }
    call_expr->resolved_using_args = (MbUsingArg *)mb_arena_alloc_array(
        r->arena, callee->using_count, sizeof(MbUsingArg), 8u);
    call_expr->resolved_using_arg_count = callee->using_count;

    for (i = 0u; i < callee->using_count; i += 1u) {
        const MbUsingParam *req = &callee->usings[i];
        const MbLocal *matched = NULL;
        bool take_addr = false;
        size_t j;

        /* 1. Exact name + type match among active `using` params */
        for (j = r->local_len; j > 0u; ) {
            const MbLocal *loc;
            j -= 1u;
            loc = &r->locals[j];
            if (!loc->is_using) {
                continue;
            }
            if (mb_str_eq(loc->name, req->name) && mb_type_compat(req->ty, loc->ty)) {
                matched = loc;
                take_addr = false;
                break;
            }
        }

        /* 2. Type-only match among active `using` params */
        if (matched == NULL) {
            for (j = r->local_len; j > 0u; ) {
                const MbLocal *loc;
                j -= 1u;
                loc = &r->locals[j];
                if (!loc->is_using) {
                    continue;
                }
                if (mb_type_compat(req->ty, loc->ty)) {
                    matched = loc;
                    take_addr = false;
                    break;
                }
            }
        }

        /* 3. Lexical local variable matching capability name (or value T -> &T / &mut T) */
        if (matched == NULL) {
            const MbLocal *loc = find_local(r, req->name);
            if (loc != NULL) {
                if (mb_type_compat(req->ty, loc->ty)) {
                    matched = loc;
                    take_addr = false;
                } else if (req->ty->kind == MB_TY_REF && mb_type_eq(req->ty->inner, loc->ty)) {
                    if (req->ty->is_mut && !loc->is_mut) {
                        r_error_sym2(r, call_expr->span,
                                     "local capability", loc->name,
                                     "is not 'mut', required by", callee->name);
                        return false;
                    }
                    matched = loc;
                    take_addr = true;
                }
            }
        }

        /* 4. Unique type match among lexical locals (e.g. local `let mut a: MbBumpAlloc = ...`) */
        if (matched == NULL) {
            for (j = r->local_len; j > 0u; ) {
                const MbLocal *loc;
                j -= 1u;
                loc = &r->locals[j];
                if (mb_type_compat(req->ty, loc->ty)) {
                    matched = loc;
                    take_addr = false;
                    break;
                }
                if (req->ty->kind == MB_TY_REF && mb_type_eq(req->ty->inner, loc->ty)) {
                    if (!req->ty->is_mut || loc->is_mut) {
                        matched = loc;
                        take_addr = true;
                        break;
                    }
                }
            }
        }

        if (matched == NULL) {
            r_error_sym2(r, call_expr->span,
                         "missing required 'using' capability", req->name,
                         "in call to", callee->name);
            return false;
        }

        call_expr->resolved_using_args[i].var_name = matched->name;
        call_expr->resolved_using_args[i].take_addr = take_addr;
    }
    return true;
}

static MbType *resolve_expr(MbResolver *r, MbExpr *e, MbType *expected);

static bool is_lvalue_mutable(const MbResolver *r, const MbExpr *e) {
    if (e == NULL) {
        return false;
    }
    switch (e->kind) {
        case MB_EXPR_IDENT: {
            const MbLocal *loc = find_local(r, e->name);
            return loc != NULL && loc->is_mut;
        }
        case MB_EXPR_FIELD: {
            if (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF) {
                return e->lhs->resolved_ty->is_mut;
            }
            return is_lvalue_mutable(r, e->lhs);
        }
        case MB_EXPR_INDEX: {
            if (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_SLICE) {
                return e->lhs->resolved_ty->is_mut;
            }
            return is_lvalue_mutable(r, e->lhs);
        }
        case MB_EXPR_UNARY:
            if (e->un_op == MB_UN_DEREF && e->lhs->resolved_ty != NULL &&
                e->lhs->resolved_ty->kind == MB_TY_REF) {
                return e->lhs->resolved_ty->is_mut;
            }
            return false;
        default:
            return false;
    }
}

static bool is_assign_op(MbBinOp op) {
    return op >= MB_BIN_ASSIGN && op <= MB_BIN_SHR_ASSIGN;
}

static bool resolve_print_expr(MbResolver *r, MbExpr *e) {
    size_t placeholders = 0u;
    size_t i = 0u;
    const char *s = e->print_fmt.ptr;
    size_t n = e->print_fmt.len;

    while (i < n) {
        if (s[i] == '{') {
            if (i + 1u < n && s[i + 1u] == '{') {
                i += 2u;
                continue;
            }
            if (i + 1u < n && s[i + 1u] == '}') {
                placeholders += 1u;
                i += 2u;
                continue;
            }
            r_error(r, e->span, "invalid '{' in print!/println! format string (use '{}' or '{{')");
            return false;
        }
        if (s[i] == '}') {
            if (i + 1u < n && s[i + 1u] == '}') {
                i += 2u;
                continue;
            }
            r_error(r, e->span, "unmatched '}' in print!/println! format string");
            return false;
        }
        i += 1u;
    }

    if (placeholders != e->arg_count) {
        r_error(r, e->span, "print!/println! placeholder count does not match argument count");
        return false;
    }

    for (i = 0u; i < e->arg_count; i += 1u) {
        MbType *at = resolve_expr(r, e->args[i], NULL);
        if (at == NULL) {
            return false;
        }
        if (at->kind == MB_TY_PRIM && (mb_prim_is_int(at->prim) || at->prim == MB_PRIM_BOOL)) {
            continue;
        }
        if (at->kind == MB_TY_REF && at->inner != NULL &&
            at->inner->kind == MB_TY_PRIM && at->inner->prim == MB_PRIM_STR) {
            continue;
        }
        r_error(r, e->args[i]->span, "argument type is not printable in Stage-0 print!/println!");
        return false;
    }

    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
    return true;
}

static MbType *resolve_match(MbResolver *r, MbExpr *e, MbType *expected) {
    MbType *scrut_ty = resolve_expr(r, e->cond, NULL);
    MbType *result_ty = NULL;
    bool *covered = NULL;
    size_t enum_var_count = 0u;
    const MbItem *en = NULL;
    bool seen_wildcard = false;
    bool seen_true = false;
    bool seen_false = false;
    size_t i;

    if (scrut_ty == NULL) {
        return NULL;
    }
    if (e->arm_count == 0u) {
        r_error(r, e->span, "match expression must have at least one arm");
        return NULL;
    }

    if (scrut_ty->kind == MB_TY_NAMED && scrut_ty->is_enum_ty && scrut_ty->resolved_sym_idx >= 0) {
        en = r->prog->enums[scrut_ty->resolved_sym_idx];
        enum_var_count = en->variant_count;
        if (enum_var_count > 0u) {
            covered = (bool *)calloc(enum_var_count, sizeof(bool));
            if (covered == NULL) {
                r_error(r, e->span, "out of memory");
                return NULL;
            }
        }
    }

    for (i = 0u; i < e->arm_count; i += 1u) {
        MbMatchArm *arm = &e->arms[i];
        MbPat *pat = arm->pat;
        MbType *arm_ty;

        r->scope_depth += 1u;

        switch (pat->kind) {
            case MB_PAT_WILDCARD:
                seen_wildcard = true;
                break;
            case MB_PAT_IDENT:
                /* Variable binding covering all values */
                pat->resolved_ident_ty = scrut_ty;
                if (!push_local(r, pat->name, scrut_ty, false, false)) {
                    free(covered);
                    pop_scope(r);
                    r_error(r, pat->span, "out of memory");
                    return NULL;
                }
                seen_wildcard = true;
                break;
            case MB_PAT_BOOL:
                if (scrut_ty->kind != MB_TY_PRIM || scrut_ty->prim != MB_PRIM_BOOL) {
                    free(covered);
                    pop_scope(r);
                    r_error(r, pat->span, "bool pattern does not match scrutinee type");
                    return NULL;
                }
                if (pat->bool_val) { seen_true = true; } else { seen_false = true; }
                break;
            case MB_PAT_INT:
                if (scrut_ty->kind != MB_TY_PRIM || !mb_prim_is_int(scrut_ty->prim)) {
                    free(covered);
                    pop_scope(r);
                    r_error(r, pat->span, "integer pattern does not match scrutinee type");
                    return NULL;
                }
                break;
            case MB_PAT_CHAR:
                if (scrut_ty->kind != MB_TY_PRIM || scrut_ty->prim != MB_PRIM_U8) {
                    free(covered);
                    pop_scope(r);
                    r_error(r, pat->span, "char pattern requires u8 scrutinee");
                    return NULL;
                }
                break;
            case MB_PAT_VARIANT: {
                int32_t vi;
                const MbVariantDecl *vd;
                MbStr eff_enum = pat->enum_name;
                if (en == NULL) {
                    free(covered);
                    pop_scope(r);
                    r_error(r, pat->span, "enum variant pattern used on non-enum scrutinee");
                    return NULL;
                }
                if (mb_str_eq_cstr(eff_enum, "Self")) {
                    eff_enum = r->cur_impl_type;
                }
                if (!mb_str_eq(eff_enum, en->name)) {
                    free(covered);
                    pop_scope(r);
                    r_error_sym2(r, pat->span, "pattern enum", eff_enum, "does not match scrutinee enum", en->name);
                    return NULL;
                }
                vi = find_enum_variant(en, pat->variant_name);
                if (vi < 0) {
                    free(covered);
                    pop_scope(r);
                    r_error_sym2(r, pat->span, "unknown variant", pat->variant_name, "on enum", en->name);
                    return NULL;
                }
                vd = &en->variants[vi];
                if (vd->kind != pat->var_kind) {
                    free(covered);
                    pop_scope(r);
                    r_error_sym(r, pat->span, "variant pattern shape mismatch for", pat->variant_name);
                    return NULL;
                }
                pat->resolved_enum_idx = scrut_ty->resolved_sym_idx;
                pat->resolved_variant_idx = vi;
                if (covered != NULL) {
                    covered[vi] = true;
                }

                if (vd->kind == MB_VAR_TUPLE) {
                    size_t bi;
                    if (pat->tuple_bind_count != vd->tuple_count) {
                        free(covered);
                        pop_scope(r);
                        r_error_sym(r, pat->span, "tuple variant pattern arity mismatch for", pat->variant_name);
                        return NULL;
                    }
                    pat->resolved_bind_tys = (MbType **)mb_arena_alloc_array(
                        r->arena, vd->tuple_count, sizeof(MbType *), 8u);
                    for (bi = 0u; bi < vd->tuple_count; bi += 1u) {
                        pat->resolved_bind_tys[bi] = vd->tuple_tys[bi];
                        if (!mb_str_eq_cstr(pat->tuple_binds[bi], "_")) {
                            if (!push_local(r, pat->tuple_binds[bi], vd->tuple_tys[bi], false, false)) {
                                free(covered);
                                pop_scope(r);
                                r_error(r, pat->span, "out of memory");
                                return NULL;
                            }
                        }
                    }
                } else if (vd->kind == MB_VAR_STRUCT) {
                    size_t fi;
                    pat->resolved_bind_tys = (MbType **)mb_arena_alloc_array(
                        r->arena, pat->field_pat_count, sizeof(MbType *), 8u);
                    for (fi = 0u; fi < pat->field_pat_count; fi += 1u) {
                        size_t k;
                        MbType *fty = NULL;
                        for (k = 0u; k < vd->field_count; k += 1u) {
                            if (mb_str_eq(vd->fields[k].name, pat->field_pats[fi].field_name)) {
                                fty = vd->fields[k].ty;
                                break;
                            }
                        }
                        if (fty == NULL) {
                            free(covered);
                            pop_scope(r);
                            r_error_sym2(r, pat->field_pats[fi].span,
                                         "unknown field", pat->field_pats[fi].field_name,
                                         "in variant", pat->variant_name);
                            return NULL;
                        }
                        pat->resolved_bind_tys[fi] = fty;
                        if (!mb_str_eq_cstr(pat->field_pats[fi].bind_name, "_")) {
                            if (!push_local(r, pat->field_pats[fi].bind_name, fty, false, false)) {
                                free(covered);
                                pop_scope(r);
                                r_error(r, pat->span, "out of memory");
                                return NULL;
                            }
                        }
                    }
                }
                break;
            }
        }

        arm_ty = resolve_expr(r, arm->body, (result_ty != NULL) ? result_ty : expected);
        pop_scope(r);
        if (arm_ty == NULL) {
            free(covered);
            return NULL;
        }
        if (result_ty == NULL) {
            result_ty = arm_ty;
        } else if (!mb_type_compat(result_ty, arm_ty)) {
            if (mb_type_compat(arm_ty, result_ty)) {
                result_ty = arm_ty;
            } else {
                free(covered);
                r_error(r, arm->span, "match arm types do not match");
                return NULL;
            }
        }
    }

    /* Exhaustiveness verification */
    if (!seen_wildcard) {
        if (en != NULL && covered != NULL) {
            for (i = 0u; i < enum_var_count; i += 1u) {
                if (!covered[i]) {
                    MbStr missing = en->variants[i].name;
                    free(covered);
                    r_error_sym2(r, e->span, "non-exhaustive match on enum", en->name, "missing variant", missing);
                    return NULL;
                }
            }
        } else if (scrut_ty->kind == MB_TY_PRIM && scrut_ty->prim == MB_PRIM_BOOL) {
            if (!seen_true || !seen_false) {
                free(covered);
                r_error(r, e->span, "non-exhaustive match on bool");
                return NULL;
            }
        } else {
            free(covered);
            r_error(r, e->span, "non-exhaustive match (add a '_' wildcard arm)");
            return NULL;
        }
    }

    free(covered);
    e->resolved_ty = (result_ty != NULL) ? result_ty : make_prim_ty(r, MB_PRIM_UNIT, e->span);
    return e->resolved_ty;
}

static MbType *resolve_expr(MbResolver *r, MbExpr *e, MbType *expected) {
    if (e == NULL) {
        return NULL;
    }

    switch (e->kind) {
        case MB_EXPR_UNIT:
            e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;

        case MB_EXPR_BOOL:
            e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
            return e->resolved_ty;

        case MB_EXPR_CHAR:
            e->resolved_ty = make_prim_ty(r, MB_PRIM_U8, e->span);
            return e->resolved_ty;

        case MB_EXPR_STR: {
            MbType *str_prim = make_prim_ty(r, MB_PRIM_STR, e->span);
            e->resolved_ty = make_ref_ty(r, str_prim, false, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_INT: {
            MbPrimKind pk = e->int_suffix;
            if (pk == MB_PRIM_NONE) {
                if (expected != NULL && expected->kind == MB_TY_PRIM && mb_prim_is_int(expected->prim)) {
                    pk = expected->prim;
                } else {
                    pk = MB_PRIM_I64;
                }
            }
            e->resolved_ty = make_prim_ty(r, pk, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_IDENT: {
            const MbLocal *loc = find_local(r, e->name);
            if (loc != NULL) {
                e->resolved_ty = loc->ty;
                return e->resolved_ty;
            }
            {
                int32_t ci = find_const(r->prog, e->name);
                if (ci >= 0) {
                    e->resolved_ty = r->prog->consts[ci]->const_ty;
                    return e->resolved_ty;
                }
            }
            r_error_sym(r, e->span, "undefined identifier", e->name);
            return NULL;
        }

        case MB_EXPR_PATH: {
            MbStr base = mb_str_eq_cstr(e->path_base, "Self") ? r->cur_impl_type : e->path_base;
            int32_t ei = find_enum(r->prog, base);
            if (ei >= 0) {
                const MbItem *en = r->prog->enums[ei];
                int32_t vi = find_enum_variant(en, e->path_member);
                if (vi < 0) {
                    r_error_sym2(r, e->span, "unknown variant", e->path_member, "on enum", base);
                    return NULL;
                }
                if (en->variants[vi].kind != MB_VAR_UNIT) {
                    r_error_sym(r, e->span, "non-unit variant used without payload arguments", e->path_member);
                    return NULL;
                }
                e->resolved_enum_idx = ei;
                e->resolved_variant_idx = vi;
                e->resolved_ty = make_named_ty(r, en->name, ei, true, false, e->span);
                return e->resolved_ty;
            }
            r_error_sym2(r, e->span, "unresolved path", base, "::", e->path_member);
            return NULL;
        }

        case MB_EXPR_UNARY: {
            if (e->un_op == MB_UN_NEG) {
                MbType *ot = resolve_expr(r, e->lhs, expected);
                if (ot == NULL) {
                    return NULL;
                }
                if (ot->kind != MB_TY_PRIM || !mb_prim_is_signed(ot->prim)) {
                    r_error(r, e->span, "unary '-' requires a signed integer operand");
                    return NULL;
                }
                e->resolved_ty = ot;
                return ot;
            }
            if (e->un_op == MB_UN_NOT) {
                MbType *ot = resolve_expr(r, e->lhs, expected);
                if (ot == NULL) {
                    return NULL;
                }
                if (ot->kind != MB_TY_PRIM || (ot->prim != MB_PRIM_BOOL && !mb_prim_is_int(ot->prim))) {
                    r_error(r, e->span, "unary '!' requires bool or integer operand");
                    return NULL;
                }
                e->resolved_ty = ot;
                return ot;
            }
            if (e->un_op == MB_UN_DEREF) {
                MbType *ot = resolve_expr(r, e->lhs, NULL);
                if (ot == NULL) {
                    return NULL;
                }
                if (ot->kind != MB_TY_REF) {
                    r_error(r, e->span, "cannot dereference non-reference expression");
                    return NULL;
                }
                e->resolved_ty = ot->inner;
                return e->resolved_ty;
            }
            if (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) {
                bool want_mut = (e->un_op == MB_UN_REF_MUT);
                MbType *inner_exp = (expected != NULL && expected->kind == MB_TY_REF) ? expected->inner : NULL;
                MbType *ot = resolve_expr(r, e->lhs, inner_exp);
                if (ot == NULL) {
                    return NULL;
                }
                if (want_mut && !is_lvalue_mutable(r, e->lhs)) {
                    r_error(r, e->span, "cannot take '&mut' reference of immutable place");
                    return NULL;
                }
                /* Taking &arr or &mut arr when slice expected yields slice */
                if (ot->kind == MB_TY_ARRAY && expected != NULL && expected->kind == MB_TY_SLICE) {
                    e->resolved_ty = make_slice_ty(r, ot->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
                e->resolved_ty = make_ref_ty(r, ot, want_mut, e->span);
                return e->resolved_ty;
            }
            return NULL;
        }

        case MB_EXPR_CAST: {
            MbType *src_ty;
            if (!resolve_type(r, e->cast_ty, r->cur_impl_type)) {
                return NULL;
            }
            src_ty = resolve_expr(r, e->lhs, NULL);
            if (src_ty == NULL) {
                return NULL;
            }
            if (src_ty->kind != MB_TY_PRIM || e->cast_ty->kind != MB_TY_PRIM) {
                r_error(r, e->span, "'as' cast is only supported between primitive scalar types in Stage-0");
                return NULL;
            }
            e->resolved_ty = e->cast_ty;
            return e->resolved_ty;
        }

        case MB_EXPR_BINARY: {
            if (is_assign_op(e->bin_op)) {
                MbType *lt = resolve_expr(r, e->lhs, NULL);
                MbType *rt;
                if (lt == NULL) {
                    return NULL;
                }
                if (!is_lvalue_mutable(r, e->lhs)) {
                    r_error(r, e->span, "cannot assign to immutable variable or place");
                    return NULL;
                }
                rt = resolve_expr(r, e->rhs, lt);
                if (rt == NULL) {
                    return NULL;
                }
                if (e->bin_op == MB_BIN_SHL_ASSIGN || e->bin_op == MB_BIN_SHR_ASSIGN) {
                    if (lt->kind != MB_TY_PRIM || !mb_prim_is_int(lt->prim) ||
                        rt->kind != MB_TY_PRIM || !mb_prim_is_int(rt->prim)) {
                        r_error(r, e->span, "shift assignment requires integer operands");
                        return NULL;
                    }
                } else {
                    if (e->bin_op > MB_BIN_ASSIGN &&
                        (lt->kind != MB_TY_PRIM || !mb_prim_is_int(lt->prim))) {
                        r_error(r, e->span, "compound assignment requires integer operand");
                        return NULL;
                    }
                    if (!mb_type_compat(lt, rt)) {
                        r_error(r, e->span, "type mismatch in assignment");
                        return NULL;
                    }
                }
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                return e->resolved_ty;
            }

            if (e->bin_op == MB_BIN_AND || e->bin_op == MB_BIN_OR) {
                MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                MbType *lt = resolve_expr(r, e->lhs, bt);
                MbType *rt = resolve_expr(r, e->rhs, bt);
                if (lt == NULL || rt == NULL) {
                    return NULL;
                }
                if (lt->kind != MB_TY_PRIM || lt->prim != MB_PRIM_BOOL ||
                    rt->kind != MB_TY_PRIM || rt->prim != MB_PRIM_BOOL) {
                    r_error(r, e->span, "logical '&&'/'||' requires bool operands");
                    return NULL;
                }
                e->resolved_ty = bt;
                return bt;
            }

            if (e->bin_op >= MB_BIN_EQ && e->bin_op <= MB_BIN_GE) {
                MbType *lt;
                MbType *rt;
                if (e->lhs->kind == MB_EXPR_INT && e->lhs->int_suffix == MB_PRIM_NONE &&
                    e->rhs->kind != MB_EXPR_INT) {
                    rt = resolve_expr(r, e->rhs, NULL);
                    lt = resolve_expr(r, e->lhs, rt);
                } else {
                    lt = resolve_expr(r, e->lhs, NULL);
                    rt = resolve_expr(r, e->rhs, lt);
                }
                if (lt == NULL || rt == NULL) {
                    return NULL;
                }
                if (!mb_type_eq(lt, rt)) {
                    r_error(r, e->span, "comparison operand types do not match");
                    return NULL;
                }
                e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                return e->resolved_ty;
            }

            /* Arithmetic and bitwise ops */
            {
                MbType *lt;
                MbType *rt;
                if (e->lhs->kind == MB_EXPR_INT && e->lhs->int_suffix == MB_PRIM_NONE &&
                    e->rhs->kind != MB_EXPR_INT) {
                    rt = resolve_expr(r, e->rhs, expected);
                    lt = resolve_expr(r, e->lhs, rt);
                } else {
                    lt = resolve_expr(r, e->lhs, expected);
                    rt = resolve_expr(r, e->rhs, (e->bin_op == MB_BIN_SHL || e->bin_op == MB_BIN_SHR) ? NULL : lt);
                }
                if (lt == NULL || rt == NULL) {
                    return NULL;
                }
                if (e->bin_op == MB_BIN_SHL || e->bin_op == MB_BIN_SHR) {
                    if (lt->kind != MB_TY_PRIM || !mb_prim_is_int(lt->prim) ||
                        rt->kind != MB_TY_PRIM || !mb_prim_is_int(rt->prim)) {
                        r_error(r, e->span, "shift requires integer operands");
                        return NULL;
                    }
                    e->resolved_ty = lt;
                    return lt;
                }
                if (!mb_type_eq(lt, rt) || lt->kind != MB_TY_PRIM || !mb_prim_is_int(lt->prim)) {
                    r_error(r, e->span, "arithmetic/bitwise operator requires matching integer operands");
                    return NULL;
                }
                e->resolved_ty = lt;
                return lt;
            }
        }

        case MB_EXPR_CALL: {
            /* Case A: Path call: Enum::Variant(...) | Type::assoc(...) | MbBumpAlloc::new() */
            if (e->callee->kind == MB_EXPR_PATH) {
                MbStr base = mb_str_eq_cstr(e->callee->path_base, "Self")
                                 ? r->cur_impl_type
                                 : e->callee->path_base;
                MbStr mem = e->callee->path_member;

                /* Built-in MbBumpAlloc::new() */
                if (mb_str_eq_cstr(base, "MbBumpAlloc") && mb_str_eq_cstr(mem, "new")) {
                    if (e->arg_count != 0u) {
                        r_error(r, e->span, "MbBumpAlloc::new() takes 0 arguments");
                        return NULL;
                    }
                    e->rt_method = MB_RT_BUMP_NEW;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbBumpAlloc"), -2, false, true, e->span);
                    return e->resolved_ty;
                }

                /* Enum tuple variant constructor */
                {
                    int32_t ei = find_enum(r->prog, base);
                    if (ei >= 0) {
                        const MbItem *en = r->prog->enums[ei];
                        int32_t vi = find_enum_variant(en, mem);
                        if (vi >= 0) {
                            const MbVariantDecl *vd = &en->variants[vi];
                            size_t i;
                            if (vd->kind != MB_VAR_TUPLE) {
                                r_error_sym(r, e->span, "enum variant is not a tuple variant", mem);
                                return NULL;
                            }
                            if (e->arg_count != vd->tuple_count) {
                                r_error_sym(r, e->span, "wrong number of arguments for enum variant", mem);
                                return NULL;
                            }
                            for (i = 0u; i < e->arg_count; i += 1u) {
                                MbType *at = resolve_expr(r, e->args[i], vd->tuple_tys[i]);
                                if (at == NULL) {
                                    return NULL;
                                }
                                if (!mb_type_compat(vd->tuple_tys[i], at)) {
                                    r_error(r, e->args[i]->span, "argument type mismatch in enum constructor");
                                    return NULL;
                                }
                            }
                            e->resolved_enum_idx = ei;
                            e->resolved_variant_idx = vi;
                            e->resolved_ty = make_named_ty(r, en->name, ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }

                /* Associated function on impl Type */
                {
                    int32_t fi = find_method(r->prog, base, mem);
                    if (fi >= 0) {
                        const MbItem *fn = r->prog->fns[fi];
                        size_t i;
                        if (fn->self_kind != MB_SELF_NONE) {
                            r_error_sym(r, e->span, "method requires receiver 'self'", mem);
                            return NULL;
                        }
                        if (e->arg_count != fn->param_count) {
                            r_error_sym(r, e->span, "wrong number of arguments for associated function", mem);
                            return NULL;
                        }
                        for (i = 0u; i < e->arg_count; i += 1u) {
                            MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
                            if (at == NULL) {
                                return NULL;
                            }
                            if (!mb_type_compat(fn->params[i].ty, at)) {
                                r_error(r, e->args[i]->span, "argument type mismatch in function call");
                                return NULL;
                            }
                        }
                        if (!resolve_using_for_call(r, e, fn)) {
                            return NULL;
                        }
                        e->resolved_fn_idx = fi;
                        e->resolved_ty = fn->ret_ty;
                        return e->resolved_ty;
                    }
                }

                r_error_sym2(r, e->span, "unknown associated function or variant", base, "::", mem);
                return NULL;
            }

            /* Case B: Free function call `foo(...)` */
            if (e->callee->kind == MB_EXPR_IDENT) {
                int32_t fi = find_free_fn(r->prog, e->callee->name);
                if (fi < 0) {
                    r_error_sym(r, e->span, "undefined function", e->callee->name);
                    return NULL;
                }
                {
                    const MbItem *fn = r->prog->fns[fi];
                    size_t i;
                    if (e->arg_count != fn->param_count) {
                        r_error_sym(r, e->span, "wrong number of arguments in call to", fn->name);
                        return NULL;
                    }
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
                        if (at == NULL) {
                            return NULL;
                        }
                        if (!mb_type_compat(fn->params[i].ty, at)) {
                            r_error(r, e->args[i]->span, "argument type mismatch in function call");
                            return NULL;
                        }
                    }
                    if (!resolve_using_for_call(r, e, fn)) {
                        return NULL;
                    }
                    e->resolved_fn_idx = fi;
                    e->resolved_ty = fn->ret_ty;
                    return e->resolved_ty;
                }
            }

            r_error(r, e->span, "callee must be a function name or Type::func path");
            return NULL;
        }

        case MB_EXPR_METHOD_CALL: {
            MbType *recv_ty = resolve_expr(r, e->lhs, NULL);
            const MbType *base_ty;
            bool recv_is_ptr = false;
            bool recv_is_mut = false;

            if (recv_ty == NULL) {
                return NULL;
            }

            /* Built-in .len() on slices, &str, and fixed arrays */
            if (mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
                if (recv_ty->kind == MB_TY_SLICE ||
                    (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                     recv_ty->inner->kind == MB_TY_PRIM && recv_ty->inner->prim == MB_PRIM_STR)) {
                    e->is_slice_len = true;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (recv_ty->kind == MB_TY_ARRAY) {
                    e->is_slice_len = true;
                    e->is_array_index = true;
                    e->resolved_array_len = recv_ty->array_len;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
            }

            if (recv_ty->kind == MB_TY_REF) {
                recv_is_ptr = true;
                recv_is_mut = recv_ty->is_mut;
                base_ty = recv_ty->inner;
            } else {
                recv_is_ptr = false;
                recv_is_mut = is_lvalue_mutable(r, e->lhs);
                base_ty = recv_ty;
            }
            e->receiver_is_ptr = recv_is_ptr;

            /* Built-in MbBumpAlloc methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_NAMED && base_ty->is_builtin_bump) {
                MbType *usize_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                if (mb_str_eq_cstr(e->name, "used") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_BUMP_USED;
                    e->is_method_self_ref = true;
                    e->resolved_ty = usize_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "free") && e->arg_count == 0u) {
                    if (!recv_is_mut) {
                        r_error(r, e->span, "MbBumpAlloc::free requires '&mut self'");
                        return NULL;
                    }
                    e->rt_method = MB_RT_BUMP_FREE;
                    e->is_method_self_ref = true;
                    e->is_method_self_mut = true;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (e->arg_count == 1u &&
                    (mb_str_eq_cstr(e->name, "alloc_u8") ||
                     mb_str_eq_cstr(e->name, "alloc_u32") ||
                     mb_str_eq_cstr(e->name, "alloc_u64") ||
                     mb_str_eq_cstr(e->name, "alloc_i64"))) {
                    MbType *at;
                    MbPrimKind elem_prim = MB_PRIM_U8;
                    if (!recv_is_mut) {
                        r_error_sym(r, e->span, "MbBumpAlloc method requires '&mut self'", e->name);
                        return NULL;
                    }
                    at = resolve_expr(r, e->args[0], usize_ty);
                    if (at == NULL || !mb_type_eq(at, usize_ty)) {
                        r_error(r, e->args[0]->span, "MbBumpAlloc alloc count must have type 'usize'");
                        return NULL;
                    }
                    e->is_method_self_ref = true;
                    e->is_method_self_mut = true;
                    if (mb_str_eq_cstr(e->name, "alloc_u8")) {
                        e->rt_method = MB_RT_BUMP_ALLOC_U8;
                        elem_prim = MB_PRIM_U8;
                    } else if (mb_str_eq_cstr(e->name, "alloc_u32")) {
                        e->rt_method = MB_RT_BUMP_ALLOC_U32;
                        elem_prim = MB_PRIM_U32;
                    } else if (mb_str_eq_cstr(e->name, "alloc_u64")) {
                        e->rt_method = MB_RT_BUMP_ALLOC_U64;
                        elem_prim = MB_PRIM_U64;
                    } else {
                        e->rt_method = MB_RT_BUMP_ALLOC_I64;
                        elem_prim = MB_PRIM_I64;
                    }
                    e->resolved_ty = make_slice_ty(r, make_prim_ty(r, elem_prim, e->span), true, e->span);
                    return e->resolved_ty;
                }
                r_error_sym(r, e->span, "unknown method on MbBumpAlloc", e->name);
                return NULL;
            }

            if (base_ty == NULL || base_ty->kind != MB_TY_NAMED) {
                r_error_sym(r, e->span, "no method named", e->name);
                return NULL;
            }

            {
                int32_t fi = find_method(r->prog, base_ty->name, e->name);
                const MbItem *fn;
                size_t i;
                if (fi < 0) {
                    r_error_sym2(r, e->span, "unknown method", e->name, "on type", base_ty->name);
                    return NULL;
                }
                fn = r->prog->fns[fi];
                if (fn->self_kind == MB_SELF_NONE) {
                    r_error_sym(r, e->span, "associated function called as method without self", e->name);
                    return NULL;
                }
                if (fn->self_kind == MB_SELF_REF_MUT && !recv_is_mut) {
                    r_error_sym(r, e->span, "cannot call '&mut self' method on immutable receiver", e->name);
                    return NULL;
                }
                if (e->arg_count != fn->param_count) {
                    r_error_sym(r, e->span, "wrong number of arguments for method", e->name);
                    return NULL;
                }
                for (i = 0u; i < e->arg_count; i += 1u) {
                    MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
                    if (at == NULL) {
                        return NULL;
                    }
                    if (!mb_type_compat(fn->params[i].ty, at)) {
                        r_error(r, e->args[i]->span, "argument type mismatch in method call");
                        return NULL;
                    }
                }
                if (!resolve_using_for_call(r, e, fn)) {
                    return NULL;
                }
                e->resolved_fn_idx = fi;
                e->is_method_self_ref = (fn->self_kind == MB_SELF_REF || fn->self_kind == MB_SELF_REF_MUT);
                e->is_method_self_mut = (fn->self_kind == MB_SELF_REF_MUT);
                e->resolved_ty = fn->ret_ty;
                return e->resolved_ty;
            }
        }

        case MB_EXPR_FIELD: {
            MbType *bt = resolve_expr(r, e->lhs, NULL);
            const MbType *st_ty;
            const MbItem *st;
            int32_t fi;
            if (bt == NULL) {
                return NULL;
            }
            if (bt->kind == MB_TY_REF) {
                e->receiver_is_ptr = true;
                st_ty = bt->inner;
            } else {
                e->receiver_is_ptr = false;
                st_ty = bt;
            }
            if (st_ty == NULL || st_ty->kind != MB_TY_NAMED || st_ty->is_enum_ty || st_ty->resolved_sym_idx < 0) {
                r_error_sym(r, e->span, "field access on non-struct type for field", e->name);
                return NULL;
            }
            st = r->prog->structs[st_ty->resolved_sym_idx];
            fi = find_struct_field(st, e->name);
            if (fi < 0) {
                r_error_sym2(r, e->span, "unknown field", e->name, "on struct", st->name);
                return NULL;
            }
            e->resolved_ty = st->fields[fi].ty;
            return e->resolved_ty;
        }

        case MB_EXPR_INDEX: {
            MbType *bt = resolve_expr(r, e->lhs, NULL);
            MbType *usize_ty = make_prim_ty(r, MB_PRIM_USIZE, e->rhs->span);
            MbType *it = resolve_expr(r, e->rhs, usize_ty);
            if (bt == NULL || it == NULL) {
                return NULL;
            }
            if (it->kind != MB_TY_PRIM || !mb_prim_is_unsigned(it->prim)) {
                r_error(r, e->rhs->span, "index expression must have an unsigned integer type (e.g. usize)");
                return NULL;
            }
            if (bt->kind == MB_TY_SLICE) {
                e->is_array_index = false;
                e->resolved_ty = bt->inner;
                return e->resolved_ty;
            }
            if (bt->kind == MB_TY_ARRAY) {
                e->is_array_index = true;
                e->resolved_array_len = bt->array_len;
                e->resolved_ty = bt->inner;
                return e->resolved_ty;
            }
            r_error(r, e->span, "indexing requires a slice or fixed-size array");
            return NULL;
        }

        case MB_EXPR_STRUCT_LIT: {
            MbStr base = mb_str_eq_cstr(e->path_base, "Self") ? r->cur_impl_type : e->path_base;
            if (e->path_member.len > 0u) {
                /* Enum struct variant literal: Enum::Variant { ... } */
                int32_t ei = find_enum(r->prog, base);
                const MbItem *en;
                int32_t vi;
                const MbVariantDecl *vd;
                size_t i;
                if (ei < 0) {
                    r_error_sym(r, e->span, "unknown enum", base);
                    return NULL;
                }
                en = r->prog->enums[ei];
                vi = find_enum_variant(en, e->path_member);
                if (vi < 0) {
                    r_error_sym2(r, e->span, "unknown variant", e->path_member, "on enum", en->name);
                    return NULL;
                }
                vd = &en->variants[vi];
                if (vd->kind != MB_VAR_STRUCT) {
                    r_error_sym(r, e->span, "enum variant is not a struct variant", e->path_member);
                    return NULL;
                }
                if (e->field_count != vd->field_count) {
                    r_error_sym(r, e->span, "field count mismatch in struct variant", e->path_member);
                    return NULL;
                }
                for (i = 0u; i < e->field_count; i += 1u) {
                    size_t k;
                    MbType *fty = NULL;
                    MbType *vt;
                    for (k = 0u; k < i; k += 1u) {
                        if (mb_str_eq(e->fields[k].name, e->fields[i].name)) {
                            r_error_sym(r, e->fields[i].span, "duplicate field in variant literal", e->fields[i].name);
                            return NULL;
                        }
                    }
                    for (k = 0u; k < vd->field_count; k += 1u) {
                        if (mb_str_eq(vd->fields[k].name, e->fields[i].name)) {
                            fty = vd->fields[k].ty;
                            break;
                        }
                    }
                    if (fty == NULL) {
                        r_error_sym2(r, e->fields[i].span, "unknown field", e->fields[i].name,
                                     "in variant", e->path_member);
                        return NULL;
                    }
                    vt = resolve_expr(r, e->fields[i].value, fty);
                    if (vt == NULL || !mb_type_compat(fty, vt)) {
                        r_error(r, e->fields[i].span, "field initializer type mismatch");
                        return NULL;
                    }
                }
                e->resolved_enum_idx = ei;
                e->resolved_variant_idx = vi;
                e->resolved_ty = make_named_ty(r, en->name, ei, true, false, e->span);
                return e->resolved_ty;
            }

            /* Regular struct literal */
            {
                int32_t si = find_struct(r->prog, base);
                const MbItem *st;
                size_t i;
                if (si < 0) {
                    r_error_sym(r, e->span, "unknown struct", base);
                    return NULL;
                }
                st = r->prog->structs[si];
                if (e->field_count != st->field_count) {
                    r_error_sym(r, e->span, "field count mismatch in struct literal", st->name);
                    return NULL;
                }
                for (i = 0u; i < e->field_count; i += 1u) {
                    size_t prev;
                    int32_t fi = find_struct_field(st, e->fields[i].name);
                    MbType *vt;
                    for (prev = 0u; prev < i; prev += 1u) {
                        if (mb_str_eq(e->fields[prev].name, e->fields[i].name)) {
                            r_error_sym(r, e->fields[i].span, "duplicate field in struct literal", e->fields[i].name);
                            return NULL;
                        }
                    }
                    if (fi < 0) {
                        r_error_sym2(r, e->fields[i].span, "unknown field", e->fields[i].name,
                                     "on struct", st->name);
                        return NULL;
                    }
                    vt = resolve_expr(r, e->fields[i].value, st->fields[fi].ty);
                    if (vt == NULL || !mb_type_compat(st->fields[fi].ty, vt)) {
                        r_error(r, e->fields[i].span, "field initializer type mismatch");
                        return NULL;
                    }
                }
                e->resolved_struct_idx = si;
                e->resolved_ty = make_named_ty(r, st->name, si, false, false, e->span);
                return e->resolved_ty;
            }
        }

        case MB_EXPR_ARRAY_LIT: {
            MbType *elem_exp = (expected != NULL && expected->kind == MB_TY_ARRAY)
                                   ? expected->inner
                                   : NULL;
            if (e->is_array_repeat) {
                MbType *et = resolve_expr(r, e->lhs, elem_exp);
                if (et == NULL) {
                    return NULL;
                }
                e->resolved_ty = make_array_ty(r, et, e->repeat_count, e->span);
                return e->resolved_ty;
            }
            {
                MbType *elem_ty = NULL;
                size_t i;
                for (i = 0u; i < e->elem_count; i += 1u) {
                    MbType *et = resolve_expr(r, e->elems[i], (elem_ty != NULL) ? elem_ty : elem_exp);
                    if (et == NULL) {
                        return NULL;
                    }
                    if (elem_ty == NULL) {
                        elem_ty = et;
                    } else if (!mb_type_eq(elem_ty, et)) {
                        r_error(r, e->elems[i]->span, "array literal elements must have identical types");
                        return NULL;
                    }
                }
                e->resolved_ty = make_array_ty(r, elem_ty, (uint64_t)e->elem_count, e->span);
                return e->resolved_ty;
            }
        }

        case MB_EXPR_BLOCK: {
            size_t i;
            MbType *tail_ty = NULL;
            r->scope_depth += 1u;
            for (i = 0u; i < e->stmt_count; i += 1u) {
                MbStmt *st = e->stmts[i];
                if (st->kind == MB_STMT_LET) {
                    MbType *init_ty;
                    if (st->ty != NULL && !resolve_type(r, st->ty, r->cur_impl_type)) {
                        pop_scope(r);
                        return NULL;
                    }
                    init_ty = resolve_expr(r, st->init, st->ty);
                    if (init_ty == NULL) {
                        pop_scope(r);
                        return NULL;
                    }
                    if (st->ty != NULL && !mb_type_compat(st->ty, init_ty)) {
                        pop_scope(r);
                        r_error_sym(r, st->span, "type mismatch in 'let' binding", st->name);
                        return NULL;
                    }
                    st->resolved_ty = (st->ty != NULL) ? st->ty : init_ty;
                    if (!push_local(r, st->name, st->resolved_ty, st->is_mut, false)) {
                        pop_scope(r);
                        r_error(r, st->span, "out of memory");
                        return NULL;
                    }
                } else {
                    if (resolve_expr(r, st->expr, NULL) == NULL) {
                        pop_scope(r);
                        return NULL;
                    }
                }
            }
            if (e->tail != NULL) {
                tail_ty = resolve_expr(r, e->tail, expected);
                if (tail_ty == NULL) {
                    pop_scope(r);
                    return NULL;
                }
            } else {
                tail_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            }
            pop_scope(r);
            e->resolved_ty = tail_ty;
            return tail_ty;
        }

        case MB_EXPR_IF: {
            MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->cond->span);
            MbType *ct = resolve_expr(r, e->cond, bt);
            MbType *tt;
            if (ct == NULL) {
                return NULL;
            }
            if (ct->kind != MB_TY_PRIM || ct->prim != MB_PRIM_BOOL) {
                r_error(r, e->cond->span, "'if' condition must have type 'bool'");
                return NULL;
            }
            tt = resolve_expr(r, e->then_branch, expected);
            if (tt == NULL) {
                return NULL;
            }
            if (e->else_branch != NULL) {
                MbType *et = resolve_expr(r, e->else_branch, tt);
                if (et == NULL) {
                    return NULL;
                }
                if (!mb_type_compat(tt, et)) {
                    r_error(r, e->span, "'if' and 'else' branches have incompatible types");
                    return NULL;
                }
                e->resolved_ty = tt;
            } else {
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            }
            return e->resolved_ty;
        }

        case MB_EXPR_WHILE: {
            MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->cond->span);
            MbType *ct = resolve_expr(r, e->cond, bt);
            if (ct == NULL) {
                return NULL;
            }
            if (ct->kind != MB_TY_PRIM || ct->prim != MB_PRIM_BOOL) {
                r_error(r, e->cond->span, "'while' condition must have type 'bool'");
                return NULL;
            }
            r->loop_depth += 1u;
            if (resolve_expr(r, e->then_branch, NULL) == NULL) {
                r->loop_depth -= 1u;
                return NULL;
            }
            r->loop_depth -= 1u;
            e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_LOOP: {
            r->loop_depth += 1u;
            if (resolve_expr(r, e->then_branch, NULL) == NULL) {
                r->loop_depth -= 1u;
                return NULL;
            }
            r->loop_depth -= 1u;
            e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_MATCH:
            return resolve_match(r, e, expected);

        case MB_EXPR_BREAK:
            if (r->loop_depth == 0u) {
                r_error(r, e->span, "'break' outside of a loop");
                return NULL;
            }
            e->resolved_ty = (expected != NULL) ? expected : make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;

        case MB_EXPR_CONTINUE:
            if (r->loop_depth == 0u) {
                r_error(r, e->span, "'continue' outside of a loop");
                return NULL;
            }
            e->resolved_ty = (expected != NULL) ? expected : make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;

        case MB_EXPR_RETURN: {
            MbType *fn_ret = (r->cur_fn != NULL) ? r->cur_fn->ret_ty : NULL;
            if (e->lhs != NULL) {
                MbType *vt = resolve_expr(r, e->lhs, fn_ret);
                if (vt == NULL) {
                    return NULL;
                }
                if (!mb_type_compat(fn_ret, vt)) {
                    r_error(r, e->span, "'return' value type does not match function return type");
                    return NULL;
                }
            } else if (!mb_type_is_unit(fn_ret)) {
                r_error(r, e->span, "bare 'return;' in function with non-unit return type");
                return NULL;
            }
            e->resolved_ty = (expected != NULL) ? expected : make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_PRINT:
            if (!resolve_print_expr(r, e)) {
                return NULL;
            }
            return e->resolved_ty;
    }

    return NULL;
}

static bool resolve_fn_body(MbResolver *r, MbItem *fn) {
    size_t i;
    MbType *body_ty;

    r->cur_fn = fn;
    r->cur_impl_type = fn->impl_type;
    r->local_len = 0u;
    r->scope_depth = 1u;
    r->loop_depth = 0u;

    /* Bind `self` if method */
    if (fn->self_kind != MB_SELF_NONE) {
        MbType *self_ty = make_named_ty(r, fn->impl_type, -1, false, false, fn->span);
        if (!resolve_type(r, self_ty, fn->impl_type)) {
            return false;
        }
        if (fn->self_kind == MB_SELF_REF) {
            self_ty = make_ref_ty(r, self_ty, false, fn->span);
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, false, false)) {
                return false;
            }
        } else if (fn->self_kind == MB_SELF_REF_MUT) {
            self_ty = make_ref_ty(r, self_ty, true, fn->span);
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, false, false)) {
                return false;
            }
        } else {
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, true, false)) {
                return false;
            }
        }
    }

    /* Bind regular parameters */
    for (i = 0u; i < fn->param_count; i += 1u) {
        if (!push_local(r, fn->params[i].name, fn->params[i].ty, fn->params[i].is_mut, false)) {
            return false;
        }
    }

    /* Bind `using` capability parameters */
    for (i = 0u; i < fn->using_count; i += 1u) {
        if (!push_local(r, fn->usings[i].name, fn->usings[i].ty, false, true)) {
            return false;
        }
    }

    body_ty = resolve_expr(r, fn->body, fn->ret_ty);
    if (body_ty == NULL) {
        return false;
    }

    if (!mb_type_is_unit(fn->ret_ty) && fn->body->tail != NULL) {
        if (!mb_type_compat(fn->ret_ty, body_ty)) {
            r_error_sym(r, fn->span, "body tail type does not match return type of function", fn->name);
            return false;
        }
    }

    return true;
}

bool mb_resolve_module(
    MbArena *arena,
    MbModule *mod,
    MbResolvedProgram *out_prog,
    FILE *err_out
) {
    MbResolver r;
    size_t i;
    size_t n_structs = 0u;
    size_t n_enums = 0u;
    size_t n_consts = 0u;
    size_t n_fns = 0u;

    if (arena == NULL || mod == NULL || out_prog == NULL) {
        return false;
    }

    memset(out_prog, 0, sizeof(*out_prog));
    out_prog->mod = mod;
    out_prog->main_fn_idx = -1;

    memset(&r, 0, sizeof(r));
    r.arena = arena;
    r.filename = mod->filename;
    r.prog = out_prog;
    r.err_out = err_out;

    /* Count top-level items */
    for (i = 0u; i < mod->item_count; i += 1u) {
        MbItem *it = mod->items[i];
        switch (it->kind) {
            case MB_ITEM_STRUCT: n_structs += 1u; break;
            case MB_ITEM_ENUM: n_enums += 1u; break;
            case MB_ITEM_CONST: n_consts += 1u; break;
            case MB_ITEM_FN: n_fns += 1u; break;
            case MB_ITEM_IMPL: n_fns += it->method_count; break;
        }
    }

    out_prog->structs = (MbItem **)mb_arena_alloc_array(arena, n_structs, sizeof(MbItem *), 8u);
    out_prog->enums = (MbItem **)mb_arena_alloc_array(arena, n_enums, sizeof(MbItem *), 8u);
    out_prog->consts = (MbItem **)mb_arena_alloc_array(arena, n_consts, sizeof(MbItem *), 8u);
    out_prog->fns = (MbItem **)mb_arena_alloc_array(arena, n_fns, sizeof(MbItem *), 8u);

    /* Pass 1: Register symbols & check duplicates */
    for (i = 0u; i < mod->item_count; i += 1u) {
        MbItem *it = mod->items[i];
        if (it->kind == MB_ITEM_STRUCT) {
            if (mb_str_eq_cstr(it->name, "MbBumpAlloc") ||
                find_struct(out_prog, it->name) >= 0 || find_enum(out_prog, it->name) >= 0) {
                r_error_sym(&r, it->span, "duplicate or reserved type definition", it->name);
                goto done;
            }
            out_prog->structs[out_prog->struct_count] = it;
            out_prog->struct_count += 1u;
        } else if (it->kind == MB_ITEM_ENUM) {
            if (mb_str_eq_cstr(it->name, "MbBumpAlloc") ||
                find_struct(out_prog, it->name) >= 0 || find_enum(out_prog, it->name) >= 0) {
                r_error_sym(&r, it->span, "duplicate or reserved type definition", it->name);
                goto done;
            }
            out_prog->enums[out_prog->enum_count] = it;
            out_prog->enum_count += 1u;
        } else if (it->kind == MB_ITEM_CONST) {
            if (find_const(out_prog, it->name) >= 0) {
                r_error_sym(&r, it->span, "duplicate const definition", it->name);
                goto done;
            }
            out_prog->consts[out_prog->const_count] = it;
            out_prog->const_count += 1u;
        } else if (it->kind == MB_ITEM_FN) {
            if (find_free_fn(out_prog, it->name) >= 0) {
                r_error_sym(&r, it->span, "duplicate function definition", it->name);
                goto done;
            }
            if (mb_str_eq_cstr(it->name, "main")) {
                out_prog->main_fn_idx = (int32_t)out_prog->fn_count;
            }
            out_prog->fns[out_prog->fn_count] = it;
            out_prog->fn_count += 1u;
        } else if (it->kind == MB_ITEM_IMPL) {
            size_t j;
            for (j = 0u; j < it->method_count; j += 1u) {
                MbItem *m = it->methods[j];
                if (find_method(out_prog, it->name, m->name) >= 0) {
                    r_error_sym2(&r, m->span, "duplicate method", m->name, "on type", it->name);
                    goto done;
                }
                out_prog->fns[out_prog->fn_count] = m;
                out_prog->fn_count += 1u;
            }
        }
    }

    /* Verify impl targets exist */
    for (i = 0u; i < mod->item_count; i += 1u) {
        MbItem *it = mod->items[i];
        if (it->kind == MB_ITEM_IMPL) {
            if (find_struct(out_prog, it->name) < 0 && find_enum(out_prog, it->name) < 0) {
                r_error_sym(&r, it->span, "impl for unknown type", it->name);
                goto done;
            }
        }
    }

    /* Pass 2a: Resolve const types & values */
    for (i = 0u; i < out_prog->const_count; i += 1u) {
        MbItem *c = out_prog->consts[i];
        MbType *vt;
        if (!resolve_type(&r, c->const_ty, mb_str_empty())) {
            goto done;
        }
        vt = resolve_expr(&r, c->const_val, c->const_ty);
        if (vt == NULL || !mb_type_compat(c->const_ty, vt)) {
            r_error_sym(&r, c->span, "const initializer type mismatch for", c->name);
            goto done;
        }
        if (c->const_ty->kind == MB_TY_PRIM && mb_prim_is_int(c->const_ty->prim)) {
            uint64_t uval = 0u;
            if (eval_const_u64(&r, c->const_val, &uval)) {
                c->resolved_const_u64 = uval;
                c->resolved_const_i64 = (int64_t)uval;
                c->has_resolved_const_int = true;
            }
        }
    }

    /* Pass 2b: Resolve struct field types */
    for (i = 0u; i < out_prog->struct_count; i += 1u) {
        MbItem *st = out_prog->structs[i];
        size_t j;
        for (j = 0u; j < st->field_count; j += 1u) {
            size_t k;
            for (k = 0u; k < j; k += 1u) {
                if (mb_str_eq(st->fields[k].name, st->fields[j].name)) {
                    r_error_sym2(&r, st->fields[j].span, "duplicate field", st->fields[j].name,
                                 "in struct", st->name);
                    goto done;
                }
            }
            if (!resolve_type(&r, st->fields[j].ty, mb_str_empty())) {
                goto done;
            }
        }
    }

    /* Pass 2c: Resolve enum variant types */
    for (i = 0u; i < out_prog->enum_count; i += 1u) {
        MbItem *en = out_prog->enums[i];
        size_t j;
        for (j = 0u; j < en->variant_count; j += 1u) {
            size_t k;
            MbVariantDecl *vd = &en->variants[j];
            for (k = 0u; k < j; k += 1u) {
                if (mb_str_eq(en->variants[k].name, vd->name)) {
                    r_error_sym2(&r, vd->span, "duplicate variant", vd->name, "in enum", en->name);
                    goto done;
                }
            }
            if (vd->kind == MB_VAR_TUPLE) {
                for (k = 0u; k < vd->tuple_count; k += 1u) {
                    if (!resolve_type(&r, vd->tuple_tys[k], mb_str_empty())) {
                        goto done;
                    }
                }
            } else if (vd->kind == MB_VAR_STRUCT) {
                for (k = 0u; k < vd->field_count; k += 1u) {
                    if (!resolve_type(&r, vd->fields[k].ty, mb_str_empty())) {
                        goto done;
                    }
                }
            }
        }
    }

    /* Pass 2d: Resolve function & method signatures */
    for (i = 0u; i < out_prog->fn_count; i += 1u) {
        MbItem *fn = out_prog->fns[i];
        size_t j;
        for (j = 0u; j < fn->param_count; j += 1u) {
            if (!resolve_type(&r, fn->params[j].ty, fn->impl_type)) {
                goto done;
            }
        }
        for (j = 0u; j < fn->using_count; j += 1u) {
            if (!resolve_type(&r, fn->usings[j].ty, fn->impl_type)) {
                goto done;
            }
        }
        if (fn->ret_ty == NULL) {
            fn->ret_ty = make_prim_ty(&r, MB_PRIM_UNIT, fn->span);
        } else if (!resolve_type(&r, fn->ret_ty, fn->impl_type)) {
            goto done;
        }
    }

    /* Pass 3: Resolve function & method bodies + lower `using` capabilities */
    for (i = 0u; i < out_prog->fn_count; i += 1u) {
        if (!resolve_fn_body(&r, out_prog->fns[i])) {
            goto done;
        }
    }

done:
    free(r.locals);
    return !r.had_error;
}
