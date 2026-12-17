#include "parser.h"
#include "diag.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbParser {
    MbArena *arena;
    const char *filename;
    const MbToken *tokens;
    size_t token_count;
    size_t pos;
    uint32_t pending_gt;
    uint32_t pending_lt;
    uint32_t mod_depth;
    MbStr mod_dir;    /* File's default child directory, including the final slash. */
    MbStr inline_dir; /* Scoped override while parsing inline modules. */
    MbStr pipe_local; /* Fresh within this expanded token stream. */
    MbMacroEnv *macro_env;
    FILE *err_out;
    MbDiagSink *diag;
    size_t err_count;
    bool had_error;
} MbParser;

/* Temporary growable vector helper (freed before returning) */
typedef struct MbVec {
    uint8_t *data;
    size_t len;
    size_t cap;
    size_t elem_size;
} MbVec;

static void vec_init(MbVec *v, size_t elem_size) {
    v->data = NULL;
    v->len = 0u;
    v->cap = 0u;
    v->elem_size = elem_size;
}

static void vec_free(MbVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0u;
    v->cap = 0u;
}

static bool vec_push(MbVec *v, const void *elem) {
    if (v->len == v->cap) {
        size_t new_cap;
        uint8_t *new_data;
        if (v->cap > SIZE_MAX / 2u) {
            return false;
        }
        new_cap = (v->cap == 0u) ? 8u : v->cap * 2u;
        if (v->elem_size > 0u && new_cap > SIZE_MAX / v->elem_size) {
            return false;
        }
        new_data = (uint8_t *)realloc(v->data, new_cap * v->elem_size);
        if (new_data == NULL) {
            return false;
        }
        v->data = new_data;
        v->cap = new_cap;
    }
    memcpy(v->data + v->len * v->elem_size, elem, v->elem_size);
    v->len += 1u;
    return true;
}

static void *vec_freeze(MbArena *arena, MbVec *v, size_t align, size_t *out_len) {
    void *dst = NULL;
    *out_len = v->len;
    if (v->len > 0u) {
        dst = mb_arena_alloc_array(arena, v->len, v->elem_size, align);
        memcpy(dst, v->data, v->len * v->elem_size);
    }
    vec_free(v);
    return dst;
}

static const MbToken *p_peek(const MbParser *p, size_t ahead) {
    if (p->token_count == 0u) {
        return NULL;
    }
    if (p->pos >= p->token_count || ahead >= p->token_count - p->pos) {
        return &p->tokens[p->token_count - 1u];
    }
    return &p->tokens[p->pos + ahead];
}

static const MbToken *p_cur(const MbParser *p) {
    return p_peek(p, 0u);
}

static const MbToken *p_advance(MbParser *p) {
    const MbToken *tok = p_cur(p);
    if (p->pos + 1u < p->token_count) {
        p->pos += 1u;
    }
    return tok;
}

static bool p_at(const MbParser *p, MbTokKind kind) {
    if (p->pending_gt > 0u) {
        return kind == MB_TOK_GT;
    }
    if (p->pending_lt > 0u) {
        return kind == MB_TOK_LT;
    }
    return p_cur(p)->kind == kind;
}

static bool p_eat(MbParser *p, MbTokKind kind) {
    if (p->pending_gt > 0u) {
        if (kind == MB_TOK_GT) {
            p->pending_gt -= 1u;
            return true;
        }
        return false;
    }
    if (p->pending_lt > 0u) {
        if (kind == MB_TOK_LT) {
            p->pending_lt -= 1u;
            return true;
        }
        return false;
    }
    if (p_cur(p)->kind == kind) {
        (void)p_advance(p);
        return true;
    }
    return false;
}

static bool p_at_lt(const MbParser *p) {
    return p->pending_lt > 0u || p_at(p, MB_TOK_LT) || p_at(p, MB_TOK_SHL);
}

static bool p_eat_lt(MbParser *p) {
    if (p->pending_lt > 0u) {
        p->pending_lt -= 1u;
        return true;
    }
    if (p_at(p, MB_TOK_LT)) {
        (void)p_advance(p);
        return true;
    }
    if (p_at(p, MB_TOK_SHL)) {
        (void)p_advance(p);
        p->pending_lt += 1u;
        return true;
    }
    return false;
}

static bool p_at_gt(const MbParser *p) {
    return p->pending_gt > 0u || p_at(p, MB_TOK_GT) || p_at(p, MB_TOK_SHR);
}

static bool p_eat_gt(MbParser *p) {
    if (p->pending_gt > 0u) {
        p->pending_gt -= 1u;
        return true;
    }
    if (p_at(p, MB_TOK_GT)) {
        (void)p_advance(p);
        return true;
    }
    if (p_at(p, MB_TOK_SHR)) {
        (void)p_advance(p);
        p->pending_gt += 1u;
        return true;
    }
    return false;
}

static void p_error(MbParser *p, MbSpan span, const char *msg) {
    const char *filename = p->filename != NULL ? p->filename : "<input>";
    if (p->had_error) {
        return;
    }
    p->had_error = true;
    p->err_count += 1u;
    if (p->diag != NULL &&
        (!mb_diag_record(p->diag, MB_DIAG_PARSE, filename, span.line, span.col, msg) ||
         p->diag->suppress_stream)) {
        return;
    }
    if (p->err_out != NULL) {
        (void)fprintf(p->err_out, "%s:%lu:%lu: parse error: %s\n",
                      filename,
                      (unsigned long)span.line,
                      (unsigned long)span.col,
                      msg);
    }
}

static void p_error_expected(MbParser *p, const char *expected) {
    const MbToken *tok = p_cur(p);
    char msg[MB_DIAG_MSG_CAP];
    (void)snprintf(msg, sizeof(msg), "expected %s, found %s", expected, mb_tok_kind_name(tok->kind));
    p_error(p, tok->span, msg);
}

static bool p_expect(MbParser *p, MbTokKind kind) {
    if (p_at(p, kind)) {
        (void)p_advance(p);
        return true;
    }
    p_error_expected(p, mb_tok_kind_name(kind));
    return false;
}

static bool p_expect_gt(MbParser *p) {
    if (p_eat_gt(p)) {
        return true;
    }
    p_error_expected(p, "'>'");
    return false;
}

static bool is_ident_or_using(MbTokKind k) {
    return k == MB_TOK_IDENT || k == MB_TOK_KW_USING;
}

static bool p_at_ident_or_using(const MbParser *p) {
    if (p->pending_gt > 0u || p->pending_lt > 0u) {
        return false;
    }
    return is_ident_or_using(p_cur(p)->kind);
}

static bool p_expect_ident(MbParser *p, MbStr *out_name, MbSpan *out_span) {
    const MbToken *tok = p_cur(p);
    if (!is_ident_or_using(tok->kind)) {
        p_error_expected(p, "identifier");
        return false;
    }
    *out_name = tok->text;
    if (out_span != NULL) {
        *out_span = tok->span;
    }
    (void)p_advance(p);
    return true;
}

static bool is_path_segment_tok(MbTokKind k) {
    return k == MB_TOK_IDENT || k == MB_TOK_KW_USING || k == MB_TOK_KW_CRATE ||
           k == MB_TOK_KW_SUPER || k == MB_TOK_KW_SELF_LOWER || k == MB_TOK_KW_SELF_UPPER;
}

static MbPrimKind parse_prim_name(MbStr s) {
    if (mb_str_eq_cstr(s, "bool")) { return MB_PRIM_BOOL; }
    if (mb_str_eq_cstr(s, "u8")) { return MB_PRIM_U8; }
    if (mb_str_eq_cstr(s, "u16")) { return MB_PRIM_U16; }
    if (mb_str_eq_cstr(s, "u32")) { return MB_PRIM_U32; }
    if (mb_str_eq_cstr(s, "u64")) { return MB_PRIM_U64; }
    if (mb_str_eq_cstr(s, "u128")) { return MB_PRIM_U128; }
    if (mb_str_eq_cstr(s, "usize")) { return MB_PRIM_USIZE; }
    if (mb_str_eq_cstr(s, "i8")) { return MB_PRIM_I8; }
    if (mb_str_eq_cstr(s, "i16")) { return MB_PRIM_I16; }
    if (mb_str_eq_cstr(s, "i32")) { return MB_PRIM_I32; }
    if (mb_str_eq_cstr(s, "i64")) { return MB_PRIM_I64; }
    if (mb_str_eq_cstr(s, "i128")) { return MB_PRIM_I128; }
    if (mb_str_eq_cstr(s, "isize")) { return MB_PRIM_ISIZE; }
    if (mb_str_eq_cstr(s, "f32")) { return MB_PRIM_F32; }
    if (mb_str_eq_cstr(s, "f64")) { return MB_PRIM_F64; }
    if (mb_str_eq_cstr(s, "char")) { return MB_PRIM_CHAR; }
    if (mb_str_eq_cstr(s, "str")) { return MB_PRIM_STR; }
    return MB_PRIM_NONE;
}

static MbType *alloc_type(MbParser *p, MbTypeKind kind, MbSpan span) {
    MbType *ty = (MbType *)mb_arena_alloc(p->arena, sizeof(MbType), 8u);
    ty->kind = kind;
    ty->span = span;
    ty->resolved_sym_idx = -1;
    ty->closure_id = -1;
    ty->dyn_trait_idx = -1;
    return ty;
}

static MbExpr *alloc_expr(MbParser *p, MbExprKind kind, MbSpan span) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(p->arena, sizeof(MbExpr), 8u);
    e->kind = kind;
    e->span = span;
    e->resolved_fn_idx = -1;
    e->resolved_alt_fn_idx = -1;
    e->resolved_struct_idx = -1;
    e->resolved_enum_idx = -1;
    e->resolved_variant_idx = -1;
    e->resolved_closure_id = -1;
    e->resolved_closure_call_id = -1;
    e->resolved_try_ret_enum_idx = -1;
    e->resolved_dyn_method = NULL;
    e->resolved_const_item_idx = -1;
    return e;
}

static MbPat *alloc_pat(MbParser *p, MbPatKind kind, MbSpan span) {
    MbPat *pat = (MbPat *)mb_arena_alloc(p->arena, sizeof(MbPat), 8u);
    pat->kind = kind;
    pat->span = span;
    pat->resolved_enum_idx = -1;
    pat->resolved_variant_idx = -1;
    pat->resolved_struct_idx = -1;
    return pat;
}

static MbType *parse_type(MbParser *p);
static MbExpr *parse_primary(MbParser *p, bool allow_struct_lit);
static MbExpr *parse_expr_rhs(MbParser *p, MbExpr *lhs, int min_prec, bool allow_struct_lit);
static MbExpr *parse_expr(MbParser *p, int min_prec, bool allow_struct_lit);
static bool parse_arg_list(MbParser *p, MbExpr ***out_args, size_t *out_count);
static MbExpr *parse_block(MbParser *p);
static bool parse_items_into(MbParser *p, MbTokKind end_tok, MbItem ***out_items, size_t *out_count);
static MbItem *parse_struct(MbParser *p, bool is_pub);
static MbItem *parse_enum(MbParser *p, bool is_pub);
static MbItem *parse_const_or_static(MbParser *p, bool is_pub, bool is_static);
static MbItem *parse_type_alias(MbParser *p, bool is_pub);
static MbItem *parse_fn(MbParser *p, bool is_pub, bool is_const_fn, bool is_unsafe, bool allow_self, bool allow_bodyless);
static MbItem *parse_trait(MbParser *p, bool is_pub);
static MbItem *parse_impl(MbParser *p, bool is_unsafe);
static MbItem *parse_mod(MbParser *p, bool is_pub, bool skip_cfg_test, MbStr custom_path);
static MbItem *parse_use(MbParser *p, bool is_pub);

static bool skip_balanced(MbParser *p, MbTokKind open_k, MbTokKind close_k) {
    size_t depth = 1u;
    if (!p_expect(p, open_k)) {
        return false;
    }
    while (depth > 0u && !p_at(p, MB_TOK_EOF)) {
        if (p_at(p, open_k)) {
            depth += 1u;
        } else if (p_at(p, close_k)) {
            depth -= 1u;
        }
        (void)p_advance(p);
    }
    if (depth > 0u) {
        p_error(p, p_cur(p)->span, "unterminated delimited token group");
        return false;
    }
    return true;
}

/* Parse inner attributes `#![...]` */
static bool skip_inner_attrs(MbParser *p) {
    while (p_at(p, MB_TOK_HASH) && p_peek(p, 1u)->kind == MB_TOK_BANG) {
        (void)p_advance(p); /* '#' */
        (void)p_advance(p); /* '!' */
        if (!skip_balanced(p, MB_TOK_LBRACKET, MB_TOK_RBRACKET)) {
            return false;
        }
    }
    return true;
}

/* Parse outer attributes `#[...]`, flagging `#[cfg(test)]` and extracting `#[path = "..."]` */
typedef struct MbItemAttrs {
    uint32_t align;
    MbPrimKind tag_prim;
    bool repr_c;
    bool linear;
    bool provide;
    bool drop_with;
    bool consumes;
} MbItemAttrs;

static void apply_item_attrs(MbItem *it, const MbItemAttrs *attrs) {
    if (it->kind == MB_ITEM_FN && attrs->consumes) { it->is_consumes = true; }
    if (it->kind == MB_ITEM_STRUCT || it->kind == MB_ITEM_ENUM) {
        it->repr_align = attrs->align;
        it->repr_c = attrs->repr_c;
        it->is_linear = attrs->linear;
    }
    if (it->kind == MB_ITEM_ENUM) {
        /* The Stage-0 C ABI uses a signed 32-bit C enum unless an explicit
         * integer overrides it, independently of attribute ordering. */
        it->repr_tag_prim = attrs->repr_c && attrs->tag_prim == MB_PRIM_NONE
            ? MB_PRIM_I32 : attrs->tag_prim;
    }
    if (it->kind == MB_ITEM_TRAIT) {
        it->is_provide = attrs->provide;
        it->is_drop_with = attrs->drop_with;
    }
}

static bool parse_outer_attrs_ex(MbParser *p, bool *out_cfg_test, MbStr *out_path_attr,
                                bool *out_comptime, bool *out_derive_default,
                                bool *out_copy, bool *out_clone, bool *out_debug, bool *out_ord,
                                MbItemAttrs *attrs) {
    if (out_cfg_test != NULL) {
        *out_cfg_test = false;
    }
    if (out_path_attr != NULL) {
        *out_path_attr = mb_str_empty();
    }
    if (out_comptime != NULL) {
        *out_comptime = false;
    }
    while (p_at(p, MB_TOK_HASH) && p_peek(p, 1u)->kind == MB_TOK_LBRACKET) {
        (void)p_advance(p); /* '#' */
        if (attrs != NULL && mb_str_eq_cstr(p_peek(p, 1u)->text, "blaze") &&
            p_peek(p, 2u)->kind == MB_TOK_COLONCOLON && p_peek(p, 4u)->kind == MB_TOK_RBRACKET) {
            MbStr name = p_peek(p, 3u)->text;
            if (mb_str_eq_cstr(name, "linear")) { attrs->linear = true; }
            if (mb_str_eq_cstr(name, "provide")) { attrs->provide = true; }
            if (mb_str_eq_cstr(name, "drop_with")) { attrs->drop_with = true; }
            if (mb_str_eq_cstr(name, "consumes")) { attrs->consumes = true; }
        }
        if (attrs != NULL && mb_str_eq_cstr(p_peek(p, 1u)->text, "repr") &&
            p_peek(p, 2u)->kind == MB_TOK_LPAREN) {
            size_t i;
            for (i = 3u; p_peek(p, i)->kind != MB_TOK_RPAREN; i += 2u) {
                MbStr name = p_peek(p, i)->text;
                MbPrimKind prim = parse_prim_name(name);
                if (p_peek(p, i)->kind != MB_TOK_IDENT) {
                    p_error(p, p_peek(p, i)->span, "expected representation name in repr");
                    return false;
                }
                if (prim == MB_PRIM_U8 || prim == MB_PRIM_I8 ||
                    prim == MB_PRIM_U16 || prim == MB_PRIM_I16 ||
                    prim == MB_PRIM_U32 || prim == MB_PRIM_I32 ||
                    prim == MB_PRIM_U64 || prim == MB_PRIM_I64 ||
                    prim == MB_PRIM_USIZE || prim == MB_PRIM_ISIZE) {
                    if (attrs->tag_prim != MB_PRIM_NONE) {
                        p_error(p, p_peek(p, i)->span, "multiple integer representations in repr");
                        return false;
                    }
                    attrs->tag_prim = prim;
                } else if (mb_str_eq_cstr(name, "C")) {
                    attrs->repr_c = true;
                } else if (mb_str_eq_cstr(name, "align")) {
                    const MbToken *n = p_peek(p, i + 2u);
                    if (p_peek(p, i + 1u)->kind != MB_TOK_LPAREN || n->kind != MB_TOK_INT ||
                        n->int_suffix.len != 0u || n->int_val_hi != 0u || n->int_val == 0u ||
                        n->int_val > (UINT32_C(1) << 29) || (n->int_val & (n->int_val - 1u)) != 0u ||
                        p_peek(p, i + 3u)->kind != MB_TOK_RPAREN) {
                        p_error(p, n->span, "repr(align) requires a power of two from 1 to 2^29");
                        return false;
                    }
                    if (n->int_val > attrs->align) { attrs->align = (uint32_t)n->int_val; }
                    i += 3u;
                } else if (mb_str_eq_cstr(name, "packed") || mb_str_eq_cstr(name, "wire")) {
                    /* Skip an optional argument without hiding subsequent hints. */
                    if (p_peek(p, i + 1u)->kind == MB_TOK_LPAREN &&
                        p_peek(p, i + 3u)->kind == MB_TOK_RPAREN) { i += 3u; }
                } else if (!mb_str_eq_cstr(name, "Rust") && !mb_str_eq_cstr(name, "transparent") &&
                           !mb_str_eq_cstr(name, "simd") && !mb_str_eq_cstr(name, "soa") &&
                           !mb_str_eq_cstr(name, "blaze_record")) {
                    char msg[MB_DIAG_MSG_CAP];
                    (void)snprintf(msg, sizeof(msg), "unsupported representation in repr: %.*s",
                                   (int)(name.len < 64u ? name.len : 64u), name.ptr != NULL ? name.ptr : "");
                    p_error(p, p_peek(p, i)->span, msg);
                    return false;
                }
                if (p_peek(p, i + 1u)->kind == MB_TOK_RPAREN) { break; }
                if (p_peek(p, i + 1u)->kind != MB_TOK_COMMA) {
                    p_error(p, p_peek(p, i + 1u)->span, "expected ',' or ')' in repr");
                    return false;
                }
            }
        }
        if ((out_derive_default != NULL || out_copy != NULL || out_clone != NULL || out_debug != NULL || out_ord != NULL) &&
            p_peek(p, 1u)->kind == MB_TOK_IDENT &&
            mb_str_eq_cstr(p_peek(p, 1u)->text, "derive") &&
            p_peek(p, 2u)->kind == MB_TOK_LPAREN) {
            size_t i;
            for (i = 3u; p_peek(p, i)->kind == MB_TOK_IDENT; i += 2u) {
                while (p_peek(p, i + 1u)->kind == MB_TOK_COLONCOLON &&
                       p_peek(p, i + 2u)->kind == MB_TOK_IDENT) { i += 2u; }
                if (out_derive_default != NULL && mb_str_eq_cstr(p_peek(p, i)->text, "Default")) { *out_derive_default = true; }
                if (out_copy != NULL && mb_str_eq_cstr(p_peek(p, i)->text, "Copy")) { *out_copy = true; }
                if (out_debug != NULL && mb_str_eq_cstr(p_peek(p, i)->text, "Debug")) { *out_debug = true; }
                if (out_clone != NULL && mb_str_eq_cstr(p_peek(p, i)->text, "Clone")) { *out_clone = true; }
                if (out_ord != NULL && mb_str_eq_cstr(p_peek(p, i)->text, "Ord")) { *out_ord = true; }
                if (p_peek(p, i + 1u)->kind != MB_TOK_COMMA) { break; }
            }
        }
        if (out_comptime != NULL &&
            p_peek(p, 1u)->kind == MB_TOK_IDENT &&
            mb_str_eq_cstr(p_peek(p, 1u)->text, "rustc_comptime")) {
            *out_comptime = true;
        }
        if (out_cfg_test != NULL &&
            p_peek(p, 1u)->kind == MB_TOK_IDENT &&
            mb_str_eq_cstr(p_peek(p, 1u)->text, "cfg") &&
            p_peek(p, 2u)->kind == MB_TOK_LPAREN) {
            size_t cfg_pos = p->pos + 3u;
            if (!mb_eval_cfg_tokens(p->tokens, p->token_count, &cfg_pos)) {
                *out_cfg_test = true;
            }
        }
        if (out_path_attr != NULL &&
            p_peek(p, 1u)->kind == MB_TOK_IDENT &&
            mb_str_eq_cstr(p_peek(p, 1u)->text, "path") &&
            p_peek(p, 2u)->kind == MB_TOK_EQ &&
            p_peek(p, 3u)->kind == MB_TOK_STRING) {
            *out_path_attr = p_peek(p, 3u)->str_val;
        }
        if (!skip_balanced(p, MB_TOK_LBRACKET, MB_TOK_RBRACKET)) {
            return false;
        }
    }
    return true;
}

static bool parse_outer_attrs(MbParser *p, bool *out_cfg_test) {
    return parse_outer_attrs_ex(p, out_cfg_test, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL);
}

static bool parse_vis(MbParser *p, bool *out_is_pub) {
    *out_is_pub = false;
    if (p_eat(p, MB_TOK_KW_PUB)) {
        *out_is_pub = true;
        if (p_at(p, MB_TOK_LPAREN)) {
            if (!skip_balanced(p, MB_TOK_LPAREN, MB_TOK_RPAREN)) {
                return false;
            }
        }
    }
    return true;
}

static bool parse_path_ref(MbParser *p, MbPathRef *out) {
    MbVec segs;
    MbSpan sp = p_cur(p)->span;
    MbStr first;

    memset(out, 0, sizeof(*out));
    out->span = sp;
    (void)p_eat(p, MB_TOK_COLONCOLON); /* optional leading `::` e.g. `::core::ops::Deref` */
    if (!is_path_segment_tok(p_cur(p)->kind)) {
        p_error_expected(p, "path");
        return false;
    }
    vec_init(&segs, sizeof(MbStr));
    first = p_advance(p)->text;
    if (!vec_push(&segs, &first)) {
        vec_free(&segs);
        p_error(p, sp, "out of memory");
        return false;
    }
    while (p_at(p, MB_TOK_COLONCOLON) && is_path_segment_tok(p_peek(p, 1u)->kind)) {
        MbStr seg;
        (void)p_advance(p); /* '::' */
        seg = p_advance(p)->text;
        if (!vec_push(&segs, &seg)) {
            vec_free(&segs);
            p_error(p, sp, "out of memory");
            return false;
        }
    }
    out->segs = (MbStr *)vec_freeze(p->arena, &segs, 8u, &out->seg_count);
    return true;
}

static bool parse_trait_bounds(MbParser *p, MbTraitBound **out_bounds, size_t *out_count);

static bool parse_type_args(MbParser *p, MbType ***out_args, size_t *out_count) {
    MbVec args;
    if (!p_eat_lt(p)) {
        p_error_expected(p, "'<'");
        return false;
    }
    vec_init(&args, sizeof(MbType *));
    while (!p_at_gt(p) && !p_at(p, MB_TOK_EOF)) {
        /* Skip lifetime args like 'a, 'static, '_ */
        if (p_eat(p, MB_TOK_LIFETIME)) {
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
            continue;
        }
        /* Const-generic literal args like `read_le_array::<2>`, `Phf::<32, 8, true>`, `Dim<U, -1>` */
        if (p_at(p, MB_TOK_INT) || p_at(p, MB_TOK_KW_TRUE) || p_at(p, MB_TOK_KW_FALSE) ||
            p_at(p, MB_TOK_CHAR) ||
            (p_at(p, MB_TOK_MINUS) && p_peek(p, 1u)->kind == MB_TOK_INT)) {
            bool is_neg = p_eat(p, MB_TOK_MINUS);
            const MbToken *ctok = p_advance(p);
            MbType *ct = alloc_type(p, MB_TY_CONST_VAL, ctok->span);
            if (ctok->kind == MB_TOK_INT) {
                uint64_t mag = ctok->int_val;
                if (ctok->int_val_hi != 0u || (is_neg && mag > (uint64_t)INT64_MAX + UINT64_C(1))) {
                    vec_free(&args);
                    p_error(p, ctok->span, is_neg ? "negative const argument is out of range for i64" :
                                                   "const argument is out of range for u64");
                    return false;
                }
                /* array_len stores the unsigned bit pattern, including INT64_MIN. */
                ct->array_len = is_neg ? UINT64_C(0) - mag : mag;
                ct->const_is_bool = false;
                ct->prim = is_neg ? MB_PRIM_I64 : MB_PRIM_USIZE;
            } else if (ctok->kind == MB_TOK_CHAR) {
                ct->array_len = ctok->int_val;
                ct->const_is_bool = false;
                ct->prim = MB_PRIM_CHAR;
            } else {
                ct->array_len = (ctok->kind == MB_TOK_KW_TRUE) ? 1u : 0u;
                ct->const_is_bool = true;
                ct->prim = MB_PRIM_BOOL;
            }
            if (!vec_push(&args, &ct)) {
                vec_free(&args);
                p_error(p, ctok->span, "out of memory");
                return false;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
            continue;
        }
        if (p_at(p, MB_TOK_LBRACE)) {
            MbSpan bsp = p_cur(p)->span;
            MbType *ct;
            MbExpr *block = parse_block(p);
            if (block == NULL) {
                vec_free(&args);
                return false;
            }
            ct = alloc_type(p, MB_TY_CONST_VAL, bsp);
            ct->array_len_expr = block;
            ct->prim = MB_PRIM_USIZE;
            if (!vec_push(&args, &ct)) {
                vec_free(&args);
                p_error(p, bsp, "out of memory");
                return false;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
            continue;
        }
        {
            MbType *t;
            MbStr binding_name = mb_str_empty();
            /* Support GAT associated type bindings/bounds `Request<Answer<'s> = A>` / `Assoc<'s>: Bound` */
            if (p_at_ident_or_using(p) && p_peek(p, 1u)->kind == MB_TOK_LT) {
                /* Look ahead past balanced `<...>` to see if followed by `=` or `:` */
                size_t scan = 1u;
                size_t depth = 0u;
                bool is_gat_binding = false;
                while (p->pos + scan < p->token_count) {
                    MbTokKind sk = p_peek(p, scan)->kind;
                    if (sk == MB_TOK_EOF) { break; }
                    if (sk == MB_TOK_LT) { depth += 1; }
                    else if (sk == MB_TOK_SHL) { depth += 2; }
                    else if (sk == MB_TOK_GT) { depth -= 1; }
                    else if (sk == MB_TOK_SHR) {
                        if (depth < 2u) { break; }
                        depth -= 2u;
                    }
                    scan += 1u;
                    if (depth == 0u) {
                        MbTokKind after = p_peek(p, scan)->kind;
                        is_gat_binding = after == MB_TOK_EQ || after == MB_TOK_COLON;
                        break;
                    }
                }
                if (is_gat_binding) {
                    MbType **gat_a = NULL;
                    size_t gat_n = 0u;
                    binding_name = p_advance(p)->text;
                    if (!parse_type_args(p, &gat_a, &gat_n)) {
                        vec_free(&args);
                        return false;
                    }
                    if (p_eat(p, MB_TOK_COLON)) {
                        MbTraitBound *ab = NULL;
                        size_t ab_n = 0u;
                        if (!parse_trait_bounds(p, &ab, &ab_n)) {
                            vec_free(&args);
                            return false;
                        }
                        if (!p_eat(p, MB_TOK_COMMA)) {
                            break;
                        }
                        continue;
                    }
                    if (p_eat(p, MB_TOK_EQ)) {
                        t = parse_type(p);
                        if (t == NULL) {
                            vec_free(&args);
                            return false;
                        }
                        t->assoc_binding_name = binding_name;
                        if (!vec_push(&args, &t)) {
                            vec_free(&args);
                            p_error(p, t->span, "out of memory");
                            return false;
                        }
                        if (!p_eat(p, MB_TOK_COMMA)) {
                            break;
                        }
                        continue;
                    }
                }
            }
            /* Support associated type bindings `Iterator<Item = &T>` and bounds `IntoIterator<IntoIter: ExactSizeIterator>` */
            if (p_at_ident_or_using(p) && p_peek(p, 1u)->kind == MB_TOK_COLON) {
                MbTraitBound *ab = NULL;
                size_t ab_n = 0u;
                (void)p_advance(p);
                (void)p_advance(p);
                if (!parse_trait_bounds(p, &ab, &ab_n)) {
                    vec_free(&args);
                    return false;
                }
                if (!p_eat(p, MB_TOK_COMMA)) {
                    break;
                }
                continue;
            }
            if (p_at_ident_or_using(p) && p_peek(p, 1u)->kind == MB_TOK_EQ) {
                binding_name = p_advance(p)->text;
                (void)p_advance(p);
            }
            t = parse_type(p);
            if (t == NULL) {
                vec_free(&args);
                return false;
            }
            t->assoc_binding_name = binding_name;
            if (!vec_push(&args, &t)) {
                vec_free(&args);
                p_error(p, t->span, "out of memory");
                return false;
            }
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    if (!p_expect_gt(p)) {
        vec_free(&args);
        return false;
    }
    *out_args = (MbType **)vec_freeze(p->arena, &args, 8u, out_count);
    return true;
}

static bool parse_callable_signature(MbParser *p, MbType *ty) {
    MbVec fparams;
    (void)p_advance(p);
    vec_init(&fparams, sizeof(MbType *));
    while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
        MbType *pt = parse_type(p);
        if (pt == NULL) {
            vec_free(&fparams);
            return false;
        }
        if (!vec_push(&fparams, &pt)) {
            vec_free(&fparams);
            p_error(p, ty->span, "out of memory");
            return false;
        }
        if (!p_eat(p, MB_TOK_COMMA)) { break; }
    }
    if (!p_expect(p, MB_TOK_RPAREN)) {
        vec_free(&fparams);
        return false;
    }
    ty->type_args = (MbType **)vec_freeze(p->arena, &fparams, 8u, &ty->type_arg_count);
    if (p_eat(p, MB_TOK_ARROW)) {
        ty->inner = parse_type(p);
        if (ty->inner == NULL) { return false; }
    } else {
        ty->inner = alloc_type(p, MB_TY_PRIM, ty->span);
        ty->inner->prim = MB_PRIM_UNIT;
    }
    return true;
}

static bool parse_trait_bounds(MbParser *p, MbTraitBound **out_bounds, size_t *out_count) {
    MbVec bounds;
    vec_init(&bounds, sizeof(MbTraitBound));
    for (;;) {
        /* Skip optional HRTB `for<'a, 'b>` prefix on trait bound */
        if (p_at(p, MB_TOK_KW_FOR) && p_peek(p, 1u)->kind == MB_TOK_LT) {
            (void)p_advance(p);
            if (!skip_balanced(p, MB_TOK_LT, MB_TOK_GT)) {
                vec_free(&bounds);
                return false;
            }
        }
        if (p_eat(p, MB_TOK_LIFETIME)) {
            /* skip lifetime bound like + 'static */
        } else if (p_eat(p, MB_TOK_QUESTION)) {
            /* skip ?Sized */
            MbPathRef dummy;
            if (!parse_path_ref(p, &dummy)) {
                vec_free(&bounds);
                return false;
            }
        } else if (is_path_segment_tok(p_cur(p)->kind) ||
                   (p_at(p, MB_TOK_COLONCOLON) && is_path_segment_tok(p_peek(p, 1u)->kind))) {
            MbTraitBound b = {0};
            if (!parse_path_ref(p, &b.path)) {
                vec_free(&bounds);
                return false;
            }
            if (p_at(p, MB_TOK_LT)) {
                if (!parse_type_args(p, &b.type_args, &b.type_arg_count)) {
                    vec_free(&bounds);
                    return false;
                }
            } else if (p_at(p, MB_TOK_LPAREN)) {
                MbStr name = b.path.segs[b.path.seg_count - 1u];
                if (mb_str_eq_cstr(name, "Fn") || mb_str_eq_cstr(name, "FnMut") ||
                    mb_str_eq_cstr(name, "FnOnce")) {
                    b.fn_ty = alloc_type(p, MB_TY_IMPL_TRAIT, b.path.span);
                    b.fn_ty->is_fn_trait = true;
                    b.fn_ty->path_segs = b.path.segs;
                    b.fn_ty->path_seg_count = b.path.seg_count;
                    b.fn_ty->name = name;
                    if (!parse_callable_signature(p, b.fn_ty)) {
                        vec_free(&bounds);
                        return false;
                    }
                } else {
                    if (!skip_balanced(p, MB_TOK_LPAREN, MB_TOK_RPAREN)) {
                        vec_free(&bounds);
                        return false;
                    }
                    if (p_eat(p, MB_TOK_ARROW)) {
                        if (parse_type(p) == NULL) {
                            vec_free(&bounds);
                            return false;
                        }
                    }
                }
            }
            if (!vec_push(&bounds, &b)) {
                vec_free(&bounds);
                p_error(p, b.path.span, "out of memory");
                return false;
            }
        } else {
            break;
        }
        if (!p_eat(p, MB_TOK_PLUS)) {
            break;
        }
    }
    *out_bounds = (MbTraitBound *)vec_freeze(p->arena, &bounds, 8u, out_count);
    return true;
}

static bool parse_generic_params(MbParser *p, MbGenericParam **out_params, size_t *out_count) {
    MbVec params;
    *out_params = NULL;
    *out_count = 0u;
    if (!p_eat(p, MB_TOK_LT)) {
        return true;
    }
    vec_init(&params, sizeof(MbGenericParam));
    while (!p_at_gt(p) && !p_at(p, MB_TOK_EOF)) {
        if (!parse_outer_attrs(p, NULL)) {
            vec_free(&params);
            return false;
        }
        if (p_eat(p, MB_TOK_LIFETIME)) {
            if (p_eat(p, MB_TOK_COLON)) {
                while (p_eat(p, MB_TOK_LIFETIME)) {
                    if (!p_eat(p, MB_TOK_PLUS)) { break; }
                }
            }
            if (!p_eat(p, MB_TOK_COMMA)) { break; }
            continue;
        }
        {
            MbGenericParam gp;
            memset(&gp, 0, sizeof(gp));
            if (p_eat(p, MB_TOK_KW_CONST)) {
                /* Const generic param `const N: usize [= default]` */
                gp.is_const = true;
                if (!p_expect_ident(p, &gp.name, &gp.span) || !p_expect(p, MB_TOK_COLON)) {
                    vec_free(&params);
                    return false;
                }
                gp.const_ty = parse_type(p);
                if (gp.const_ty == NULL) {
                    vec_free(&params);
                    return false;
                }
                if (p_eat(p, MB_TOK_EQ)) {
                    /* Stop before the closing angle bracket of a generic parameter list. */
                    gp.default_const_expr = parse_expr(p, 8, false);
                    if (gp.default_const_expr == NULL) {
                        vec_free(&params);
                        return false;
                    }
                }
                if (!vec_push(&params, &gp)) {
                    vec_free(&params);
                    p_error(p, gp.span, "out of memory");
                    return false;
                }
                if (!p_eat(p, MB_TOK_COMMA)) { break; }
                continue;
            }
            if (!p_expect_ident(p, &gp.name, &gp.span)) {
                vec_free(&params);
                return false;
            }
            if (p_eat(p, MB_TOK_COLON)) {
                if (!parse_trait_bounds(p, &gp.bounds, &gp.bound_count)) {
                    vec_free(&params);
                    return false;
                }
            }
            if (p_eat(p, MB_TOK_EQ)) {
                gp.default_ty = parse_type(p);
                if (gp.default_ty == NULL) {
                    vec_free(&params);
                    return false;
                }
            }
            if (!vec_push(&params, &gp)) {
                vec_free(&params);
                p_error(p, gp.span, "out of memory");
                return false;
            }
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    if (!p_expect_gt(p)) {
        vec_free(&params);
        return false;
    }
    *out_params = (MbGenericParam *)vec_freeze(p->arena, &params, 8u, out_count);
    return true;
}

static bool parse_where_bounds(MbParser *p, MbGenericParam *params, size_t param_count,
                               MbVec *outer_params) {
    if (!p_eat(p, MB_TOK_KW_WHERE)) {
        return true;
    }
    while (!p_at(p, MB_TOK_LBRACE) && !p_at(p, MB_TOK_SEMI) && !p_at(p, MB_TOK_EOF)) {
        MbType *lhs_ty;
        MbTraitBound *extra = NULL;
        size_t extra_n = 0u;
        size_t i;
        /* `where using: Trait` and `where using::Item: Trait` are
         * predicates on ordinary identifiers, even after a comma. */
        if (p_at(p, MB_TOK_KW_USING) && p_peek(p, 1u)->kind != MB_TOK_COLON &&
            p_peek(p, 1u)->kind != MB_TOK_COLONCOLON && p_peek(p, 1u)->kind != MB_TOK_LT &&
            p_peek(p, 1u)->kind != MB_TOK_SHL) {
            break;
        }
        /* Generic const expression predicate: `where const { is_flat::<T>() }` */
        if (p_at(p, MB_TOK_KW_CONST) && p_peek(p, 1u)->kind == MB_TOK_LBRACE) {
            (void)p_advance(p);
            if (!skip_balanced(p, MB_TOK_LBRACE, MB_TOK_RBRACE)) {
                return false;
            }
            if (!p_eat(p, MB_TOK_COMMA)) { break; }
            continue;
        }
        /* Lifetime outlives predicate: `'d: 'a + 'b` */
        if (p_eat(p, MB_TOK_LIFETIME)) {
            if (p_eat(p, MB_TOK_COLON)) {
                while (p_eat(p, MB_TOK_LIFETIME)) {
                    if (!p_eat(p, MB_TOK_PLUS)) { break; }
                }
            }
            if (!p_eat(p, MB_TOK_COMMA)) { break; }
            continue;
        }
        lhs_ty = parse_type(p);
        if (lhs_ty == NULL || !p_expect(p, MB_TOK_COLON)) {
            return false;
        }
        if (!parse_trait_bounds(p, &extra, &extra_n)) {
            return false;
        }
        /* Merge where bounds into matching generic param */
        if (lhs_ty->kind == MB_TY_NAMED && lhs_ty->path_seg_count <= 1u) {
            for (i = 0u; i < param_count; i += 1u) {
                if (mb_str_eq(params[i].name, lhs_ty->name) && extra_n > 0u) {
                    size_t total = params[i].bound_count + extra_n;
                    MbTraitBound *merged = (MbTraitBound *)mb_arena_alloc_array(p->arena, total, sizeof(MbTraitBound), 8u);
                    if (params[i].bound_count > 0u) {
                        memcpy(merged, params[i].bounds, params[i].bound_count * sizeof(MbTraitBound));
                    }
                    memcpy(merged + params[i].bound_count, extra, extra_n * sizeof(MbTraitBound));
                    params[i].bounds = merged;
                    params[i].bound_count = total;
                    break;
                }
            }
            if (i == param_count && extra_n > 0u && outer_params != NULL) {
                MbGenericParam param = { .name = lhs_ty->name, .bounds = extra,
                                         .bound_count = extra_n, .span = lhs_ty->span };
                if (!vec_push(outer_params, &param)) {
                    p_error(p, lhs_ty->span, "out of memory");
                    return false;
                }
            }
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    return true;
}

static bool parse_where_clause(MbParser *p, MbGenericParam *params, size_t param_count) {
    return parse_where_bounds(p, params, param_count, NULL);
}

static MbType *parse_type(MbParser *p) {
    const MbToken *tok = p_cur(p);

    /* Skip optional HRTB `for<'a>` prefix on fn-ptr / dyn / impl trait types */
    if (tok->kind == MB_TOK_KW_FOR && p_peek(p, 1u)->kind == MB_TOK_LT) {
        (void)p_advance(p);
        if (!skip_balanced(p, MB_TOK_LT, MB_TOK_GT)) {
            return NULL;
        }
        tok = p_cur(p);
    }

    if (tok->kind == MB_TOK_BANG) {
        MbType *ty = alloc_type(p, MB_TY_PRIM, tok->span);
        ty->prim = MB_PRIM_NEVER;
        (void)p_advance(p);
        return ty;
    }

    /* Qualified associated type projection `<T as Trait>::Assoc` */
    if (p_at_lt(p)) {
        MbSpan sp = tok->span;
        MbType *base;
        MbPathRef tr;
        MbStr aname;
        MbType *ty;
        MbType **trait_args = NULL;
        size_t trait_arg_count = 0u;
        memset(&tr, 0, sizeof(tr));
        (void)p_eat_lt(p);
        base = parse_type(p);
        if (base == NULL) {
            return NULL;
        }
        if (p_eat(p, MB_TOK_KW_AS)) {
            if (!parse_path_ref(p, &tr)) {
                return NULL;
            }
            if (p_at_lt(p) && !parse_type_args(p, &trait_args, &trait_arg_count)) {
                return NULL;
            }
        }
        if (!p_expect_gt(p) || !p_expect(p, MB_TOK_COLONCOLON) || !p_expect_ident(p, &aname, NULL)) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_ASSOC_PROJ, sp);
        ty->inner = base;
        ty->path_segs = tr.segs;
        ty->path_seg_count = tr.seg_count;
        ty->projection_trait_args = trait_args;
        ty->projection_trait_arg_count = trait_arg_count;
        ty->name = aname;
        if (p_at_lt(p)) {
            if (!parse_type_args(p, &ty->type_args, &ty->type_arg_count)) {
                return NULL;
            }
        }
        while (p_at(p, MB_TOK_COLONCOLON) && is_ident_or_using(p_peek(p, 1u)->kind)) {
            MbStr sub_name;
            MbType *sub = alloc_type(p, MB_TY_ASSOC_PROJ, sp);
            (void)p_advance(p); /* '::' */
            if (!p_expect_ident(p, &sub_name, NULL)) {
                return NULL;
            }
            sub->inner = ty;
            sub->name = sub_name;
            if (p_at_lt(p)) {
                if (!parse_type_args(p, &sub->type_args, &sub->type_arg_count)) {
                    return NULL;
                }
            }
            ty = sub;
        }
        return ty;
    }

    /* `impl [for<'a>] Trait[(Args) -> Ret] [+ Bounds]` */
    if (tok->kind == MB_TOK_KW_IMPL) {
        MbSpan sp = tok->span;
        MbPathRef path;
        MbType *ty;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_KW_FOR)) {
            MbGenericParam *dummy_g = NULL;
            size_t dummy_gn = 0u;
            if (!parse_generic_params(p, &dummy_g, &dummy_gn)) {
                return NULL;
            }
        }
        if (!parse_path_ref(p, &path)) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_IMPL_TRAIT, sp);
        ty->path_segs = path.segs;
        ty->path_seg_count = path.seg_count;
        ty->name = path.segs[path.seg_count - 1u];
        if (p_at(p, MB_TOK_LPAREN)) {
            ty->is_fn_trait = true;
            if (!parse_callable_signature(p, ty)) {
                return NULL;
            }
        } else if (p_at(p, MB_TOK_LT)) {
            if (!parse_type_args(p, &ty->type_args, &ty->type_arg_count)) {
                return NULL;
            }
        }
        /* Skip trailing `+ Send + Sync + ?Sized + 'static + use<'a>` bounds */
        while (p_eat(p, MB_TOK_PLUS)) {
            if (p_eat(p, MB_TOK_LIFETIME)) { continue; }
            if (p_eat(p, MB_TOK_QUESTION)) {
                MbPathRef dummy_q;
                if (!parse_path_ref(p, &dummy_q)) { return NULL; }
                continue;
            }
            if (p_at(p, MB_TOK_KW_FOR) && p_peek(p, 1u)->kind == MB_TOK_LT) {
                (void)p_advance(p);
                if (!skip_balanced(p, MB_TOK_LT, MB_TOK_GT)) { return NULL; }
            }
            if (p_eat(p, MB_TOK_KW_USE)) {
                if (p_at_lt(p)) {
                    MbType **da = NULL;
                    size_t dn = 0u;
                    if (!parse_type_args(p, &da, &dn)) { return NULL; }
                }
                continue;
            }
            {
                MbPathRef dummy_b;
                if (!parse_path_ref(p, &dummy_b)) { return NULL; }
                if (p_at_lt(p)) {
                    MbType **da = NULL;
                    size_t dn = 0u;
                    if (!parse_type_args(p, &da, &dn)) { return NULL; }
                } else if (p_at(p, MB_TOK_LPAREN)) {
                    if (!skip_balanced(p, MB_TOK_LPAREN, MB_TOK_RPAREN)) { return NULL; }
                    if (p_eat(p, MB_TOK_ARROW)) {
                        if (parse_type(p) == NULL) { return NULL; }
                    }
                }
            }
        }
        return ty;
    }

    /* `dyn Trait [+ Send + Sync + 'a]` */
    if (tok->kind == MB_TOK_KW_DYN) {
        MbSpan sp = tok->span;
        MbPathRef path;
        MbType *ty;
        (void)p_advance(p);
        if (!parse_path_ref(p, &path)) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_DYN_TRAIT, sp);
        ty->path_segs = path.segs;
        ty->path_seg_count = path.seg_count;
        ty->name = path.segs[path.seg_count - 1u];
        if (p_at(p, MB_TOK_LPAREN)) {
            ty->is_fn_trait = mb_str_eq_cstr(ty->name, "Fn") ||
                              mb_str_eq_cstr(ty->name, "FnMut") ||
                              mb_str_eq_cstr(ty->name, "FnOnce");
            MbVec fparams;
            (void)p_advance(p);
            vec_init(&fparams, sizeof(MbType *));
            while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                MbType *pt = parse_type(p);
                if (pt == NULL) {
                    vec_free(&fparams);
                    return NULL;
                }
                if (!vec_push(&fparams, &pt)) {
                    vec_free(&fparams);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
                if (!p_eat(p, MB_TOK_COMMA)) { break; }
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                vec_free(&fparams);
                return NULL;
            }
            ty->type_args = (MbType **)vec_freeze(p->arena, &fparams, 8u, &ty->type_arg_count);
            if (p_eat(p, MB_TOK_ARROW)) {
                ty->inner = parse_type(p);
                if (ty->inner == NULL) { return NULL; }
            } else if (ty->is_fn_trait) {
                ty->inner = alloc_type(p, MB_TY_PRIM, sp);
                ty->inner->prim = MB_PRIM_UNIT;
            }
        } else if (p_at_lt(p)) {
            if (!parse_type_args(p, &ty->type_args, &ty->type_arg_count)) {
                return NULL;
            }
        }
        while (p_eat(p, MB_TOK_PLUS)) {
            if (p_eat(p, MB_TOK_LIFETIME)) { continue; }
            if (p_eat(p, MB_TOK_QUESTION)) {
                MbPathRef dummy_q;
                if (!parse_path_ref(p, &dummy_q)) { return NULL; }
                continue;
            }
            if (p_at(p, MB_TOK_KW_FOR) && p_peek(p, 1u)->kind == MB_TOK_LT) {
                (void)p_advance(p);
                if (!skip_balanced(p, MB_TOK_LT, MB_TOK_GT)) { return NULL; }
            }
            {
                MbPathRef dummy_b;
                if (!parse_path_ref(p, &dummy_b)) { return NULL; }
                if (p_at(p, MB_TOK_LT)) {
                    MbType **da = NULL;
                    size_t dn = 0u;
                    if (!parse_type_args(p, &da, &dn)) { return NULL; }
                }
            }
        }
        return ty;
    }

    /* Function pointer type `[unsafe] [extern ["ABI"]] fn(A, B, ...) -> R` */
    if (tok->kind == MB_TOK_KW_FN ||
        tok->kind == MB_TOK_KW_EXTERN ||
        (tok->kind == MB_TOK_KW_UNSAFE &&
         (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_EXTERN))) {
        MbSpan sp = tok->span;
        MbVec fparams;
        MbType *ty;
        (void)p_eat(p, MB_TOK_KW_UNSAFE);
        if (p_eat(p, MB_TOK_KW_EXTERN)) {
            (void)p_eat(p, MB_TOK_STRING);
        }
        if (!p_expect(p, MB_TOK_KW_FN)) { return NULL; }
        if (!p_expect(p, MB_TOK_LPAREN)) { return NULL; }
        vec_init(&fparams, sizeof(MbType *));
        while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
            MbType *pt;
            if (p_eat(p, MB_TOK_DOTDOTDOT)) {
                (void)p_eat(p, MB_TOK_COMMA);
                break;
            }
            /* Support optional named fn-pointer parameters `fn(header: NonNull<H>, args: ...)` */
            if (p_at(p, MB_TOK_KW_MUT) && is_ident_or_using(p_peek(p, 1u)->kind) &&
                p_peek(p, 2u)->kind == MB_TOK_COLON) {
                (void)p_advance(p);
                (void)p_advance(p);
                (void)p_advance(p);
            } else if (is_ident_or_using(p_cur(p)->kind) && p_peek(p, 1u)->kind == MB_TOK_COLON) {
                (void)p_advance(p);
                (void)p_advance(p);
            }
            if (p_eat(p, MB_TOK_DOTDOTDOT)) {
                (void)p_eat(p, MB_TOK_COMMA);
                break;
            }
            pt = parse_type(p);
            if (pt == NULL) {
                vec_free(&fparams);
                return NULL;
            }
            if (!vec_push(&fparams, &pt)) {
                vec_free(&fparams);
                p_error(p, sp, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) { break; }
        }
        if (!p_expect(p, MB_TOK_RPAREN)) {
            vec_free(&fparams);
            return NULL;
        }
        ty = alloc_type(p, MB_TY_FN_PTR, sp);
        ty->type_args = (MbType **)vec_freeze(p->arena, &fparams, 8u, &ty->type_arg_count);
        if (p_eat(p, MB_TOK_ARROW)) {
            ty->inner = parse_type(p);
            if (ty->inner == NULL) { return NULL; }
        } else {
            ty->inner = alloc_type(p, MB_TY_PRIM, sp);
            ty->inner->prim = MB_PRIM_UNIT;
        }
        return ty;
    }

    if (tok->kind == MB_TOK_LPAREN) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_RPAREN)) {
            MbType *ty = alloc_type(p, MB_TY_PRIM, sp);
            ty->prim = MB_PRIM_UNIT;
            return ty;
        }
        {
            MbType *first = parse_type(p);
            if (first == NULL) {
                return NULL;
            }
            if (p_eat(p, MB_TOK_COMMA)) {
                MbVec elems;
                MbType *tup;
                vec_init(&elems, sizeof(MbType *));
                if (!vec_push(&elems, &first)) {
                    vec_free(&elems);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
                while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                    MbType *el = parse_type(p);
                    if (el == NULL) {
                        vec_free(&elems);
                        return NULL;
                    }
                    if (!vec_push(&elems, &el)) {
                        vec_free(&elems);
                        p_error(p, sp, "out of memory");
                        return NULL;
                    }
                    if (!p_eat(p, MB_TOK_COMMA)) {
                        break;
                    }
                }
                if (!p_expect(p, MB_TOK_RPAREN)) {
                    vec_free(&elems);
                    return NULL;
                }
                tup = alloc_type(p, MB_TY_TUPLE, sp);
                tup->type_args = (MbType **)vec_freeze(p->arena, &elems, 8u, &tup->type_arg_count);
                return tup;
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                return NULL;
            }
            return first;
        }
    }

    if (tok->kind == MB_TOK_STAR) {
        MbSpan sp = tok->span;
        bool is_mut = false;
        MbType *inner;
        MbType *ty;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_KW_MUT)) {
            is_mut = true;
        } else if (p_eat(p, MB_TOK_KW_CONST)) {
            is_mut = false;
        } else {
            p_error_expected(p, "'const' or 'mut' after '*' in raw pointer type");
            return NULL;
        }
        inner = parse_type(p);
        if (inner == NULL) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_RAW_PTR, sp);
        ty->is_mut = is_mut;
        ty->inner = inner;
        return ty;
    }

    if (tok->kind == MB_TOK_AMP || tok->kind == MB_TOK_ANDAND) {
        MbSpan sp = tok->span;
        bool is_double = (tok->kind == MB_TOK_ANDAND);
        bool is_mut = false;
        MbType *res = NULL;
        (void)p_advance(p);
        (void)p_eat(p, MB_TOK_LIFETIME);
        if (p_eat(p, MB_TOK_KW_MUT)) {
            is_mut = true;
        }
        if (p_at(p, MB_TOK_LBRACKET)) {
            MbType *elem;
            (void)p_advance(p);
            elem = parse_type(p);
            if (elem == NULL) {
                return NULL;
            }
            if (p_eat(p, MB_TOK_SEMI)) {
                /* Reference to fixed-size array `&[T; N]` / `&mut [T; N]` */
                MbType *arr = alloc_type(p, MB_TY_ARRAY, sp);
                arr->inner = elem;
                if (p_at(p, MB_TOK_INT) && p_cur(p)->int_val_hi == 0u && p_peek(p, 1u)->kind == MB_TOK_RBRACKET) {
                    arr->array_len = p_cur(p)->int_val;
                    (void)p_advance(p);
                } else if (p_at(p, MB_TOK_IDENT) && p_peek(p, 1u)->kind == MB_TOK_RBRACKET) {
                    arr->array_len_const = p_cur(p)->text;
                    (void)p_advance(p);
                } else {
                    MbExpr *len_e = parse_expr(p, 1, true);
                    if (len_e == NULL) {
                        return NULL;
                    }
                    if (len_e->kind == MB_EXPR_INT && len_e->int_val_hi == 0u) {
                        arr->array_len = len_e->int_val;
                    } else if (len_e->kind == MB_EXPR_IDENT) {
                        arr->array_len_const = len_e->name;
                    } else if (len_e->kind == MB_EXPR_PATH && len_e->path_seg_count == 1u) {
                        arr->array_len_const = len_e->path_segs[0];
                    } else {
                        arr->array_len_expr = len_e;
                    }
                }
                if (!p_expect(p, MB_TOK_RBRACKET)) {
                    return NULL;
                }
                res = alloc_type(p, MB_TY_REF, sp);
                res->is_mut = is_mut;
                res->inner = arr;
            } else {
                if (!p_expect(p, MB_TOK_RBRACKET)) {
                    return NULL;
                }
                res = alloc_type(p, MB_TY_SLICE, sp);
                res->is_mut = is_mut;
                res->inner = elem;
            }
        } else {
            MbType *inner = parse_type(p);
            if (inner == NULL) {
                return NULL;
            }
            res = alloc_type(p, MB_TY_REF, sp);
            res->is_mut = is_mut;
            res->inner = inner;
        }
        if (is_double) {
            MbType *outer = alloc_type(p, MB_TY_REF, sp);
            outer->is_mut = false;
            outer->inner = res;
            return outer;
        }
        return res;
    }

    if (tok->kind == MB_TOK_LBRACKET) {
        MbSpan sp = tok->span;
        MbType *elem;
        MbType *ty;
        (void)p_advance(p);
        elem = parse_type(p);
        if (elem == NULL) {
            return NULL;
        }
        if (p_eat(p, MB_TOK_RBRACKET)) {
            /* Unsized slice type `[T]` (e.g. `impl<T> Trait for [T]`, `struct OsStr { bytes: [u8] }`) */
            ty = alloc_type(p, MB_TY_SLICE, sp);
            ty->is_unsized_slice = true;
            ty->inner = elem;
            return ty;
        }
        if (!p_expect(p, MB_TOK_SEMI)) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_ARRAY, sp);
        ty->inner = elem;
        if (p_at(p, MB_TOK_INT) && p_cur(p)->int_val_hi == 0u && p_peek(p, 1u)->kind == MB_TOK_RBRACKET) {
            ty->array_len = p_cur(p)->int_val;
            (void)p_advance(p);
        } else if (p_at(p, MB_TOK_IDENT) && p_peek(p, 1u)->kind == MB_TOK_RBRACKET) {
            ty->array_len_const = p_cur(p)->text;
            (void)p_advance(p);
        } else {
            MbExpr *len_e = parse_expr(p, 1, true);
            if (len_e == NULL) {
                return NULL;
            }
            if (len_e->kind == MB_EXPR_INT && len_e->int_val_hi == 0u) {
                ty->array_len = len_e->int_val;
            } else if (len_e->kind == MB_EXPR_IDENT) {
                ty->array_len_const = len_e->name;
            } else if (len_e->kind == MB_EXPR_PATH && len_e->path_seg_count == 1u) {
                ty->array_len_const = len_e->path_segs[0];
            } else {
                ty->array_len_expr = len_e;
            }
        }
        if (!p_expect(p, MB_TOK_RBRACKET)) {
            return NULL;
        }
        return ty;
    }

    if (is_path_segment_tok(tok->kind) ||
        (tok->kind == MB_TOK_COLONCOLON && is_path_segment_tok(p_peek(p, 1u)->kind))) {
        MbPathRef path;
        MbType *ty;
        if (!parse_path_ref(p, &path)) {
            return NULL;
        }
        if (path.seg_count == 1u && !p_at_lt(p)) {
            MbPrimKind prim = parse_prim_name(path.segs[0]);
            if (tok->kind == MB_TOK_IDENT && mb_str_eq_cstr(path.segs[0], "_")) {
                return alloc_type(p, MB_TY_INFER, path.span);
            }
            if (prim != MB_PRIM_NONE) {
                ty = alloc_type(p, MB_TY_PRIM, path.span);
                ty->prim = prim;
                return ty;
            }
        }
        ty = alloc_type(p, MB_TY_NAMED, path.span);
        ty->path_segs = path.segs;
        ty->path_seg_count = path.seg_count;
        ty->name = path.segs[path.seg_count - 1u];
        if (p_at_lt(p)) {
            if (!parse_type_args(p, &ty->type_args, &ty->type_arg_count)) {
                return NULL;
            }
        }
        return ty;
    }

    p_error_expected(p, "type");
    return NULL;
}

static MbPat *parse_pattern(MbParser *p);

static bool starts_range_bound(MbTokKind kind) {
    return kind == MB_TOK_MINUS || kind == MB_TOK_INT || kind == MB_TOK_CHAR ||
           kind == MB_TOK_COLONCOLON || is_path_segment_tok(kind);
}

static bool eat_rest_pattern(MbParser *p) {
    return p_at(p, MB_TOK_DOTDOT) && !starts_range_bound(p_peek(p, 1u)->kind) &&
           p_eat(p, MB_TOK_DOTDOT);
}

static MbPat *parse_pattern_range(MbParser *p, MbPat *pat) {
    pat->range_inclusive = p_advance(p)->kind == MB_TOK_DOTDOTEQ;
    if (!pat->range_inclusive && !starts_range_bound(p_cur(p)->kind)) {
        if (pat->range_no_start) {
            pat->kind = MB_PAT_WILDCARD;
        } else {
            pat->range_no_end = true;
        }
    } else if (is_path_segment_tok(p_cur(p)->kind) || p_at(p, MB_TOK_COLONCOLON)) {
        MbPathRef path;
        if (!parse_path_ref(p, &path)) { return NULL; }
        pat->range_end_segs = path.segs;
        pat->range_end_seg_count = path.seg_count;
    } else {
        const MbToken *end;
        pat->range_end_neg = p_eat(p, MB_TOK_MINUS);
        if (!pat->range_end_neg && p_at(p, MB_TOK_CHAR) &&
            (pat->range_no_start || pat->range_is_char || pat->path_seg_count != 0u)) {
            pat->range_is_char = true;
        } else if (pat->range_is_char || !p_at(p, MB_TOK_INT)) {
            p_error_expected(p, "upper bound in range pattern");
            return NULL;
        }
        end = p_advance(p);
        pat->range_end_val = end->int_val;
        pat->range_end_val_hi = end->int_val_hi;
        pat->range_end_suffix = end->int_suffix;
    }
    return pat;
}

static MbPat *parse_single_pattern(MbParser *p) {
    const MbToken *tok = p_cur(p);

    if (tok->kind == MB_TOK_AMP || tok->kind == MB_TOK_ANDAND) {
        MbSpan sp = tok->span;
        bool is_double = (tok->kind == MB_TOK_ANDAND);
        MbPat *inner;
        MbPat *pat;
        bool is_mut_ref = false;
        (void)p_advance(p);
        is_mut_ref = p_eat(p, MB_TOK_KW_MUT);
        inner = parse_single_pattern(p);
        if (inner == NULL) {
            return NULL;
        }
        pat = alloc_pat(p, MB_PAT_REF, sp);
        pat->is_mut = is_mut_ref;
        pat->inner = inner;
        if (is_double) {
            MbPat *outer = alloc_pat(p, MB_PAT_REF, sp);
            outer->is_mut = false;
            outer->inner = pat;
            return outer;
        }
        return pat;
    }

    if (tok->kind == MB_TOK_LBRACKET) {
        MbSpan sp = tok->span;
        MbVec subs;
        MbPat *pat;
        bool has_rest = false;
        (void)p_advance(p);
        vec_init(&subs, sizeof(MbPat *));
        while (!p_at(p, MB_TOK_RBRACKET) && !p_at(p, MB_TOK_EOF)) {
            MbPat *sub;
            if (eat_rest_pattern(p)) {
                /* Keep the rest position even without a binding. Elements
                 * after it are indexed from the end of the scrutinee. */
                sub = alloc_pat(p, MB_PAT_WILDCARD, sp);
                sub->has_rest = true;
            } else {
                sub = parse_pattern(p);
            }
            if (sub == NULL) {
                vec_free(&subs);
                return NULL;
            }
            if (mb_pat_is_slice_rest(sub)) {
                if (has_rest) {
                    vec_free(&subs);
                    p_error(p, sub->span, "multiple rest patterns in array or slice");
                    return NULL;
                }
                has_rest = true;
            }
            if (!vec_push(&subs, &sub)) {
                vec_free(&subs);
                p_error(p, sp, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
        }
        if (!p_expect(p, MB_TOK_RBRACKET)) {
            vec_free(&subs);
            return NULL;
        }
        pat = alloc_pat(p, MB_PAT_ARRAY, sp);
        pat->has_rest = has_rest;
        pat->sub_pats = (MbPat **)vec_freeze(p->arena, &subs, 8u, &pat->sub_pat_count);
        return pat;
    }

    if (tok->kind == MB_TOK_LPAREN) {
        MbSpan sp = tok->span;
        MbVec subs;
        MbPat *pat;
        bool has_rest = false;
        bool has_comma = false;
        (void)p_advance(p);
        vec_init(&subs, sizeof(MbPat *));
        while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
            MbPat *sub;
            if (eat_rest_pattern(p)) {
                has_rest = true;
                (void)p_eat(p, MB_TOK_COMMA);
                break;
            }
            sub = parse_pattern(p);
            if (sub == NULL) {
                vec_free(&subs);
                return NULL;
            }
            if (!vec_push(&subs, &sub)) {
                vec_free(&subs);
                p_error(p, sp, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
            has_comma = true;
        }
        if (!p_expect(p, MB_TOK_RPAREN)) {
            vec_free(&subs);
            return NULL;
        }
        if (subs.len == 1u && !has_comma && !has_rest) {
            MbPat *only = ((MbPat **)subs.data)[0];
            vec_free(&subs);
            return only;
        }
        pat = alloc_pat(p, MB_PAT_TUPLE, sp);
        pat->has_rest = has_rest;
        pat->sub_pats = (MbPat **)vec_freeze(p->arena, &subs, 8u, &pat->sub_pat_count);
        return pat;
    }

    if (tok->kind == MB_TOK_DOTDOTEQ || tok->kind == MB_TOK_DOTDOT) {
        MbPat *pat = alloc_pat(p, MB_PAT_RANGE, tok->span);
        pat->range_no_start = true;
        return parse_pattern_range(p, pat);
    }

    if (tok->kind == MB_TOK_MINUS || tok->kind == MB_TOK_INT || tok->kind == MB_TOK_CHAR) {
        bool is_char = tok->kind == MB_TOK_CHAR;
        MbPat *pat = alloc_pat(p, is_char ? MB_PAT_CHAR : MB_PAT_INT, tok->span);
        pat->is_neg = p_eat(p, MB_TOK_MINUS);
        if (pat->is_neg && !p_at(p, MB_TOK_INT)) {
            p_error_expected(p, "integer literal after '-' in pattern");
            return NULL;
        }
        tok = p_advance(p);
        pat->int_val = tok->int_val;
        pat->int_val_hi = tok->int_val_hi;
        if (is_char) { pat->char_val = (uint32_t)tok->int_val; }
        if (p_at(p, MB_TOK_DOTDOTEQ) || p_at(p, MB_TOK_DOTDOT)) {
            pat->kind = MB_PAT_RANGE;
            pat->range_is_char = is_char;
            pat->range_start_suffix = tok->int_suffix;
            return parse_pattern_range(p, pat);
        }
        return pat;
    }

    if (tok->kind == MB_TOK_KW_TRUE || tok->kind == MB_TOK_KW_FALSE) {
        MbPat *pat = alloc_pat(p, MB_PAT_BOOL, tok->span);
        pat->bool_val = (tok->kind == MB_TOK_KW_TRUE);
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_STRING || tok->kind == MB_TOK_BYTE_STRING) {
        MbPat *pat = alloc_pat(p, MB_PAT_STR, tok->span);
        pat->name = tok->str_val;
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_KW_REF || tok->kind == MB_TOK_KW_MUT) {
        MbSpan sp = tok->span;
        bool is_ref = p_eat(p, MB_TOK_KW_REF);
        bool is_mut = p_eat(p, MB_TOK_KW_MUT);
        MbStr name;
        MbPat *pat;
        if (!p_expect_ident(p, &name, NULL)) {
            return NULL;
        }
        if (p_eat(p, MB_TOK_AT)) {
            if (eat_rest_pattern(p)) {
                pat = alloc_pat(p, MB_PAT_IDENT, sp);
                pat->has_rest = true;
            } else {
                MbPat *sub = parse_single_pattern(p);
                if (sub == NULL) { return NULL; }
                pat = alloc_pat(p, MB_PAT_BIND_AT, sp);
                pat->inner = sub;
            }
        } else {
            pat = alloc_pat(p, MB_PAT_IDENT, sp);
        }
        pat->name = name;
        pat->is_ref = is_ref;
        pat->is_mut = is_mut;
        pat->is_ref_mut = is_ref && is_mut;
        return pat;
    }

    /* Blaze inferred enum-variant pattern: `.Variant`, `.Variant(x)`, `.Variant { f }` */
    if (tok->kind == MB_TOK_DOT && is_ident_or_using(p_peek(p, 1u)->kind)) {
        (void)p_advance(p); /* '.' */
        tok = p_cur(p);
    }

    if (is_path_segment_tok(tok->kind) ||
        (tok->kind == MB_TOK_COLONCOLON && is_path_segment_tok(p_peek(p, 1u)->kind))) {
        MbPathRef path;
        if (!parse_path_ref(p, &path)) {
            return NULL;
        }
        if (path.seg_count == 1u && mb_str_eq_cstr(path.segs[0], "_")) {
            return alloc_pat(p, MB_PAT_WILDCARD, path.span);
        }
        if (path.seg_count == 1u && p_eat(p, MB_TOK_AT)) {
            MbPat *sub;
            MbPat *pat;
            if (eat_rest_pattern(p)) {
                /* Subslice rest binding `rest @ ..` inside slice pattern */
                pat = alloc_pat(p, MB_PAT_IDENT, path.span);
                pat->name = path.segs[0];
                pat->has_rest = true;
                return pat;
            }
            sub = parse_single_pattern(p);
            if (sub == NULL) { return NULL; }
            pat = alloc_pat(p, MB_PAT_BIND_AT, path.span);
            pat->name = path.segs[0];
            pat->inner = sub;
            return pat;
        }
        if (p_at(p, MB_TOK_DOTDOTEQ) || p_at(p, MB_TOK_DOTDOT)) {
            MbPat *pat = alloc_pat(p, MB_PAT_RANGE, path.span);
            pat->path_segs = path.segs;
            pat->path_seg_count = path.seg_count;
            return parse_pattern_range(p, pat);
        }
        if (path.seg_count >= 2u || p_at(p, MB_TOK_LPAREN) || p_at(p, MB_TOK_LBRACE)) {
            MbPat *pat = alloc_pat(p, MB_PAT_VARIANT, path.span);
            pat->path_segs = path.segs;
            pat->path_seg_count = path.seg_count;
            pat->var_kind = MB_VAR_UNIT;
            if (p_eat(p, MB_TOK_LPAREN)) {
                MbVec subs;
                MbVec binds;
                bool all_simple = true;
                vec_init(&subs, sizeof(MbPat *));
                vec_init(&binds, sizeof(MbStr));
                pat->var_kind = MB_VAR_TUPLE;
                while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                    MbPat *sub;
                    if (eat_rest_pattern(p)) {
                        pat->has_rest = true;
                        (void)p_eat(p, MB_TOK_COMMA);
                        break;
                    }
                    sub = parse_pattern(p);
                    if (sub == NULL) {
                        vec_free(&subs);
                        vec_free(&binds);
                        return NULL;
                    }
                    if (!vec_push(&subs, &sub)) {
                        vec_free(&subs);
                        vec_free(&binds);
                        p_error(p, pat->span, "out of memory");
                        return NULL;
                    }
                    if ((sub->kind == MB_PAT_IDENT && !sub->is_ref) || sub->kind == MB_PAT_WILDCARD) {
                        MbStr bind = sub->kind == MB_PAT_IDENT ? sub->name : mb_str_from_cstr("_");
                        if (all_simple && !vec_push(&binds, &bind)) {
                            vec_free(&subs);
                            vec_free(&binds);
                            p_error(p, pat->span, "out of memory");
                            return NULL;
                        }
                    } else {
                        all_simple = false;
                    }
                    if (!p_eat(p, MB_TOK_COMMA)) {
                        break;
                    }
                }
                if (!p_expect(p, MB_TOK_RPAREN)) {
                    vec_free(&subs);
                    vec_free(&binds);
                    return NULL;
                }
                pat->sub_pats = (MbPat **)vec_freeze(p->arena, &subs, 8u, &pat->sub_pat_count);
                if (all_simple && !pat->has_rest) {
                    pat->tuple_binds = (MbStr *)vec_freeze(p->arena, &binds, 8u, &pat->tuple_bind_count);
                } else {
                    vec_free(&binds);
                }
            } else if (p_eat(p, MB_TOK_LBRACE)) {
                MbVec fpats;
                vec_init(&fpats, sizeof(MbFieldPat));
                pat->var_kind = MB_VAR_STRUCT;
                while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
                    if (!parse_outer_attrs(p, NULL)) {
                        vec_free(&fpats);
                        return NULL;
                    }
                    if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
                        break;
                    }
                    if (p_eat(p, MB_TOK_DOTDOT)) {
                        pat->has_rest = true;
                        (void)p_eat(p, MB_TOK_COMMA);
                        break;
                    }
                    {
                        MbFieldPat fp;
                        bool f_ref = false;
                        bool f_mut = false;
                        memset(&fp, 0, sizeof(fp));
                        f_ref = p_eat(p, MB_TOK_KW_REF);
                        f_mut = p_eat(p, MB_TOK_KW_MUT);
                        if (!p_expect_ident(p, &fp.field_name, &fp.span)) {
                            vec_free(&fpats);
                            return NULL;
                        }
                        if (p_eat(p, MB_TOK_COLON)) {
                            fp.pat = parse_pattern(p);
                            if (fp.pat == NULL) {
                                vec_free(&fpats);
                                return NULL;
                            }
                            if (fp.pat->kind == MB_PAT_IDENT && !fp.pat->is_ref) {
                                fp.bind_name = fp.pat->name;
                            } else if (fp.pat->kind == MB_PAT_WILDCARD) {
                                fp.bind_name = mb_str_from_cstr("_");
                            }
                        } else {
                            fp.bind_name = fp.field_name;
                            fp.pat = alloc_pat(p, MB_PAT_IDENT, fp.span);
                            fp.pat->name = fp.field_name;
                            fp.pat->is_ref = f_ref;
                            fp.pat->is_mut = f_mut;
                            fp.pat->is_ref_mut = f_ref && f_mut;
                        }
                        if (!vec_push(&fpats, &fp)) {
                            vec_free(&fpats);
                            p_error(p, fp.span, "out of memory");
                            return NULL;
                        }
                    }
                    if (!p_eat(p, MB_TOK_COMMA)) {
                        break;
                    }
                }
                if (!p_expect(p, MB_TOK_RBRACE)) {
                    vec_free(&fpats);
                    return NULL;
                }
                pat->field_pats = (MbFieldPat *)vec_freeze(p->arena, &fpats, 8u, &pat->field_pat_count);
            }
            return pat;
        }
        {
            MbPat *pat = alloc_pat(p, MB_PAT_IDENT, path.span);
            pat->name = path.segs[0];
            return pat;
        }
    }

    p_error_expected(p, "pattern");
    return NULL;
}

static MbPat *parse_pattern(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbPat *first;
    (void)p_eat(p, MB_TOK_PIPE); /* optional leading '|' */
    first = parse_single_pattern(p);
    if (first == NULL) {
        return NULL;
    }
    if (p_at(p, MB_TOK_PIPE)) {
        MbVec alts;
        MbPat *or_pat;
        vec_init(&alts, sizeof(MbPat *));
        if (!vec_push(&alts, &first)) {
            vec_free(&alts);
            p_error(p, sp, "out of memory");
            return NULL;
        }
        while (p_eat(p, MB_TOK_PIPE)) {
            MbPat *alt = parse_single_pattern(p);
            if (alt == NULL) {
                vec_free(&alts);
                return NULL;
            }
            if (!vec_push(&alts, &alt)) {
                vec_free(&alts);
                p_error(p, alt->span, "out of memory");
                return NULL;
            }
        }
        or_pat = alloc_pat(p, MB_PAT_OR, sp);
        or_pat->sub_pats = (MbPat **)vec_freeze(p->arena, &alts, 8u, &or_pat->sub_pat_count);
        return or_pat;
    }
    return first;
}

static bool expr_ends_with_block(const MbExpr *e) {
    if (e == NULL) {
        return false;
    }
    return (e->kind == MB_EXPR_BLOCK && !e->is_pipe_block) ||
           e->kind == MB_EXPR_IF ||
           e->kind == MB_EXPR_WHILE ||
           e->kind == MB_EXPR_FOR ||
           e->kind == MB_EXPR_LOOP ||
           e->kind == MB_EXPR_MATCH;
}

static MbExpr *parse_struct_lit_body(
    MbParser *p,
    MbSpan sp,
    MbStr *segs,
    size_t seg_count,
    MbType **type_args,
    size_t type_arg_count
) {
    MbVec fields;
    MbExpr *struct_base = NULL;
    bool has_default_rest = false;
    MbExpr *e;
    if (!p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }
    vec_init(&fields, sizeof(MbFieldInit));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbFieldInit fi;
        if (!parse_outer_attrs(p, NULL)) {
            vec_free(&fields);
            return NULL;
        }
        if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (p_eat(p, MB_TOK_DOTDOT)) {
            has_default_rest = p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_COMMA);
            if (!has_default_rest) {
                struct_base = parse_expr(p, 1, true);
                if (struct_base == NULL) {
                    vec_free(&fields);
                    return NULL;
                }
            }
            (void)p_eat(p, MB_TOK_COMMA);
            break;
        }
        memset(&fi, 0, sizeof(fi));
        if (!p_expect_ident(p, &fi.name, &fi.span)) {
            vec_free(&fields);
            return NULL;
        }
        if (p_eat(p, MB_TOK_COLON)) {
            fi.value = parse_expr(p, 1, true);
            if (fi.value == NULL) {
                vec_free(&fields);
                return NULL;
            }
        } else {
            fi.value = alloc_expr(p, MB_EXPR_IDENT, fi.span);
            fi.value->name = fi.name;
        }
        if (!vec_push(&fields, &fi)) {
            vec_free(&fields);
            p_error(p, fi.span, "out of memory");
            return NULL;
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&fields);
        return NULL;
    }
    e = alloc_expr(p, MB_EXPR_STRUCT_LIT, sp);
    e->path_segs = segs;
    e->path_seg_count = seg_count;
    e->type_args = type_args;
    e->type_arg_count = type_arg_count;
    e->fields = (MbFieldInit *)vec_freeze(p->arena, &fields, 8u, &e->field_count);
    e->struct_base = struct_base;
    e->has_default_rest = has_default_rest;
    return e;
}

typedef struct MbIfChainItem {
    bool is_let;
    MbSpan span;
    MbPat *pat;
    MbExpr *expr;
} MbIfChainItem;

static bool at_pipe(const MbParser *p, size_t ahead) {
    const MbToken *bar = p_peek(p, ahead);
    const MbToken *gt = p_peek(p, ahead + 1u);
    return bar->kind == MB_TOK_PIPE && gt->kind == MB_TOK_GT &&
           gt->span.offset >= bar->span.offset &&
           gt->span.offset - bar->span.offset == bar->span.len;
}

/* A plain condition uses the expression parser's normal || and && precedence.
 * Only an && followed by let starts another binding. After a binding, keep
 * top-level || out of the chain and leave each && to the chain parser. */
static bool parse_condition(MbParser *p, MbIfChainItem *chain, size_t *len,
                            bool *has_let, bool allow_struct_lit) {
    do {
        MbIfChainItem *item;
        if (*len == 32u) {
            p_error(p, p_cur(p)->span, "too many conditions in let chain");
            return false;
        }
        item = &chain[(*len)++];
        memset(item, 0, sizeof(*item));
        item->span = p_cur(p)->span;
        item->is_let = p_eat(p, MB_TOK_KW_LET);
        if (item->is_let) {
            *has_let = true;
            item->pat = parse_pattern(p);
            if (item->pat == NULL || !p_expect(p, MB_TOK_EQ)) {
                return false;
            }
        }
        item->expr = parse_expr(p, *has_let ? 6 : 5, allow_struct_lit);
        if (item->expr == NULL) {
            return false;
        }
        /* Parentheses are erased from the AST. Observe an outer || here,
         * before folding it, so (a || b) && let ... remains legal. */
        if (p_at(p, MB_TOK_OROR) || (!*has_let && at_pipe(p, 0u))) {
            MbSpan span = p_cur(p)->span;
            if (!*has_let) {
                item->expr = parse_expr_rhs(p, item->expr, 3, allow_struct_lit);
                if (item->expr == NULL) {
                    return false;
                }
            }
            if (*has_let || p_at(p, MB_TOK_ANDAND)) {
                p_error(p, span, "parenthesize || in a let chain");
                return false;
            }
        }
    } while (p_eat(p, MB_TOK_ANDAND));
    return true;
}

static MbExpr *parse_if_expr(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbIfChainItem chain[32];
    size_t chain_len = 0u;
    bool has_let = false;
    MbExpr *then_b;
    MbExpr *else_b = NULL;
    MbExpr *e;

    if (!p_expect(p, MB_TOK_KW_IF)) {
        return NULL;
    }

    if (!parse_condition(p, chain, &chain_len, &has_let, false)) {
        return NULL;
    }

    then_b = parse_block(p);
    if (then_b == NULL) {
        return NULL;
    }
    if (p_eat(p, MB_TOK_KW_ELSE)) {
        if (p_at(p, MB_TOK_KW_IF)) {
            else_b = parse_if_expr(p);
        } else {
            else_b = parse_block(p);
        }
        if (else_b == NULL) {
            return NULL;
        }
    }

    if (!has_let) {
        e = alloc_expr(p, MB_EXPR_IF, sp);
        e->cond = chain[0].expr;
        e->then_branch = then_b;
        e->else_branch = else_b;
        return e;
    }

    /* General Rust 2024 let-chain: fold right-to-left into nested `if` expressions */
    {
        size_t i = chain_len;
        MbExpr *cur_then = then_b;
        while (i > 0u) {
            MbExpr *node;
            i -= 1u;
            node = alloc_expr(p, MB_EXPR_IF, chain[i].span);
            if (chain[i].is_let) {
                node->let_pat = chain[i].pat;
                node->let_scrut = chain[i].expr;
            } else {
                node->cond = chain[i].expr;
            }
            node->then_branch = cur_then;
            node->else_branch = else_b;
            if (i > 0u) {
                MbExpr *wrap = alloc_expr(p, MB_EXPR_BLOCK, chain[i].span);
                wrap->tail = node;
                cur_then = wrap;
            } else {
                return node;
            }
        }
    }
    return NULL;
}

/* The lexer can combine the two indices in t.0.1 into one float token. */
static MbExpr *parse_tuple_postfix(MbParser *p, MbExpr *lhs) {
    const MbToken *tok = p_cur(p);
    MbStr text = tok->text;
    size_t count = tok->kind == MB_TOK_FLOAT ? 2u : 1u;
    size_t pos = 0u;
    size_t i;
    uint32_t indices[2];

    if (count == 1u && (tok->int_val_hi != 0u || tok->int_val > UINT32_MAX)) {
        p_error(p, tok->span, "tuple index too large");
        return NULL;
    }
    for (i = 0u; i < count; ++i) {
        size_t start = pos;
        uint32_t value = 0u;
        while (text.ptr != NULL && pos < text.len && text.ptr[pos] >= '0' && text.ptr[pos] <= '9') {
            uint32_t digit = (uint32_t)(text.ptr[pos++] - '0');
            if (value > (UINT32_MAX - digit) / 10u) {
                p_error(p, tok->span, "tuple index too large");
                return NULL;
            }
            value = value * 10u + digit;
        }
        if (pos == start || (pos - start > 1u && text.ptr[start] == '0') ||
            (i + 1u < count ? (pos == text.len || text.ptr[pos] != '.') : pos != text.len)) {
            p_error(p, tok->span, "expected decimal tuple index");
            return NULL;
        }
        /* Synthetic integers can have placeholder text. */
        indices[i] = count == 1u ? (uint32_t)tok->int_val : value;
        if (i + 1u < count) { ++pos; }
    }
    (void)p_advance(p);
    for (i = 0u; i < count; ++i) {
        MbExpr *index = alloc_expr(p, MB_EXPR_TUPLE_INDEX, tok->span);
        index->lhs = lhs;
        index->tuple_idx = indices[i];
        lhs = index;
    }
    return lhs;
}

static MbExpr *parse_match_expr(MbParser *p, MbExpr *scrut) {
    MbSpan sp = p_cur(p)->span;
    MbVec arms;
    MbExpr *e;

    if (!p_expect(p, MB_TOK_KW_MATCH)) {
        return NULL;
    }
    if (scrut == NULL) { scrut = parse_expr(p, 1, false); }
    if (scrut == NULL || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }
    vec_init(&arms, sizeof(MbMatchArm));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbMatchArm arm;
        bool arm_skip = false;
        memset(&arm, 0, sizeof(arm));
        if (!parse_outer_attrs(p, &arm_skip)) {
            vec_free(&arms);
            return NULL;
        }
        if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        arm.span = p_cur(p)->span;
        arm.pat = parse_pattern(p);
        if (arm.pat == NULL) {
            vec_free(&arms);
            return NULL;
        }
        if (p_eat(p, MB_TOK_KW_IF)) {
            MbIfChainItem gchain[32];
            size_t gchain_len = 0u;
            bool g_has_let = false;
            if (!parse_condition(p, gchain, &gchain_len, &g_has_let, true)) {
                vec_free(&arms);
                return NULL;
            }
            if (!g_has_let) {
                arm.guard = gchain[0].expr;
            } else {
                size_t gi;
                MbExpr *gcond = NULL;
                for (gi = 0u; gi < gchain_len; gi += 1u) {
                    if (gchain[gi].is_let) {
                        /* MbMatchArm evaluates one pattern before its boolean guard. */
                        if (gi != 0u) {
                            p_error(p, gchain[gi].span, "Stage 0 requires let to be the first and only binding in a match guard");
                            vec_free(&arms);
                            return NULL;
                        }
                        arm.guard_pat = gchain[gi].pat;
                        arm.guard_scrut = gchain[gi].expr;
                    } else {
                        if (gcond == NULL) {
                            gcond = gchain[gi].expr;
                        } else {
                            MbExpr *bin = alloc_expr(p, MB_EXPR_BINARY, gchain[gi].span);
                            bin->bin_op = MB_BIN_AND;
                            bin->lhs = gcond;
                            bin->rhs = gchain[gi].expr;
                            gcond = bin;
                        }
                    }
                }
                arm.guard = gcond;
            }
        }
        if (!p_expect(p, MB_TOK_FATARROW)) {
            vec_free(&arms);
            return NULL;
        }
        if (p_at(p, MB_TOK_LBRACE) || p_at(p, MB_TOK_KW_IF) || p_at(p, MB_TOK_KW_MATCH) ||
            p_at(p, MB_TOK_KW_WHILE) || p_at(p, MB_TOK_KW_FOR) || p_at(p, MB_TOK_KW_LOOP)) {
            arm.body = parse_primary(p, true);
            while (arm.body != NULL && (p_at(p, MB_TOK_DOT) || p_at(p, MB_TOK_QUESTION))) {
                if (p_at(p, MB_TOK_DOT) && is_ident_or_using(p_peek(p, 1u)->kind)) {
                    /* Do not mistake a following Blaze `.Variant =>` match arm for a method/field access */
                    size_t la = 2u;
                    MbTokKind k2 = p_peek(p, la)->kind;
                    if (k2 == MB_TOK_LPAREN || k2 == MB_TOK_LBRACE) {
                        MbTokKind open_k = k2;
                        MbTokKind close_k = (k2 == MB_TOK_LPAREN) ? MB_TOK_RPAREN : MB_TOK_RBRACE;
                        size_t d = 1u;
                        la += 1u;
                        while (d > 0 && p->pos + la < p->token_count) {
                            MbTokKind lk = p_peek(p, la)->kind;
                            if (lk == MB_TOK_EOF) { break; }
                            if (lk == open_k) { d += 1; }
                            else if (lk == close_k) { d -= 1; }
                            la += 1u;
                        }
                        k2 = p_peek(p, la)->kind;
                    }
                    if (k2 == MB_TOK_FATARROW || (k2 == MB_TOK_PIPE && !at_pipe(p, la)) ||
                        k2 == MB_TOK_KW_IF) {
                        break;
                    }
                }
                if (p_eat(p, MB_TOK_QUESTION)) {
                    MbExpr *te = alloc_expr(p, MB_EXPR_TRY, p_cur(p)->span);
                    te->lhs = arm.body;
                    arm.body = te;
                } else if (p_eat(p, MB_TOK_DOT)) {
                    if (p_at(p, MB_TOK_KW_MATCH)) {
                        arm.body = parse_match_expr(p, arm.body);
                    } else if (p_at(p, MB_TOK_INT) || p_at(p, MB_TOK_FLOAT)) {
                        arm.body = parse_tuple_postfix(p, arm.body);
                    } else {
                        MbStr member;
                        MbSpan mspan;
                        MbType **mtargs = NULL;
                        size_t mtarg_count = 0u;
                        if (!p_expect_ident(p, &member, &mspan)) {
                            arm.body = NULL;
                            break;
                        }
                        if (p_at(p, MB_TOK_COLONCOLON) &&
                            (p_peek(p, 1u)->kind == MB_TOK_LT || p_peek(p, 1u)->kind == MB_TOK_SHL)) {
                            (void)p_advance(p);
                            if (!parse_type_args(p, &mtargs, &mtarg_count)) {
                                arm.body = NULL;
                                break;
                            }
                        }
                        if (p_at(p, MB_TOK_LPAREN)) {
                            MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, mspan);
                            mc->lhs = arm.body;
                            mc->name = member;
                            mc->type_args = mtargs;
                            mc->type_arg_count = mtarg_count;
                            if (!parse_arg_list(p, &mc->args, &mc->arg_count)) {
                                arm.body = NULL;
                                break;
                            }
                            arm.body = mc;
                        } else {
                            MbExpr *fld = alloc_expr(p, MB_EXPR_FIELD, mspan);
                            fld->lhs = arm.body;
                            fld->name = member;
                            arm.body = fld;
                        }
                    }
                }
            }
            if (arm.body != NULL && (!expr_ends_with_block(arm.body) || p_at(p, MB_TOK_KW_AS) || at_pipe(p, 0u))) {
                arm.body = parse_expr_rhs(p, arm.body, 1, true);
            }
        } else {
            arm.body = parse_expr(p, 1, true);
        }
        if (arm.body == NULL) {
            vec_free(&arms);
            return NULL;
        }
        if (!arm_skip && !vec_push(&arms, &arm)) {
            vec_free(&arms);
            p_error(p, arm.span, "out of memory");
            return NULL;
        }
        if (p_eat(p, MB_TOK_COMMA)) {
            continue;
        }
        if (expr_ends_with_block(arm.body)) {
            continue;
        }
        if (!p_at(p, MB_TOK_RBRACE)) {
            p_error_expected(p, "',' or '}' after match arm");
            vec_free(&arms);
            return NULL;
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&arms);
        return NULL;
    }
    e = alloc_expr(p, MB_EXPR_MATCH, sp);
    e->cond = scrut;
    e->arms = (MbMatchArm *)vec_freeze(p->arena, &arms, 8u, &e->arm_count);
    return e;
}

/* Both sides of a where clause contribute to the same ordered ABI list.
 * A type-only requirement has a private binding for transitive forwarding. */
static bool parse_using_clauses(MbParser *p, MbVec *usings, bool *explicit_empty) {
    while (p_eat(p, MB_TOK_KW_USING)) {
        MbTokKind close = MB_TOK_EOF;
        if (p_eat(p, MB_TOK_LPAREN)) {
            close = MB_TOK_RPAREN;
        } else if (p_at(p, MB_TOK_LBRACE)) {
            /* A path such as `using { module::run(); }` starts the body. */
            size_t i = p_peek(p, 1u)->kind == MB_TOK_KW_MUT ? 2u : 1u;
            if (p_peek(p, 1u)->kind == MB_TOK_RBRACE ||
                (is_ident_or_using(p_peek(p, i)->kind) && p_peek(p, i + 1u)->kind == MB_TOK_COLON)) {
                (void)p_advance(p);
                close = MB_TOK_RBRACE;
            }
        }
        bool grouped = close != MB_TOK_EOF;
        bool empty = grouped ? p_eat(p, close) : p_at(p, MB_TOK_LBRACE);
        if (*explicit_empty || (empty && usings->len != 0u)) {
            p_error(p, p_cur(p)->span, "empty `using` must be the only capability clause");
            return false;
        }
        if (empty) {
            *explicit_empty = true;
            continue;
        }
        for (;;) {
            MbUsingParam up = {0};
            up.span = p_cur(p)->span;
            up.is_mut = p_eat(p, MB_TOK_KW_MUT);
            if (p_at_ident_or_using(p) && p_peek(p, 1u)->kind == MB_TOK_COLON) {
                up.name = p_advance(p)->text;
                (void)p_advance(p);
            }
            if (up.name.len == 0u || mb_str_eq_cstr(up.name, "_")) {
                MbStrBuf syn;
                mb_strbuf_init(&syn);
                mb_strbuf_push_cstr(&syn, "__mb_using_");
                mb_strbuf_push_u64(&syn, (uint64_t)usings->len);
                up.name = mb_arena_copy_str(p->arena, mb_strbuf_as_str(&syn));
                mb_strbuf_free(&syn);
            }
            up.ty = parse_type(p);
            if (up.ty == NULL) { return false; }
            for (size_t i = 0u; i < usings->len; i += 1u) {
                if (mb_str_eq(((MbUsingParam *)usings->data)[i].name, up.name)) {
                    p_error(p, up.span, "duplicate capability parameter name");
                    return false;
                }
            }
            if (!vec_push(usings, &up)) {
                p_error(p, up.span, "out of memory");
                return false;
            }
            if (!p_eat(p, MB_TOK_COMMA)) { break; }
            if (grouped ? p_at(p, close) :
                (p_at(p, MB_TOK_KW_WHERE) ||
                 (p_at(p, MB_TOK_KW_USING) && p_peek(p, 1u)->kind != MB_TOK_COLON) ||
                 p_at(p, MB_TOK_LBRACE) || p_at(p, MB_TOK_SEMI) || p_at(p, MB_TOK_ARROW))) {
                break;
            }
        }
        if (grouped && !p_expect(p, close)) { return false; }
    }
    return true;
}

/* Probe ambiguous contextual syntax without consuming input or publishing
 * diagnostics. Both ordinary calls and struct literals can start this way. */
static MbParser after_contextual_word(const MbParser *p) {
    MbParser look = *p;
    look.err_out = NULL;
    look.diag = NULL;
    (void)p_advance(&look);
    return look;
}

static bool starts_closure_using(const MbParser *p) {
    if (!p_at(p, MB_TOK_KW_USING)) { return false; }
    MbTokKind k = p_peek(p, 1u)->kind;
    if (k == MB_TOK_LBRACE) {
        /* An ungrouped empty requirement may precede the body itself,
         * e.g. `|| using { module::run(); }`. Prefer an ordinary struct
         * literal when the block could start with a field or update. */
        MbTokKind first = p_peek(p, 2u)->kind;
        MbTokKind next = p_peek(p, 3u)->kind;
        if (first != MB_TOK_RBRACE && first != MB_TOK_DOTDOT && first != MB_TOK_HASH &&
            !(is_ident_or_using(first) &&
              (next == MB_TOK_COLON || next == MB_TOK_COMMA || next == MB_TOK_RBRACE))) {
            return true;
        }
    }
    if (k == MB_TOK_LPAREN || k == MB_TOK_LBRACE || k == MB_TOK_AMP) {
        MbParser look = after_contextual_word(p);
        if (k == MB_TOK_AMP) {
            /* `|| using & mask` is an ordinary bitwise expression. */
            if (parse_type(&look) == NULL) { return false; }
        } else if (!skip_balanced(&look, k, k == MB_TOK_LPAREN ? MB_TOK_RPAREN : MB_TOK_RBRACE)) {
            return false;
        }
        return p_at(&look, MB_TOK_LBRACE) || p_at(&look, MB_TOK_ARROW) || p_at(&look, MB_TOK_KW_USING);
    }
    return is_path_segment_tok(k) || k == MB_TOK_KW_MUT;
}

static bool parse_output(MbParser *p, MbType **ret_ty, MbVec *usings, bool *empty, bool closure) {
    if ((!closure || starts_closure_using(p)) && !parse_using_clauses(p, usings, empty)) { return false; }
    if (p_eat(p, MB_TOK_ARROW)) {
        *ret_ty = parse_type(p);
        if (*ret_ty == NULL) { return false; }
        if ((!closure || starts_closure_using(p)) && !parse_using_clauses(p, usings, empty)) { return false; }
    }
    return true;
}

static MbExpr *parse_closure_expr(MbParser *p, MbSpan sp, bool is_move) {
    MbVec params;
    MbVec desugar_stmts;
    MbType *ret_ty = NULL;
    MbExpr *body;
    MbExpr *e;
    size_t synth_idx = 0u;

    vec_init(&params, sizeof(MbParam));
    vec_init(&desugar_stmts, sizeof(MbStmt *));
    if (p_eat(p, MB_TOK_OROR)) {
        /* 0-param closure `|| body` */
    } else {
        if (!p_expect(p, MB_TOK_PIPE)) {
            vec_free(&params);
            vec_free(&desugar_stmts);
            return NULL;
        }
        while (!p_at(p, MB_TOK_PIPE) && !p_at(p, MB_TOK_EOF)) {
            MbParam prm;
            memset(&prm, 0, sizeof(prm));
            if (!((is_ident_or_using(p_cur(p)->kind) &&
                   (p_peek(p, 1u)->kind == MB_TOK_COMMA || p_peek(p, 1u)->kind == MB_TOK_PIPE ||
                    p_peek(p, 1u)->kind == MB_TOK_COLON)) ||
                  (p_at(p, MB_TOK_KW_MUT) && is_ident_or_using(p_peek(p, 1u)->kind) &&
                   (p_peek(p, 2u)->kind == MB_TOK_COMMA || p_peek(p, 2u)->kind == MB_TOK_PIPE ||
                    p_peek(p, 2u)->kind == MB_TOK_COLON)))) {
                /* Pattern closure parameter e.g. `|&(start, _)|`, `|&&c|`, `|Err::Var { x }|` */
                MbPat *cpat = parse_single_pattern(p);
                MbStrBuf sb;
                MbStmt *st;
                MbExpr *id;
                if (cpat == NULL) {
                    vec_free(&params);
                    vec_free(&desugar_stmts);
                    return NULL;
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "__mb_cp");
                mb_strbuf_push_u64(&sb, (uint64_t)synth_idx);
                prm.name = mb_arena_copy_str(p->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                prm.span = cpat->span;
                synth_idx += 1u;

                st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
                st->kind = MB_STMT_LET;
                st->span = cpat->span;
                st->pat = cpat;
                id = alloc_expr(p, MB_EXPR_IDENT, cpat->span);
                id->name = prm.name;
                st->init = id;
                if (!vec_push(&desugar_stmts, &st)) {
                    vec_free(&params);
                    vec_free(&desugar_stmts);
                    p_error(p, prm.span, "out of memory");
                    return NULL;
                }
            } else {
                prm.is_mut = p_eat(p, MB_TOK_KW_MUT);
                if (!p_expect_ident(p, &prm.name, &prm.span)) {
                    vec_free(&params);
                    vec_free(&desugar_stmts);
                    return NULL;
                }
            }
            if (p_eat(p, MB_TOK_COLON)) {
                prm.ty = parse_type(p);
                if (prm.ty == NULL) {
                    vec_free(&params);
                    vec_free(&desugar_stmts);
                    return NULL;
                }
            }
            if (!vec_push(&params, &prm)) {
                vec_free(&params);
                vec_free(&desugar_stmts);
                p_error(p, prm.span, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
        }
        if (!p_expect(p, MB_TOK_PIPE)) {
            vec_free(&params);
            vec_free(&desugar_stmts);
            return NULL;
        }
    }

    MbVec usings;
    bool explicit_empty = false;
    vec_init(&usings, sizeof(MbUsingParam));
    if (!parse_output(p, &ret_ty, &usings, &explicit_empty, true)) {
        vec_free(&params);
        vec_free(&desugar_stmts);
        vec_free(&usings);
        return NULL;
    }

    body = parse_expr(p, 1, true);
    if (body == NULL) {
        vec_free(&params);
        vec_free(&desugar_stmts);
        vec_free(&usings);
        return NULL;
    }

    if (desugar_stmts.len > 0u) {
        MbExpr *wrap = alloc_expr(p, MB_EXPR_BLOCK, body->span);
        wrap->stmts = (MbStmt **)vec_freeze(p->arena, &desugar_stmts, 8u, &wrap->stmt_count);
        wrap->tail = body;
        body = wrap;
    } else {
        vec_free(&desugar_stmts);
    }

    e = alloc_expr(p, MB_EXPR_CLOSURE, sp);
    e->closure_is_move = is_move;
    e->closure_params = (MbParam *)vec_freeze(p->arena, &params, 8u, &e->closure_param_count);
    e->closure_usings = (MbUsingParam *)vec_freeze(p->arena, &usings, 8u, &e->closure_using_count);
    e->closure_explicit_empty_using = explicit_empty;
    e->closure_ret_ty = ret_ty;
    e->lhs = body;
    return e;
}

static const char *qtype_prim_name(MbPrimKind pk) {
    switch (pk) {
        case MB_PRIM_BOOL:  return "bool";
        case MB_PRIM_U8:    return "u8";
        case MB_PRIM_U16:   return "u16";
        case MB_PRIM_U32:   return "u32";
        case MB_PRIM_U64:   return "u64";
        case MB_PRIM_U128:  return "u128";
        case MB_PRIM_USIZE: return "usize";
        case MB_PRIM_I8:    return "i8";
        case MB_PRIM_I16:   return "i16";
        case MB_PRIM_I32:   return "i32";
        case MB_PRIM_I64:   return "i64";
        case MB_PRIM_I128:  return "i128";
        case MB_PRIM_ISIZE: return "isize";
        case MB_PRIM_F32:   return "f32";
        case MB_PRIM_F64:   return "f64";
        case MB_PRIM_CHAR:  return "char";
        case MB_PRIM_NONE:
        case MB_PRIM_UNIT:
        case MB_PRIM_STR:
        case MB_PRIM_NEVER:
            return NULL;
    }
    return NULL;
}

static bool is_qtype_path_expr(const MbExpr *e) {
    return e != NULL &&
           e->kind == MB_EXPR_PATH &&
           e->cast_ty != NULL &&
           e->path_seg_count == 2u &&
           mb_str_eq_cstr(e->path_segs[0], "__qtype");
}

static bool is_str_non_method_assoc(MbStr item) {
    return mb_str_eq_cstr(item, "cmp") ||
           mb_str_eq_cstr(item, "partial_cmp") ||
           mb_str_eq_cstr(item, "default") ||
           mb_str_eq_cstr(item, "from_utf8") ||
           mb_str_eq_cstr(item, "from_utf8_unchecked") ||
           mb_str_eq_cstr(item, "from_utf8_mut") ||
           mb_str_eq_cstr(item, "from_utf8_unchecked_mut");
}

static MbExpr *lower_qtype_call_expr(MbParser *p, MbExpr *callee, MbSpan call_span,
                                     MbExpr **args, size_t arg_count) {
    const MbType *qt;
    MbStr item;
    if (!is_qtype_path_expr(callee)) {
        return NULL;
    }
    qt = callee->cast_ty;
    item = callee->path_segs[1];

    /* `<&[T; N]>::try_from(slice)` / `<&mut [T; N]>::try_from(slice)` -> `(slice).try_into::<&[mut] [T; N]>()` */
    if (qt->kind == MB_TY_REF && qt->inner != NULL && qt->inner->kind == MB_TY_ARRAY &&
        mb_str_eq_cstr(item, "try_from") && arg_count == 1u) {
        MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, call_span);
        MbType **targs = (MbType **)mb_arena_alloc_array(p->arena, 1u, sizeof(MbType *), 8u);
        targs[0] = callee->cast_ty;
        mc->lhs = args[0];
        mc->name = mb_str_from_cstr("try_into");
        mc->type_args = targs;
        mc->type_arg_count = 1u;
        return mc;
    }

    if (qt->kind == MB_TY_ARRAY && callee->qual_trait_ty == NULL && arg_count == 1u &&
        callee->type_arg_count == 0u && (mb_str_eq_cstr(item, "each_ref") || mb_str_eq_cstr(item, "each_mut"))) {
        MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, call_span);
        mc->lhs = args[0];
        mc->name = item;
        mc->cast_ty = callee->cast_ty;
        return mc;
    }

    /* `<[T]>::method::<TArgs>(recv, rest...)`, `<*const T>::method(recv, rest...)`, `<str>::method(recv, rest...)` */
    if (arg_count >= 1u &&
        (qt->kind == MB_TY_SLICE || qt->kind == MB_TY_RAW_PTR ||
         (qt->kind == MB_TY_PRIM && qt->prim == MB_PRIM_STR && !is_str_non_method_assoc(item)))) {
        MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, call_span);
        mc->lhs = args[0];
        mc->name = item;
        mc->type_args = callee->type_args;
        mc->type_arg_count = callee->type_arg_count;
        if (arg_count > 1u) {
            mc->args = args + 1u;
            mc->arg_count = arg_count - 1u;
        }
        return mc;
    }

    return NULL;
}

static bool is_unary_slice_qmethod(MbStr item) {
    return mb_str_eq_cstr(item, "len") ||
           mb_str_eq_cstr(item, "is_empty") ||
           mb_str_eq_cstr(item, "first") ||
           mb_str_eq_cstr(item, "last") ||
           mb_str_eq_cstr(item, "first_mut") ||
           mb_str_eq_cstr(item, "last_mut") ||
           mb_str_eq_cstr(item, "split_first") ||
           mb_str_eq_cstr(item, "split_last") ||
           mb_str_eq_cstr(item, "split_first_mut") ||
           mb_str_eq_cstr(item, "split_last_mut") ||
           mb_str_eq_cstr(item, "first_chunk") ||
           mb_str_eq_cstr(item, "last_chunk") ||
           mb_str_eq_cstr(item, "first_chunk_mut") ||
           mb_str_eq_cstr(item, "last_chunk_mut") ||
           mb_str_eq_cstr(item, "is_sorted") ||
           mb_str_eq_cstr(item, "split_first_chunk") ||
           mb_str_eq_cstr(item, "split_last_chunk") ||
           mb_str_eq_cstr(item, "split_first_chunk_mut") ||
           mb_str_eq_cstr(item, "split_last_chunk_mut") ||
           mb_str_eq_cstr(item, "as_chunks") ||
           mb_str_eq_cstr(item, "as_chunks_mut") ||
           mb_str_eq_cstr(item, "as_rchunks") ||
           mb_str_eq_cstr(item, "as_rchunks_mut") ||
           mb_str_eq_cstr(item, "trim_ascii") ||
           mb_str_eq_cstr(item, "trim_ascii_start") ||
           mb_str_eq_cstr(item, "trim_ascii_end") ||
           mb_str_eq_cstr(item, "as_ptr") ||
           mb_str_eq_cstr(item, "as_mut_ptr") ||
           mb_str_eq_cstr(item, "iter") ||
           mb_str_eq_cstr(item, "iter_mut") ||
           mb_str_eq_cstr(item, "to_vec") ||
           mb_str_eq_cstr(item, "reverse") ||
           mb_str_eq_cstr(item, "is_ascii") ||
           mb_str_eq_cstr(item, "to_ascii_lowercase") ||
           mb_str_eq_cstr(item, "to_ascii_uppercase");
}

static bool is_unary_str_qmethod(MbStr item) {
    return mb_str_eq_cstr(item, "len") ||
           mb_str_eq_cstr(item, "is_empty") ||
           mb_str_eq_cstr(item, "as_bytes") ||
           mb_str_eq_cstr(item, "as_ptr") ||
           mb_str_eq_cstr(item, "trim") ||
           mb_str_eq_cstr(item, "trim_start") ||
           mb_str_eq_cstr(item, "trim_end") ||
           mb_str_eq_cstr(item, "trim_ascii") ||
           mb_str_eq_cstr(item, "trim_ascii_start") ||
           mb_str_eq_cstr(item, "trim_ascii_end") ||
           mb_str_eq_cstr(item, "chars") ||
           mb_str_eq_cstr(item, "char_indices") ||
           mb_str_eq_cstr(item, "bytes") ||
           mb_str_eq_cstr(item, "lines") ||
           mb_str_eq_cstr(item, "split_ascii_whitespace") ||
           mb_str_eq_cstr(item, "is_ascii") ||
           mb_str_eq_cstr(item, "parse") ||
           mb_str_eq_cstr(item, "to_ascii_lowercase") ||
           mb_str_eq_cstr(item, "to_ascii_uppercase");
}

static MbExpr *lower_qtype_value_expr(MbParser *p, MbExpr *expr) {
    const MbType *qt;
    MbStr item;
    if (!is_qtype_path_expr(expr)) {
        return expr;
    }
    qt = expr->cast_ty;
    item = expr->path_segs[1];

    /* `<&[T; N]>::try_from` as fn value -> `|__mb_q0| __mb_q0.try_into::<&[mut] [T; N]>()` */
    if (qt->kind == MB_TY_REF && qt->inner != NULL && qt->inner->kind == MB_TY_ARRAY &&
        mb_str_eq_cstr(item, "try_from")) {
        MbParam *cp = (MbParam *)mb_arena_alloc_array(p->arena, 1u, sizeof(MbParam), 8u);
        MbExpr *arg0 = alloc_expr(p, MB_EXPR_IDENT, expr->span);
        MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, expr->span);
        MbType **targs = (MbType **)mb_arena_alloc_array(p->arena, 1u, sizeof(MbType *), 8u);
        MbExpr *cl = alloc_expr(p, MB_EXPR_CLOSURE, expr->span);
        cp[0].name = mb_str_from_cstr("__mb_q0");
        cp[0].is_mut = false;
        cp[0].ty = NULL;
        cp[0].span = expr->span;
        arg0->name = cp[0].name;
        targs[0] = expr->cast_ty;
        mc->lhs = arg0;
        mc->name = mb_str_from_cstr("try_into");
        mc->type_args = targs;
        mc->type_arg_count = 1u;
        cl->closure_params = cp;
        cl->closure_param_count = 1u;
        cl->lhs = mc;
        return cl;
    }

    /* Unary `<[T]>::first_chunk::<N>`, `<[u32]>::len`, `<str>::len` as fn value -> `|__mb_q0| __mb_q0.method::<TArgs>()` */
    if ((qt->kind == MB_TY_SLICE && is_unary_slice_qmethod(item)) ||
        (qt->kind == MB_TY_PRIM && qt->prim == MB_PRIM_STR && is_unary_str_qmethod(item))) {
        MbParam *cp = (MbParam *)mb_arena_alloc_array(p->arena, 1u, sizeof(MbParam), 8u);
        MbExpr *arg0 = alloc_expr(p, MB_EXPR_IDENT, expr->span);
        MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, expr->span);
        MbExpr *cl = alloc_expr(p, MB_EXPR_CLOSURE, expr->span);
        cp[0].name = mb_str_from_cstr("__mb_q0");
        cp[0].is_mut = false;
        cp[0].ty = NULL;
        cp[0].span = expr->span;
        arg0->name = cp[0].name;
        mc->lhs = arg0;
        mc->name = item;
        mc->type_args = expr->type_args;
        mc->type_arg_count = expr->type_arg_count;
        cl->closure_params = cp;
        cl->closure_param_count = 1u;
        cl->lhs = mc;
        return cl;
    }

    return expr;
}

static bool starts_with_binding(const MbParser *p, bool allow_struct_lit) {
    if (!p_at(p, MB_TOK_IDENT) || !mb_str_eq_cstr(p_cur(p)->text, "with")) { return false; }
    bool grouped = p_peek(p, 1u)->kind == MB_TOK_LPAREN;
    size_t i = grouped ? 2u : 1u;
    if (p_peek(p, i)->kind == MB_TOK_KW_MUT) { i += 1u; }
    if (!is_ident_or_using(p_peek(p, i)->kind) ||
        (p_peek(p, i + 1u)->kind != MB_TOK_EQ && p_peek(p, i + 1u)->kind != MB_TOK_COLON)) {
        return false;
    }
    if (!grouped) { return true; }
    /* `with(x = y)` can be a call with a unit argument. In a condition
     * or scrutinee, the following block can belong to `if` or `match`. */
    MbParser look = after_contextual_word(p);
    if (!skip_balanced(&look, MB_TOK_LPAREN, MB_TOK_RPAREN) || !p_at(&look, MB_TOK_LBRACE)) {
        return false;
    }
    return allow_struct_lit || i != 2u || p_peek(p, i + 1u)->kind == MB_TOK_COLON ||
           (skip_balanced(&look, MB_TOK_LBRACE, MB_TOK_RBRACE) && p_at(&look, MB_TOK_LBRACE));
}

/* Keep providers in one lexical scope, initialized once in source order.
 * The body is the tail expression so control flow and values pass through. */
static MbExpr *parse_with_binding(MbParser *p) {
    MbExpr *blk = alloc_expr(p, MB_EXPR_BLOCK, p_advance(p)->span);
    bool grouped = p_eat(p, MB_TOK_LPAREN);
    MbVec stmts;
    vec_init(&stmts, sizeof(MbStmt *));
    do {
        MbStmt *st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
        st->kind = MB_STMT_LET;
        st->is_using_let = true;
        /* Existing `with alloc = MbBumpAlloc::new()` reborrows its
         * owned temporary as &mut. `let using` follows let mutability. */
        (void)p_eat(p, MB_TOK_KW_MUT);
        st->is_mut = true;
        if (!p_expect_ident(p, &st->name, &st->span)) { goto fail; }
        if (p_eat(p, MB_TOK_COLON)) {
            st->ty = parse_type(p);
            if (st->ty == NULL) { goto fail; }
        }
        if (!p_expect(p, MB_TOK_EQ)) { goto fail; }
        st->init = parse_expr(p, 1, grouped);
        if (st->init == NULL) { goto fail; }
        if (!vec_push(&stmts, &st)) {
            p_error(p, st->span, "out of memory");
            goto fail;
        }
    } while (p_eat(p, MB_TOK_COMMA) && !p_at(p, grouped ? MB_TOK_RPAREN : MB_TOK_LBRACE));
    if (grouped && !p_expect(p, MB_TOK_RPAREN)) { goto fail; }
    blk->stmts = (MbStmt **)vec_freeze(p->arena, &stmts, 8u, &blk->stmt_count);
    blk->tail = parse_block(p);
    return blk->tail != NULL ? blk : NULL;
fail:
    vec_free(&stmts);
    return NULL;
}

static MbExpr *parse_primary(MbParser *p, bool allow_struct_lit) {
    const MbToken *tok = p_cur(p);

    if (tok->kind == MB_TOK_INT) {
        MbExpr *e = alloc_expr(p, MB_EXPR_INT, tok->span);
        e->int_val = tok->int_val;
        e->int_val_hi = tok->int_val_hi;
        if (tok->int_suffix.len > 0u) {
            e->int_suffix = parse_prim_name(tok->int_suffix);
            if (e->int_suffix == MB_PRIM_NONE || e->int_suffix == MB_PRIM_BOOL ||
                e->int_suffix == MB_PRIM_CHAR || e->int_suffix == MB_PRIM_STR) {
                p_error(p, tok->span, "invalid integer literal suffix");
                return NULL;
            }
        }
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_FLOAT) {
        MbExpr *e = alloc_expr(p, MB_EXPR_FLOAT, tok->span);
        e->str_val = tok->str_val;
        if (tok->int_suffix.len > 0u) {
            e->int_suffix = parse_prim_name(tok->int_suffix);
            if (e->int_suffix != MB_PRIM_F32 && e->int_suffix != MB_PRIM_F64) {
                p_error(p, tok->span, "invalid float literal suffix");
                return NULL;
            }
        }
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_KW_TRUE || tok->kind == MB_TOK_KW_FALSE) {
        MbExpr *e = alloc_expr(p, MB_EXPR_BOOL, tok->span);
        e->bool_val = (tok->kind == MB_TOK_KW_TRUE);
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_CHAR) {
        MbExpr *e = alloc_expr(p, MB_EXPR_CHAR, tok->span);
        e->char_val = (uint32_t)tok->int_val;
        e->int_suffix = mb_str_eq_cstr(tok->int_suffix, "u8") ? MB_PRIM_U8 : MB_PRIM_CHAR;
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_STRING) {
        MbExpr *e = alloc_expr(p, MB_EXPR_STR, tok->span);
        e->str_val = tok->str_val;
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_BYTE_STRING) {
        MbExpr *e = alloc_expr(p, MB_EXPR_BYTE_STR, tok->span);
        e->str_val = tok->str_val;
        (void)p_advance(p);
        return e;
    }

    if (starts_with_binding(p, allow_struct_lit)) { return parse_with_binding(p); }

    if (tok->kind == MB_TOK_DOTDOT || tok->kind == MB_TOK_DOTDOTEQ) {
        MbSpan sp = tok->span;
        bool inclusive = (tok->kind == MB_TOK_DOTDOTEQ);
        MbExpr *rng = alloc_expr(p, MB_EXPR_RANGE, sp);
        rng->range_inclusive = inclusive;
        (void)p_advance(p);
        if (!p_at(p, MB_TOK_RBRACKET) && !p_at(p, MB_TOK_RPAREN) &&
            !p_at(p, MB_TOK_COMMA) && !p_at(p, MB_TOK_SEMI) &&
            !p_at(p, MB_TOK_RBRACE) && !(!allow_struct_lit && p_at(p, MB_TOK_LBRACE))) {
            rng->rhs = parse_expr(p, 3, allow_struct_lit);
            if (rng->rhs == NULL) {
                return NULL;
            }
        }
        return rng;
    }

    if (tok->kind == MB_TOK_KW_CONST && p_peek(p, 1u)->kind == MB_TOK_LBRACE) {
        MbExpr *blk;
        (void)p_advance(p);
        blk = parse_block(p);
        if (blk != NULL) {
            blk->is_const_block = true;
        }
        return blk;
    }

    /* Qualified path expression `<Type [as Trait]>::item[::sub...][::<TArgs>]` */
    if (p_at_lt(p)) {
        MbSpan sp = tok->span;
        MbType *qbase;
        MbType *qtrait_ty = NULL;
        MbPathRef qtrait;
        MbStr item_name;
        MbType **item_targs = NULL;
        size_t item_targ_count = 0u;
        MbExpr *e;
        memset(&qtrait, 0, sizeof(qtrait));
        (void)p_eat_lt(p);
        qbase = parse_type(p);
        if (qbase == NULL) { return NULL; }
        if (p_eat(p, MB_TOK_KW_AS)) {
            if (!parse_path_ref(p, &qtrait)) { return NULL; }
            qtrait_ty = alloc_type(p, MB_TY_NAMED, qtrait.span);
            qtrait_ty->path_segs = qtrait.segs;
            qtrait_ty->path_seg_count = qtrait.seg_count;
            qtrait_ty->name = qtrait.segs[qtrait.seg_count - 1u];
            if (p_at_lt(p)) {
                if (!parse_type_args(p, &qtrait_ty->type_args, &qtrait_ty->type_arg_count)) { return NULL; }
            }
        }
        if (!p_expect_gt(p) || !p_expect(p, MB_TOK_COLONCOLON) || !p_expect_ident(p, &item_name, NULL)) {
            return NULL;
        }
        if (p_at(p, MB_TOK_COLONCOLON) &&
            (p_peek(p, 1u)->kind == MB_TOK_LT || p_peek(p, 1u)->kind == MB_TOK_SHL)) {
            (void)p_advance(p);
            if (!parse_type_args(p, &item_targs, &item_targ_count)) { return NULL; }
        }
        while (p_at(p, MB_TOK_COLONCOLON) && is_ident_or_using(p_peek(p, 1u)->kind)) {
            MbType *proj = alloc_type(p, MB_TY_ASSOC_PROJ, sp);
            proj->inner = qbase;
            proj->path_segs = qtrait.segs;
            proj->path_seg_count = qtrait.seg_count;
            if (qtrait_ty != NULL) {
                proj->projection_trait_args = qtrait_ty->type_args;
                proj->projection_trait_arg_count = qtrait_ty->type_arg_count;
            }
            proj->name = item_name;
            proj->type_args = item_targs;
            proj->type_arg_count = item_targ_count;
            qbase = proj;
            memset(&qtrait, 0, sizeof(qtrait));
            qtrait_ty = NULL;
            item_targs = NULL;
            item_targ_count = 0u;
            (void)p_advance(p); /* '::' */
            if (!p_expect_ident(p, &item_name, NULL)) { return NULL; }
            if (p_at(p, MB_TOK_COLONCOLON) &&
                (p_peek(p, 1u)->kind == MB_TOK_LT || p_peek(p, 1u)->kind == MB_TOK_SHL)) {
                (void)p_advance(p);
                if (!parse_type_args(p, &item_targs, &item_targ_count)) { return NULL; }
            }
        }
        e = alloc_expr(p, MB_EXPR_PATH, sp);
        e->cast_ty = qbase;
        e->qual_trait_ty = qtrait_ty;
        e->type_args = item_targs;
        e->type_arg_count = item_targ_count;
        if (qbase->kind == MB_TY_NAMED && qbase->path_seg_count > 0u) {
            size_t si;
            e->path_seg_count = qbase->path_seg_count + 1u;
            e->path_segs = (MbStr *)mb_arena_alloc_array(p->arena, e->path_seg_count, sizeof(MbStr), 8u);
            for (si = 0u; si < qbase->path_seg_count; si += 1u) {
                e->path_segs[si] = qbase->path_segs[si];
            }
            e->path_segs[qbase->path_seg_count] = item_name;
        } else if (qbase->kind == MB_TY_NAMED) {
            e->path_segs = (MbStr *)mb_arena_alloc_array(p->arena, 2u, sizeof(MbStr), 8u);
            e->path_segs[0] = qbase->name;
            e->path_segs[1] = item_name;
            e->path_seg_count = 2u;
        } else if (qbase->kind == MB_TY_PRIM && qtype_prim_name(qbase->prim) != NULL) {
            e->path_segs = (MbStr *)mb_arena_alloc_array(p->arena, 2u, sizeof(MbStr), 8u);
            e->path_segs[0] = mb_str_from_cstr(qtype_prim_name(qbase->prim));
            e->path_segs[1] = item_name;
            e->path_seg_count = 2u;
        } else {
            e->path_segs = (MbStr *)mb_arena_alloc_array(p->arena, 2u, sizeof(MbStr), 8u);
            e->path_segs[0] = mb_str_from_cstr("__qtype");
            e->path_segs[1] = item_name;
            e->path_seg_count = 2u;
        }
        return e;
    }

    if (tok->kind == MB_TOK_PIPE || tok->kind == MB_TOK_OROR) {
        return parse_closure_expr(p, tok->span, false);
    }

    if (tok->kind == MB_TOK_KW_MOVE &&
        (p_peek(p, 1u)->kind == MB_TOK_PIPE || p_peek(p, 1u)->kind == MB_TOK_OROR)) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        return parse_closure_expr(p, sp, true);
    }

    if (tok->kind == MB_TOK_IDENT && mb_str_eq_cstr(tok->text, "async") &&
        (p_peek(p, 1u)->kind == MB_TOK_LBRACE || p_peek(p, 1u)->kind == MB_TOK_KW_MOVE ||
         p_peek(p, 1u)->kind == MB_TOK_PIPE || p_peek(p, 1u)->kind == MB_TOK_OROR)) {
        (void)p_advance(p);
        if (p_at(p, MB_TOK_KW_MOVE) && p_peek(p, 1u)->kind == MB_TOK_LBRACE) {
            (void)p_advance(p);
            return parse_block(p);
        }
        return parse_primary(p, allow_struct_lit);
    }

    if (tok->kind == MB_TOK_KW_UNSAFE && p_peek(p, 1u)->kind == MB_TOK_LBRACE) {
        (void)p_advance(p);
        return parse_block(p);
    }

    if (tok->kind == MB_TOK_LPAREN) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_RPAREN)) {
            return alloc_expr(p, MB_EXPR_UNIT, sp);
        }
        {
            MbExpr *first = parse_expr(p, 1, true);
            if (first == NULL) {
                return NULL;
            }
            if (p_eat(p, MB_TOK_COMMA)) {
                MbVec elems;
                MbExpr *tup;
                vec_init(&elems, sizeof(MbExpr *));
                if (!vec_push(&elems, &first)) {
                    vec_free(&elems);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
                while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                    MbExpr *el = parse_expr(p, 1, true);
                    if (el == NULL) {
                        vec_free(&elems);
                        return NULL;
                    }
                    if (!vec_push(&elems, &el)) {
                        vec_free(&elems);
                        p_error(p, sp, "out of memory");
                        return NULL;
                    }
                    if (!p_eat(p, MB_TOK_COMMA)) {
                        break;
                    }
                }
                if (!p_expect(p, MB_TOK_RPAREN)) {
                    vec_free(&elems);
                    return NULL;
                }
                tup = alloc_expr(p, MB_EXPR_TUPLE, sp);
                tup->elems = (MbExpr **)vec_freeze(p->arena, &elems, 8u, &tup->elem_count);
                return tup;
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                return NULL;
            }
            return first;
        }
    }

    if (tok->kind == MB_TOK_LBRACKET) {
        MbSpan sp = tok->span;
        MbVec elems;
        MbExpr *e;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_RBRACKET)) {
            /* Empty array literal `[]` (valid for `&[]` empty slice literals!) */
            e = alloc_expr(p, MB_EXPR_ARRAY_LIT, sp);
            e->elem_count = 0u;
            return e;
        }
        {
            MbExpr *first = parse_expr(p, 1, true);
            if (first == NULL) {
                return NULL;
            }
            if (p_eat(p, MB_TOK_SEMI)) {
                MbExpr *cnt_expr = parse_expr(p, 1, true);
                if (cnt_expr == NULL) {
                    return NULL;
                }
                if (!p_expect(p, MB_TOK_RBRACKET)) {
                    return NULL;
                }
                e = alloc_expr(p, MB_EXPR_ARRAY_LIT, sp);
                if (cnt_expr->kind == MB_EXPR_INT && cnt_expr->int_val_hi != 0u) {
                    p_error(p, cnt_expr->span, "array repeat count is out of range for u64");
                    return NULL;
                }
                if (cnt_expr->kind == MB_EXPR_INT && cnt_expr->int_val == 0u) {
                    /* Zero-length repeat `[x; 0]` -> empty array literal */
                    e->is_array_repeat = false;
                    e->elem_count = 0u;
                    return e;
                }
                e->is_array_repeat = true;
                e->lhs = first;
                e->repeat_count_expr = cnt_expr;
                if (cnt_expr->kind == MB_EXPR_INT) {
                    e->repeat_count = cnt_expr->int_val;
                }
                return e;
            }
            vec_init(&elems, sizeof(MbExpr *));
            if (!vec_push(&elems, &first)) {
                vec_free(&elems);
                p_error(p, sp, "out of memory");
                return NULL;
            }
            while (p_eat(p, MB_TOK_COMMA)) {
                MbExpr *el;
                if (p_at(p, MB_TOK_RBRACKET)) {
                    break;
                }
                el = parse_expr(p, 1, true);
                if (el == NULL) {
                    vec_free(&elems);
                    return NULL;
                }
                if (!vec_push(&elems, &el)) {
                    vec_free(&elems);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
            }
            if (!p_expect(p, MB_TOK_RBRACKET)) {
                vec_free(&elems);
                return NULL;
            }
            e = alloc_expr(p, MB_EXPR_ARRAY_LIT, sp);
            e->is_vec_list = tok->is_vec_list;
            e->elems = (MbExpr **)vec_freeze(p->arena, &elems, 8u, &e->elem_count);
            return e;
        }
    }

    if (tok->kind == MB_TOK_LBRACE) {
        return parse_block(p);
    }

    if (tok->kind == MB_TOK_KW_IF) {
        return parse_if_expr(p);
    }

    if (tok->kind == MB_TOK_KW_WHILE) {
        MbSpan sp = tok->span;
        MbIfChainItem chain[32];
        size_t chain_len = 0u;
        bool has_let = false;
        MbExpr *body;
        (void)p_advance(p);
        if (!parse_condition(p, chain, &chain_len, &has_let, false)) {
            return NULL;
        }
        body = parse_block(p);
        if (body == NULL) {
            return NULL;
        }
        if (!has_let) {
            MbExpr *e = alloc_expr(p, MB_EXPR_WHILE, sp);
            e->cond = chain[0].expr;
            e->then_branch = body;
            return e;
        }
        if (chain_len == 1u && chain[0].is_let) {
            MbExpr *e = alloc_expr(p, MB_EXPR_WHILE, sp);
            e->let_pat = chain[0].pat;
            e->let_scrut = chain[0].expr;
            e->then_branch = body;
            return e;
        }
        /* General Rust 2024 `while` let-chain -> `loop { if <chain> { body } else { break; } }` */
        {
            MbExpr *brk = alloc_expr(p, MB_EXPR_BREAK, sp);
            MbExpr *brk_blk = alloc_expr(p, MB_EXPR_BLOCK, sp);
            size_t i = chain_len;
            MbExpr *cur_then = body;
            MbExpr *outer_if = NULL;
            MbExpr *loop_blk;
            MbExpr *loop_e;
            brk_blk->tail = brk;
            while (i > 0u) {
                MbExpr *node;
                i -= 1u;
                node = alloc_expr(p, MB_EXPR_IF, chain[i].span);
                if (chain[i].is_let) {
                    node->let_pat = chain[i].pat;
                    node->let_scrut = chain[i].expr;
                } else {
                    node->cond = chain[i].expr;
                }
                node->then_branch = cur_then;
                node->else_branch = brk_blk;
                if (i > 0u) {
                    MbExpr *wrap = alloc_expr(p, MB_EXPR_BLOCK, chain[i].span);
                    wrap->tail = node;
                    cur_then = wrap;
                } else {
                    outer_if = node;
                }
            }
            loop_blk = alloc_expr(p, MB_EXPR_BLOCK, sp);
            loop_blk->tail = outer_if;
            loop_e = alloc_expr(p, MB_EXPR_LOOP, sp);
            loop_e->then_branch = loop_blk;
            return loop_e;
        }
    }

    if (tok->kind == MB_TOK_KW_FOR ||
        (tok->kind == MB_TOK_IDENT && mb_str_eq_cstr(tok->text, "inline") &&
         p_peek(p, 1u)->kind == MB_TOK_KW_FOR)) {
        MbSpan sp = tok->span;
        MbPat *fpat;
        MbExpr *iter;
        MbExpr *body;
        MbExpr *e;
        if (tok->kind == MB_TOK_IDENT) {
            (void)p_advance(p); /* `inline` */
        }
        (void)p_advance(p); /* `for` */
        fpat = parse_pattern(p);
        if (fpat == NULL || !p_expect(p, MB_TOK_KW_IN)) {
            return NULL;
        }
        iter = parse_expr(p, 1, false);
        if (iter == NULL) {
            return NULL;
        }
        body = parse_block(p);
        if (body == NULL) {
            return NULL;
        }
        e = alloc_expr(p, MB_EXPR_FOR, sp);
        e->for_pat = fpat;
        e->cond = iter;
        e->then_branch = body;
        return e;
    }

    if (tok->kind == MB_TOK_KW_LOOP) {
        MbSpan sp = tok->span;
        MbExpr *body;
        MbExpr *e;
        (void)p_advance(p);
        body = parse_block(p);
        if (body == NULL) {
            return NULL;
        }
        e = alloc_expr(p, MB_EXPR_LOOP, sp);
        e->then_branch = body;
        return e;
    }

    if (tok->kind == MB_TOK_KW_MATCH) {
        return parse_match_expr(p, NULL);
    }

    /* Labeled loop / while / for / block: `'lbl: loop { ... }`, `'lbl: { ... }` */
    if (tok->kind == MB_TOK_LIFETIME && p_peek(p, 1u)->kind == MB_TOK_COLON) {
        MbStr lbl = tok->text;
        MbExpr *e;
        (void)p_advance(p); /* lifetime */
        (void)p_advance(p); /* ':' */
        e = parse_primary(p, allow_struct_lit);
        if (e == NULL) {
            return NULL;
        }
        e->label = lbl;
        return e;
    }

    if (tok->kind == MB_TOK_KW_BREAK) {
        MbSpan sp = tok->span;
        MbExpr *e = alloc_expr(p, MB_EXPR_BREAK, sp);
        (void)p_advance(p);
        if (p_at(p, MB_TOK_LIFETIME)) {
            e->label = p_advance(p)->text;
        }
        if (!p_at(p, MB_TOK_SEMI) && !p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_COMMA) &&
            !p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_RBRACKET) && !p_at(p, MB_TOK_EOF)) {
            e->lhs = parse_expr(p, 1, allow_struct_lit);
            if (e->lhs == NULL) {
                return NULL;
            }
        }
        return e;
    }

    if (tok->kind == MB_TOK_KW_CONTINUE) {
        MbSpan sp = tok->span;
        MbExpr *e = alloc_expr(p, MB_EXPR_CONTINUE, sp);
        (void)p_advance(p);
        if (p_at(p, MB_TOK_LIFETIME)) {
            e->label = p_advance(p)->text;
        }
        return e;
    }

    if (tok->kind == MB_TOK_KW_RETURN) {
        MbSpan sp = tok->span;
        MbExpr *e = alloc_expr(p, MB_EXPR_RETURN, sp);
        (void)p_advance(p);
        if (!p_at(p, MB_TOK_SEMI) && !p_at(p, MB_TOK_RBRACE) &&
            !p_at(p, MB_TOK_COMMA) && !p_at(p, MB_TOK_EOF)) {
            e->lhs = parse_expr(p, 1, true);
            if (e->lhs == NULL) {
                return NULL;
            }
        }
        return e;
    }

    /* Identifier, self, Self, [::]crate::..., super::..., .Variant, println!(...), turbofish */
    if (tok->kind == MB_TOK_DOT && is_ident_or_using(p_peek(p, 1u)->kind)) {
        (void)p_advance(p); /* '.' */
        tok = p_cur(p);
    }

    if (is_path_segment_tok(tok->kind) ||
        (tok->kind == MB_TOK_COLONCOLON && is_path_segment_tok(p_peek(p, 1u)->kind))) {
        MbSpan sp = tok->span;
        MbVec segs;
        MbType **targs = NULL;
        size_t targ_count = 0u;
        size_t targ_seg_count = 0u;
        MbType **qualifier_targs = NULL;
        size_t qualifier_targ_count = 0u;
        MbStr first;
        MbTokKind first_kind;
        (void)p_eat(p, MB_TOK_COLONCOLON);
        first = p_cur(p)->text;
        first_kind = p_cur(p)->kind;
        (void)p_advance(p);

        /* Built-in println!(...) / print!(...) */
        if (first_kind == MB_TOK_IDENT && p_at(p, MB_TOK_BANG) &&
            (mb_str_eq_cstr(first, "println") || mb_str_eq_cstr(first, "print"))) {
            MbVec args;
            MbStr fmt;
            MbExpr *e;
            (void)p_advance(p); /* '!' */
            if (!p_expect(p, MB_TOK_LPAREN)) {
                return NULL;
            }
            if (p_at(p, MB_TOK_RPAREN)) {
                (void)p_advance(p);
                e = alloc_expr(p, MB_EXPR_PRINT, sp);
                e->print_newline = mb_str_eq_cstr(first, "println");
                e->print_fmt = mb_str_empty();
                return e;
            }
            if (!p_at(p, MB_TOK_STRING)) {
                p_error_expected(p, "format string literal in print!/println!");
                return NULL;
            }
            fmt = p_cur(p)->str_val;
            (void)p_advance(p);
            vec_init(&args, sizeof(MbExpr *));
            while (p_eat(p, MB_TOK_COMMA)) {
                MbExpr *arg;
                if (p_at(p, MB_TOK_RPAREN)) {
                    break;
                }
                arg = parse_expr(p, 1, true);
                if (arg == NULL) {
                    vec_free(&args);
                    return NULL;
                }
                if (!vec_push(&args, &arg)) {
                    vec_free(&args);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                vec_free(&args);
                return NULL;
            }
            e = alloc_expr(p, MB_EXPR_PRINT, sp);
            e->print_newline = mb_str_eq_cstr(first, "println");
            e->print_fmt = fmt;
            e->args = (MbExpr **)vec_freeze(p->arena, &args, 8u, &e->arg_count);
            return e;
        }

        /* Single `self` (not followed by `::`) */
        if (first_kind == MB_TOK_KW_SELF_LOWER && !p_at(p, MB_TOK_COLONCOLON)) {
            MbExpr *e = alloc_expr(p, MB_EXPR_IDENT, sp);
            e->name = first;
            return e;
        }

        vec_init(&segs, sizeof(MbStr));
        if (!vec_push(&segs, &first)) {
            vec_free(&segs);
            p_error(p, sp, "out of memory");
            return NULL;
        }

        while (p_at(p, MB_TOK_COLONCOLON)) {
            if (p_peek(p, 1u)->kind == MB_TOK_LT || p_peek(p, 1u)->kind == MB_TOK_SHL) {
                (void)p_advance(p); /* '::' */
                qualifier_targs = targs;
                qualifier_targ_count = targ_count;
                if (!parse_type_args(p, &targs, &targ_count)) {
                    vec_free(&segs);
                    return NULL;
                }
                targ_seg_count = segs.len;
                continue;
            }
            if (is_path_segment_tok(p_peek(p, 1u)->kind)) {
                MbStr seg;
                (void)p_advance(p); /* '::' */
                seg = p_advance(p)->text;
                if (!vec_push(&segs, &seg)) {
                    vec_free(&segs);
                    p_error(p, sp, "out of memory");
                    return NULL;
                }
                continue;
            }
            break;
        }

        {
            size_t seg_count = 0u;
            MbStr *seg_arr = (MbStr *)vec_freeze(p->arena, &segs, 8u, &seg_count);

            if (allow_struct_lit && p_at(p, MB_TOK_LBRACE)) {
                return parse_struct_lit_body(p, sp, seg_arr, seg_count, targs, targ_count);
            }

            if (seg_count == 1u && targ_count == 0u) {
                MbExpr *e = alloc_expr(p, MB_EXPR_IDENT, sp);
                e->name = seg_arr[0];
                return e;
            }

            {
                MbExpr *e = alloc_expr(p, MB_EXPR_PATH, sp);
                e->path_segs = seg_arr;
                e->path_seg_count = seg_count;
                e->type_args = targs;
                e->type_arg_count = targ_count;
                e->path_type_arg_seg_count = targ_seg_count;
                e->path_qualifier_type_args = qualifier_targs;
                e->path_qualifier_type_arg_count = qualifier_targ_count;
                return e;
            }
        }
    }

    p_error_expected(p, "expression");
    return NULL;
}

static bool parse_arg_list(MbParser *p, MbExpr ***out_args, size_t *out_count) {
    MbVec args;
    if (!p_expect(p, MB_TOK_LPAREN)) {
        return false;
    }
    vec_init(&args, sizeof(MbExpr *));
    while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
        MbExpr *arg;
        if (!parse_outer_attrs(p, NULL)) {
            vec_free(&args);
            return false;
        }
        if (p_at(p, MB_TOK_RPAREN) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        arg = parse_expr(p, 1, true);
        if (arg == NULL) {
            vec_free(&args);
            return false;
        }
        if (!vec_push(&args, &arg)) {
            vec_free(&args);
            p_error(p, arg->span, "out of memory");
            return false;
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    if (!p_expect(p, MB_TOK_RPAREN)) {
        vec_free(&args);
        return false;
    }
    *out_args = (MbExpr **)vec_freeze(p->arena, &args, 8u, out_count);
    return true;
}

static MbExpr *parse_postfix_rest(MbParser *p, MbExpr *expr, bool statement) {
    for (;;) {
        /* A bare block in statement position may take field/method and try suffixes.
         * A following '(' or '[' instead begins another expression. */
        bool block_complete = statement && expr_ends_with_block(expr);
        if (!block_complete && p_at(p, MB_TOK_LPAREN)) {
            MbSpan sp = p_cur(p)->span;
            MbExpr **cargs = NULL;
            size_t carg_count = 0u;
            MbExpr *lowered;
            if (!parse_arg_list(p, &cargs, &carg_count)) {
                return NULL;
            }
            lowered = lower_qtype_call_expr(p, expr, sp, cargs, carg_count);
            if (lowered != NULL) {
                expr = lowered;
                continue;
            }
            {
                MbExpr *call = alloc_expr(p, MB_EXPR_CALL, sp);
                call->callee = expr;
                call->args = cargs;
                call->arg_count = carg_count;
                expr = call;
            }
            continue;
        }
        expr = lower_qtype_value_expr(p, expr);
        if (p_eat(p, MB_TOK_DOT)) {
            if (p_at(p, MB_TOK_KW_MATCH)) {
                expr = parse_match_expr(p, expr);
                if (expr == NULL) { return NULL; }
                continue;
            }
            if (p_at(p, MB_TOK_INT) || p_at(p, MB_TOK_FLOAT)) {
                expr = parse_tuple_postfix(p, expr);
                if (expr == NULL) { return NULL; }
                continue;
            }
            {
                MbStr member;
                MbSpan mspan;
                MbType **mtargs = NULL;
                size_t mtarg_count = 0u;
                if (!p_expect_ident(p, &member, &mspan)) {
                    return NULL;
                }
                if (p_at(p, MB_TOK_COLONCOLON) &&
                    (p_peek(p, 1u)->kind == MB_TOK_LT || p_peek(p, 1u)->kind == MB_TOK_SHL)) {
                    (void)p_advance(p); /* '::' */
                    if (!parse_type_args(p, &mtargs, &mtarg_count)) {
                        return NULL;
                    }
                }
                if (p_at(p, MB_TOK_LPAREN)) {
                    MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, mspan);
                    mc->lhs = expr;
                    mc->name = member;
                    mc->type_args = mtargs;
                    mc->type_arg_count = mtarg_count;
                    if (!parse_arg_list(p, &mc->args, &mc->arg_count)) {
                        return NULL;
                    }
                    expr = mc;
                } else {
                    MbExpr *fld = alloc_expr(p, MB_EXPR_FIELD, mspan);
                    fld->lhs = expr;
                    fld->name = member;
                    expr = fld;
                }
            }
            continue;
        }
        if (!block_complete && p_at(p, MB_TOK_LBRACKET)) {
            MbSpan sp = p_cur(p)->span;
            MbExpr *idx;
            MbExpr *ix;
            (void)p_advance(p);
            idx = parse_expr(p, 1, true);
            if (idx == NULL || !p_expect(p, MB_TOK_RBRACKET)) {
                return NULL;
            }
            ix = alloc_expr(p, MB_EXPR_INDEX, sp);
            ix->lhs = expr;
            ix->rhs = idx;
            expr = ix;
            continue;
        }
        if (p_at(p, MB_TOK_QUESTION)) {
            MbSpan sp = p_cur(p)->span;
            MbExpr *te = alloc_expr(p, MB_EXPR_TRY, sp);
            (void)p_advance(p);
            te->lhs = expr;
            expr = te;
            continue;
        }
        break;
    }
    return expr;
}

static MbExpr *parse_postfix(MbParser *p, bool allow_struct_lit) {
    MbExpr *expr = parse_primary(p, allow_struct_lit);
    return expr != NULL ? parse_postfix_rest(p, expr, false) : NULL;
}

static MbExpr *parse_unary(MbParser *p, bool allow_struct_lit) {
    const MbToken *tok = p_cur(p);
    if (tok->kind == MB_TOK_MINUS || tok->kind == MB_TOK_BANG ||
        tok->kind == MB_TOK_STAR || tok->kind == MB_TOK_AMP || tok->kind == MB_TOK_ANDAND) {
        MbSpan sp = tok->span;
        MbUnOp op;
        MbExpr *operand;
        MbExpr *e;
        if (tok->kind == MB_TOK_ANDAND) {
            /* `&&expr` / `&&mut expr` -> `&(&[mut] expr)` */
            MbExpr *inner_ref;
            MbUnOp inner_op;
            (void)p_advance(p);
            inner_op = p_eat(p, MB_TOK_KW_MUT) ? MB_UN_REF_MUT : MB_UN_REF;
            operand = parse_unary(p, allow_struct_lit);
            if (operand == NULL) {
                return NULL;
            }
            inner_ref = alloc_expr(p, MB_EXPR_UNARY, sp);
            inner_ref->un_op = inner_op;
            inner_ref->lhs = operand;
            e = alloc_expr(p, MB_EXPR_UNARY, sp);
            e->un_op = MB_UN_REF;
            e->lhs = inner_ref;
            return e;
        }
        (void)p_advance(p);
        if (tok->kind == MB_TOK_MINUS) {
            op = MB_UN_NEG;
        } else if (tok->kind == MB_TOK_BANG) {
            op = MB_UN_NOT;
        } else if (tok->kind == MB_TOK_STAR) {
            op = MB_UN_DEREF;
        } else {
            /* Rust 2024 `&raw const expr` / `&raw mut expr` */
            if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "raw") &&
                (p_peek(p, 1u)->kind == MB_TOK_KW_CONST || p_peek(p, 1u)->kind == MB_TOK_KW_MUT)) {
                (void)p_advance(p); /* `raw` */
                op = p_advance(p)->kind == MB_TOK_KW_MUT ? MB_UN_RAW_MUT : MB_UN_RAW_CONST;
            } else {
                op = p_eat(p, MB_TOK_KW_MUT) ? MB_UN_REF_MUT : MB_UN_REF;
            }
        }
        operand = parse_unary(p, allow_struct_lit);
        if (operand == NULL) {
            return NULL;
        }
        e = alloc_expr(p, MB_EXPR_UNARY, sp);
        e->un_op = op;
        e->lhs = operand;
        return e;
    }
    return parse_postfix(p, allow_struct_lit);
}

static int binop_info(MbTokKind kind, MbBinOp *out_op, bool *out_right_assoc) {
    *out_right_assoc = false;
    switch (kind) {
        case MB_TOK_EQ: *out_op = MB_BIN_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_PLUS_EQ: *out_op = MB_BIN_ADD_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_MINUS_EQ: *out_op = MB_BIN_SUB_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_STAR_EQ: *out_op = MB_BIN_MUL_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_SLASH_EQ: *out_op = MB_BIN_DIV_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_PERCENT_EQ: *out_op = MB_BIN_REM_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_AMP_EQ: *out_op = MB_BIN_BIT_AND_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_PIPE_EQ: *out_op = MB_BIN_BIT_OR_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_CARET_EQ: *out_op = MB_BIN_BIT_XOR_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_SHL_EQ: *out_op = MB_BIN_SHL_ASSIGN; *out_right_assoc = true; return 1;
        case MB_TOK_SHR_EQ: *out_op = MB_BIN_SHR_ASSIGN; *out_right_assoc = true; return 1;

        case MB_TOK_OROR: *out_op = MB_BIN_OR; return 4;
        case MB_TOK_ANDAND: *out_op = MB_BIN_AND; return 5;

        case MB_TOK_EQEQ: *out_op = MB_BIN_EQ; return 6;
        case MB_TOK_NE: *out_op = MB_BIN_NE; return 6;
        case MB_TOK_LT: *out_op = MB_BIN_LT; return 6;
        case MB_TOK_LE: *out_op = MB_BIN_LE; return 6;
        case MB_TOK_GT: *out_op = MB_BIN_GT; return 6;
        case MB_TOK_GE: *out_op = MB_BIN_GE; return 6;

        case MB_TOK_PIPE: *out_op = MB_BIN_BIT_OR; return 7;
        case MB_TOK_CARET: *out_op = MB_BIN_BIT_XOR; return 8;
        case MB_TOK_AMP: *out_op = MB_BIN_BIT_AND; return 9;
        case MB_TOK_SHL: *out_op = MB_BIN_SHL; return 10;
        case MB_TOK_SHR: *out_op = MB_BIN_SHR; return 10;

        case MB_TOK_PLUS: *out_op = MB_BIN_ADD; return 11;
        case MB_TOK_MINUS: *out_op = MB_BIN_SUB; return 11;

        case MB_TOK_STAR: *out_op = MB_BIN_MUL; return 12;
        case MB_TOK_SLASH: *out_op = MB_BIN_DIV; return 12;
        case MB_TOK_PERCENT: *out_op = MB_BIN_REM; return 12;
        default: return 0;
    }
}

/* Reserve a prefix once, including against identifiers introduced by macros.
 * Nested pipe blocks can then use ordinary local shadowing. */
static MbStr pipe_local_name(MbParser *p) {
    if (p->pipe_local.len == 0u) {
        MbStrBuf name;
        size_t i;
        mb_strbuf_init(&name);
        mb_strbuf_push_cstr(&name, "mb_pipe");
        for (i = 0u; i < p->token_count; ++i) {
            MbStr tok = p->tokens[i].text;
            if (p->tokens[i].kind != MB_TOK_IDENT || tok.len < name.len ||
                memcmp(tok.ptr, name.data, name.len) != 0) { continue; }
            while (name.len < tok.len && tok.ptr[name.len] == '_') {
                mb_strbuf_push_char(&name, '_');
            }
            mb_strbuf_push_char(&name, '_');
        }
        p->pipe_local = mb_arena_copy_str(p->arena, mb_strbuf_as_str(&name));
        mb_strbuf_free(&name);
    }
    return p->pipe_local;
}

static bool pipe_pure(const MbExpr *e) {
    return e->kind == MB_EXPR_IDENT || e->kind == MB_EXPR_PATH ||
           (e->kind == MB_EXPR_UNARY && e->un_op == MB_UN_NEG &&
            (e->lhs->kind == MB_EXPR_INT || e->lhs->kind == MB_EXPR_FLOAT)) ||
           e->kind == MB_EXPR_INT || e->kind == MB_EXPR_FLOAT || e->kind == MB_EXPR_BOOL ||
           e->kind == MB_EXPR_CHAR || e->kind == MB_EXPR_STR || e->kind == MB_EXPR_BYTE_STR;
}

/* Reuse ordinary calls so inference, capability forwarding and drops see
 * exactly one use of the input. Only a direct argument can be a hole. */
static MbExpr *lower_pipe(MbParser *p, MbExpr *input, MbExpr *target, MbSpan span) {
    MbExpr *call = target;
    MbExpr *result;
    MbExpr *receiver;
    bool hoist;
    MbExpr **args;
    size_t i, hole = SIZE_MAX;
    if (target->kind != MB_EXPR_CALL && target->kind != MB_EXPR_METHOD_CALL) {
        call = alloc_expr(p, MB_EXPR_CALL, span);
        call->callee = target;
    }
    for (i = 0u; i < call->arg_count; ++i) {
        MbExpr *arg = call->args[i];
        if (arg->kind == MB_EXPR_IDENT && mb_str_eq_cstr(arg->name, "_")) {
            if (hole != SIZE_MAX) {
                p_error(p, arg->span, "pipe target accepts only one placeholder");
                return NULL;
            }
            hole = i;
        }
    }
    /* A pipe evaluates its input before the receiver and arguments to the
     * left of the hole, including locals that the input might mutate. */
    receiver = call->kind == MB_EXPR_METHOD_CALL ? call->lhs : call->callee;
    hoist = !pipe_pure(receiver) || (call->kind == MB_EXPR_METHOD_CALL &&
            receiver->kind == MB_EXPR_IDENT && !pipe_pure(input));
    /* Later arguments can also mutate the input before C reads it. */
    for (i = 0u; i < call->arg_count && !hoist; ++i) {
        if (i == hole) { continue; }
        MbExpr *arg = call->args[i];
        hoist = !pipe_pure(arg) || (arg->kind == MB_EXPR_IDENT && !pipe_pure(input));
    }
    result = call;
    /* A literal cannot observe side effects. Leave it at the argument site
     * so an unsuffixed number still receives the parameter's type. */
    if (hoist && (!pipe_pure(input) || input->kind == MB_EXPR_IDENT || input->kind == MB_EXPR_PATH)) {
        MbStmt *binding = mb_arena_alloc(p->arena, sizeof(*binding), 8u);
        binding->kind = MB_STMT_LET;
        binding->span = input->span;
        binding->name = pipe_local_name(p);
        binding->init = input;
        input = alloc_expr(p, MB_EXPR_IDENT, binding->span);
        input->name = binding->name;
        result = alloc_expr(p, MB_EXPR_BLOCK, span);
        result->is_pipe_block = true;
        result->stmts = mb_arena_alloc(p->arena, sizeof(*result->stmts), 8u);
        result->stmts[0] = binding;
        result->stmt_count = 1u;
        result->tail = call;
    }
    if (hole != SIZE_MAX) {
        call->args[hole] = input;
        return result;
    }
    if (call->arg_count >= SIZE_MAX / sizeof(*args)) {
        p_error(p, span, "too many pipe arguments");
        return NULL;
    }
    args = mb_arena_alloc(p->arena, (call->arg_count + 1u) * sizeof(*args), 8u);
    args[0] = input;
    if (call->arg_count != 0u) {
        memcpy(args + 1u, call->args, call->arg_count * sizeof(*args));
    }
    call->args = args;
    call->arg_count += 1u;
    return result;
}

/* A block scrutinee in a prefix match has no top-level arm arrow. */
static bool at_pipe_match(const MbParser *p, bool allow_struct_lit) {
    size_t i, depth = 0u;
    if (!p_at(p, MB_TOK_KW_MATCH) || p_peek(p, 1u)->kind != MB_TOK_LBRACE) { return false; }
    for (i = 2u; i < p->token_count - p->pos; ++i) {
        MbTokKind k = p_peek(p, i)->kind;
        if (k == MB_TOK_FATARROW && depth == 0u) { return true; }
        if (k == MB_TOK_LBRACE || k == MB_TOK_LPAREN || k == MB_TOK_LBRACKET) {
            ++depth;
        } else if (k == MB_TOK_RBRACE || k == MB_TOK_RPAREN || k == MB_TOK_RBRACKET) {
            if (depth == 0u) {
                return i == 2u && (!allow_struct_lit || p_peek(p, i + 1u)->kind != MB_TOK_LBRACE);
            }
            --depth;
        }
    }
    return false;
}

static MbExpr *parse_expr_rhs(MbParser *p, MbExpr *lhs, int min_prec, bool allow_struct_lit) {
    for (;;) {
        if (at_pipe(p, 0u)) {
            MbSpan span = p_cur(p)->span;
            if (min_prec > 3) { break; }
            (void)p_advance(p);
            (void)p_advance(p);
            if (at_pipe_match(p, allow_struct_lit)) {
                lhs = parse_match_expr(p, lhs);
                if (lhs != NULL) { lhs = parse_postfix_rest(p, lhs, false); }
            } else {
                MbExpr *target = parse_expr(p, 4, allow_struct_lit);
                if (target == NULL) { return NULL; }
                lhs = lower_pipe(p, lhs, target, span);
            }
            if (lhs == NULL) { return NULL; }
            continue;
        }
        if ((p_at(p, MB_TOK_DOTDOT) || p_at(p, MB_TOK_DOTDOTEQ)) && 2 >= min_prec) {
            MbSpan sp = p_cur(p)->span;
            bool inclusive = p_at(p, MB_TOK_DOTDOTEQ);
            MbExpr *rhs = NULL;
            MbExpr *rng;
            (void)p_advance(p);
            if (!p_at(p, MB_TOK_RBRACKET) && !p_at(p, MB_TOK_RPAREN) &&
                !p_at(p, MB_TOK_COMMA) && !p_at(p, MB_TOK_SEMI) &&
                !p_at(p, MB_TOK_RBRACE) && !(!allow_struct_lit && p_at(p, MB_TOK_LBRACE))) {
                rhs = parse_expr(p, 3, allow_struct_lit);
                if (rhs == NULL) {
                    return NULL;
                }
            }
            rng = alloc_expr(p, MB_EXPR_RANGE, sp);
            rng->lhs = lhs;
            rng->rhs = rhs;
            rng->range_inclusive = inclusive;
            lhs = rng;
            continue;
        }

        if (p_at(p, MB_TOK_KW_AS) && 13 >= min_prec) {
            MbSpan sp = p_cur(p)->span;
            MbType *ty;
            MbExpr *cast;
            (void)p_advance(p);
            ty = parse_type(p);
            if (ty == NULL) {
                return NULL;
            }
            cast = alloc_expr(p, MB_EXPR_CAST, sp);
            cast->lhs = lhs;
            cast->cast_ty = ty;
            lhs = cast;
            continue;
        }

        {
            MbBinOp op = MB_BIN_ADD;
            bool right_assoc = false;
            int prec = binop_info(p_cur(p)->kind, &op, &right_assoc);
            if (op == MB_BIN_AND && p_peek(p, 1u)->kind == MB_TOK_KW_LET) {
                break;
            }
            if (prec == 0 || prec < min_prec) {
                break;
            }
            {
                MbSpan sp = p_cur(p)->span;
                int next_min = right_assoc ? prec : (prec + 1);
                MbExpr *rhs;
                MbExpr *bin;
                (void)p_advance(p);
                rhs = parse_expr(p, next_min, allow_struct_lit);
                if (rhs == NULL) {
                    return NULL;
                }
                bin = alloc_expr(p, MB_EXPR_BINARY, sp);
                bin->bin_op = op;
                bin->lhs = lhs;
                bin->rhs = rhs;
                lhs = bin;
            }
        }
    }
    return lhs;
}

static MbExpr *parse_expr(MbParser *p, int min_prec, bool allow_struct_lit) {
    MbExpr *lhs = parse_unary(p, allow_struct_lit);
    if (lhs == NULL) {
        return NULL;
    }
    return parse_expr_rhs(p, lhs, min_prec, allow_struct_lit);
}

/* Keep the signature and definition site. No expression may be resolved or
 * constant-folded as a substitute for the original comptime-only body. */
static void erase_comptime_body(MbParser *p, MbItem *fn) {
    MbErasedBody *site;
    if (fn->kind != MB_ITEM_FN || fn->body == NULL) { return; }
    site = (MbErasedBody *)mb_arena_alloc(p->arena, sizeof(*site), 8u);
    site->name = fn->name;
    site->filename = mb_arena_copy_str(p->arena, mb_str_from_cstr(
        p->filename != NULL ? p->filename : "<input>"));
    fn->comptime_erased = site;
    fn->body = NULL;
}

static MbExpr *parse_block(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbVec stmts;
    MbExpr *tail = NULL;
    MbExpr *blk;

    if (!p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }
    vec_init(&stmts, sizeof(MbStmt *));

    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        bool is_comptime = false;
        MbItemAttrs attrs = {0};
        if (p_eat(p, MB_TOK_SEMI)) {
            continue;
        }
        if (p_at(p, MB_TOK_HASH) && p_peek(p, 1u)->kind == MB_TOK_LBRACKET) {
            if (!parse_outer_attrs_ex(p, NULL, NULL, &is_comptime, NULL, NULL, NULL, NULL, NULL, &attrs)) {
                vec_free(&stmts);
                return NULL;
            }
            if (!is_comptime && !attrs.linear && !attrs.provide && !attrs.drop_with && !attrs.consumes &&
                attrs.align == 0u && !attrs.repr_c && attrs.tag_prim == MB_PRIM_NONE) { continue; }
        }
        if (p_at(p, MB_TOK_KW_LET)) {
            MbStmt *st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
            MbPat *lpat;
            st->kind = MB_STMT_LET;
            st->span = p_cur(p)->span;
            (void)p_advance(p);
            /* Keep ordinary `let using = ...` and `let using: T = ...` valid. */
            if (p_at(p, MB_TOK_KW_USING) &&
                (p_peek(p, 1u)->kind == MB_TOK_KW_MUT || is_ident_or_using(p_peek(p, 1u)->kind))) {
                (void)p_advance(p);
                st->is_using_let = true;
            }
            lpat = parse_pattern(p);
            if (lpat == NULL) {
                vec_free(&stmts);
                return NULL;
            }
            if (lpat->kind == MB_PAT_IDENT && !lpat->is_ref) {
                st->name = lpat->name;
                st->is_mut = lpat->is_mut;
            } else if (lpat->kind == MB_PAT_WILDCARD) {
                st->name = mb_str_from_cstr("_");
            } else {
                st->pat = lpat;
            }
            if (p_eat(p, MB_TOK_COLON)) {
                st->ty = parse_type(p);
                if (st->ty == NULL) {
                    vec_free(&stmts);
                    return NULL;
                }
            }
            if (p_eat(p, MB_TOK_EQ)) {
                st->init = parse_expr(p, 1, true);
                if (st->init == NULL) {
                    vec_free(&stmts);
                    return NULL;
                }
                if (p_eat(p, MB_TOK_KW_ELSE)) {
                    if (st->pat == NULL) {
                        st->pat = lpat;
                    }
                    st->else_branch = parse_block(p);
                    if (st->else_branch == NULL) {
                        vec_free(&stmts);
                        return NULL;
                    }
                }
            } else {
                st->init = NULL;
            }
            if (st->is_using_let && (st->pat != NULL || st->init == NULL ||
                                     mb_str_eq_cstr(st->name, "_"))) {
                p_error(p, st->span, "expected a named, initialized `let using` binding");
                vec_free(&stmts);
                return NULL;
            }
            if (!p_expect(p, MB_TOK_SEMI)) {
                vec_free(&stmts);
                return NULL;
            }
            if (!vec_push(&stmts, &st)) {
                vec_free(&stmts);
                p_error(p, st->span, "out of memory");
                return NULL;
            }
            continue;
        }

        /* Block-local item declarations (`struct`, `union`, `enum`, `const X: T = ...`, `static`,
         * `type`, `use`, `fn`, `trait`, `impl`, `mod`, `extern`, `pub ...`, `unsafe fn/impl/trait/extern`) */
        if (p_at(p, MB_TOK_KW_STRUCT) || p_at(p, MB_TOK_KW_ENUM) || p_at(p, MB_TOK_KW_TRAIT) ||
            p_at(p, MB_TOK_KW_IMPL) || p_at(p, MB_TOK_KW_USE) || p_at(p, MB_TOK_KW_TYPE) ||
            p_at(p, MB_TOK_KW_STATIC) || p_at(p, MB_TOK_KW_FN) || p_at(p, MB_TOK_KW_MOD) ||
            p_at(p, MB_TOK_KW_PUB) || p_at(p, MB_TOK_KW_EXTERN) ||
            (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "async") &&
             (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) ||
            (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "union") &&
             p_peek(p, 1u)->kind == MB_TOK_IDENT) ||
            (p_at(p, MB_TOK_KW_CONST) && p_peek(p, 1u)->kind != MB_TOK_LBRACE) ||
            (p_at(p, MB_TOK_KW_UNSAFE) &&
             (p_peek(p, 1u)->kind == MB_TOK_KW_FN ||
              p_peek(p, 1u)->kind == MB_TOK_KW_IMPL ||
              p_peek(p, 1u)->kind == MB_TOK_KW_TRAIT ||
              p_peek(p, 1u)->kind == MB_TOK_KW_EXTERN))) {
            bool li_pub = false;
            bool li_const_fn = false;
            bool li_unsafe = false;
            MbItem *li = NULL;
            MbStmt *st;
            if (!parse_vis(p, &li_pub)) {
                vec_free(&stmts);
                return NULL;
            }
            if (p_at(p, MB_TOK_KW_CONST) &&
                (p_peek(p, 1u)->kind == MB_TOK_KW_FN ||
                 (p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE && p_peek(p, 2u)->kind == MB_TOK_KW_FN))) {
                (void)p_advance(p);
                li_const_fn = true;
            }
            if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "async") &&
                (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) {
                (void)p_advance(p);
            }
            if (p_at(p, MB_TOK_KW_UNSAFE) &&
                (p_peek(p, 1u)->kind == MB_TOK_KW_FN ||
                 p_peek(p, 1u)->kind == MB_TOK_KW_IMPL ||
                 p_peek(p, 1u)->kind == MB_TOK_KW_TRAIT ||
                 p_peek(p, 1u)->kind == MB_TOK_KW_EXTERN)) {
                (void)p_advance(p);
                li_unsafe = true;
            }
            if (p_at(p, MB_TOK_KW_EXTERN)) {
                (void)p_advance(p);
                if (p_eat(p, MB_TOK_KW_CRATE)) {
                    MbStr cname;
                    if (!p_expect_ident(p, &cname, NULL)) { vec_free(&stmts); return NULL; }
                    if (p_eat(p, MB_TOK_KW_AS)) {
                        if (!p_expect_ident(p, &cname, NULL)) { vec_free(&stmts); return NULL; }
                    }
                    if (!p_expect(p, MB_TOK_SEMI)) { vec_free(&stmts); return NULL; }
                    continue;
                }
                (void)p_eat(p, MB_TOK_STRING);
                if (p_at(p, MB_TOK_LBRACE)) {
                    if (!skip_balanced(p, MB_TOK_LBRACE, MB_TOK_RBRACE)) {
                        vec_free(&stmts);
                        return NULL;
                    }
                    continue;
                }
                if (p_at(p, MB_TOK_KW_FN)) {
                    li = parse_fn(p, li_pub, li_const_fn, li_unsafe, false, false);
                } else {
                    p_error_expected(p, "'fn' or '{' after 'extern'");
                    vec_free(&stmts);
                    return NULL;
                }
            } else if (p_at(p, MB_TOK_KW_STRUCT) ||
                       (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "union") &&
                        p_peek(p, 1u)->kind == MB_TOK_IDENT)) { li = parse_struct(p, li_pub); }
            else if (p_at(p, MB_TOK_KW_ENUM)) { li = parse_enum(p, li_pub); }
            else if (p_at(p, MB_TOK_KW_CONST)) { li = parse_const_or_static(p, li_pub, false); }
            else if (p_at(p, MB_TOK_KW_STATIC)) { li = parse_const_or_static(p, li_pub, true); }
            else if (p_at(p, MB_TOK_KW_TYPE)) { li = parse_type_alias(p, li_pub); }
            else if (p_at(p, MB_TOK_KW_FN)) { li = parse_fn(p, li_pub, li_const_fn, li_unsafe, false, false); }
            else if (p_at(p, MB_TOK_KW_TRAIT)) { li = parse_trait(p, li_pub); }
            else if (p_at(p, MB_TOK_KW_IMPL)) { li = parse_impl(p, li_unsafe); }
            else if (p_at(p, MB_TOK_KW_MOD)) { li = parse_mod(p, li_pub, false, mb_str_empty()); }
            else if (p_at(p, MB_TOK_KW_USE)) { li = parse_use(p, li_pub); }
            if (li == NULL) {
                vec_free(&stmts);
                return NULL;
            }
            st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
            st->kind = MB_STMT_ITEM;
            apply_item_attrs(li, &attrs);
            st->span = li->span;
            if (is_comptime) { erase_comptime_body(p, li); }
            st->item = li;
            if (!vec_push(&stmts, &st)) {
                vec_free(&stmts);
                p_error(p, st->span, "out of memory");
                return NULL;
            }
            continue;
        }

        {
            bool block_start = starts_with_binding(p, true) || p_at(p, MB_TOK_KW_IF) || p_at(p, MB_TOK_KW_MATCH) ||
                               p_at(p, MB_TOK_KW_WHILE) || p_at(p, MB_TOK_KW_FOR) ||
                               p_at(p, MB_TOK_KW_LOOP) || p_at(p, MB_TOK_LBRACE) ||
                               (p_at(p, MB_TOK_LIFETIME) && p_peek(p, 1u)->kind == MB_TOK_COLON) ||
                               ((p_at(p, MB_TOK_KW_UNSAFE) || p_at(p, MB_TOK_KW_CONST)) &&
                                p_peek(p, 1u)->kind == MB_TOK_LBRACE) ||
                               (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "inline") &&
                                p_peek(p, 1u)->kind == MB_TOK_KW_FOR);
            MbExpr *e;
            if (block_start) {
                e = parse_primary(p, true);
                if (e != NULL) { e = parse_postfix_rest(p, e, true); }
                if (e != NULL && (!expr_ends_with_block(e) || at_pipe(p, 0u))) {
                    e = parse_expr_rhs(p, e, 1, true);
                }
            } else {
                e = parse_expr(p, 1, true);
            }
            if (e == NULL) {
                vec_free(&stmts);
                return NULL;
            }
            if (p_eat(p, MB_TOK_SEMI)) {
                MbStmt *st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
                st->kind = MB_STMT_EXPR;
                st->span = e->span;
                st->expr = e;
                st->has_semi = true;
                if (!vec_push(&stmts, &st)) {
                    vec_free(&stmts);
                    p_error(p, st->span, "out of memory");
                    return NULL;
                }
                continue;
            }
            if (p_at(p, MB_TOK_RBRACE)) {
                tail = e;
                break;
            }
            if (expr_ends_with_block(e)) {
                MbStmt *st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
                st->kind = MB_STMT_EXPR;
                st->span = e->span;
                st->expr = e;
                st->has_semi = false;
                if (!vec_push(&stmts, &st)) {
                    vec_free(&stmts);
                    p_error(p, st->span, "out of memory");
                    return NULL;
                }
                continue;
            }
            p_error_expected(p, "';' or '}' after expression");
            vec_free(&stmts);
            return NULL;
        }
    }

    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&stmts);
        return NULL;
    }

    blk = alloc_expr(p, MB_EXPR_BLOCK, sp);
    blk->stmts = (MbStmt **)vec_freeze(p->arena, &stmts, 8u, &blk->stmt_count);
    blk->tail = tail;
    return blk;
}

static MbItem *parse_struct(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbVec fields;
    bool is_tuple = false;
    bool is_unit = false;
    bool is_union = false;
    MbItem *item;

    if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "union")) {
        is_union = true;
        (void)p_advance(p);
        if (!p_expect_ident(p, &name, NULL)) {
            return NULL;
        }
    } else if (!p_expect(p, MB_TOK_KW_STRUCT) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count)) {
        return NULL;
    }
    if (!parse_where_clause(p, generics, generic_count)) {
        return NULL;
    }

    vec_init(&fields, sizeof(MbFieldDecl));
    if (p_eat(p, MB_TOK_SEMI)) {
        /* Unit struct `struct Empty;` */
        is_unit = true;
    } else if (p_eat(p, MB_TOK_LPAREN)) {
        /* Tuple struct `struct Wrapper(i64);` */
        size_t idx = 0u;
        is_tuple = true;
        while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
            MbFieldDecl fd;
            MbStrBuf fn_sb;
            bool fpub = false;
            memset(&fd, 0, sizeof(fd));
            if (!parse_outer_attrs(p, NULL)) {
                vec_free(&fields);
                return NULL;
            }
            if (p_at(p, MB_TOK_RPAREN) || p_at(p, MB_TOK_EOF)) {
                break;
            }
            if (!parse_vis(p, &fpub)) {
                vec_free(&fields);
                return NULL;
            }
            fd.span = p_cur(p)->span;
            fd.ty = parse_type(p);
            if (fd.ty == NULL) {
                vec_free(&fields);
                return NULL;
            }
            /* Optional default field value: `pub rounds: u32 = SPIN_ROUNDS,` */
            if (p_eat(p, MB_TOK_EQ)) {
                fd.default_expr = parse_expr(p, 1, true);
                if (fd.default_expr == NULL) {
                    vec_free(&fields);
                    return NULL;
                }
            }
            mb_strbuf_init(&fn_sb);
            mb_strbuf_push_char(&fn_sb, '_');
            mb_strbuf_push_u64(&fn_sb, (uint64_t)idx);
            fd.name = mb_arena_copy_str(p->arena, mb_strbuf_as_str(&fn_sb));
            mb_strbuf_free(&fn_sb);
            idx += 1u;
            if (!vec_push(&fields, &fd)) {
                vec_free(&fields);
                p_error(p, fd.span, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
        }
        if (!p_expect(p, MB_TOK_RPAREN) || !p_expect(p, MB_TOK_SEMI)) {
            vec_free(&fields);
            return NULL;
        }
    } else {
        if (!p_expect(p, MB_TOK_LBRACE)) {
            vec_free(&fields);
            return NULL;
        }
        while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
            MbFieldDecl fd;
            bool fpub = false;
            memset(&fd, 0, sizeof(fd));
            if (!parse_outer_attrs(p, NULL)) {
                vec_free(&fields);
                return NULL;
            }
            if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
                break;
            }
            if (!parse_vis(p, &fpub)) {
                vec_free(&fields);
                return NULL;
            }
            if (!p_expect_ident(p, &fd.name, &fd.span) || !p_expect(p, MB_TOK_COLON)) {
                vec_free(&fields);
                return NULL;
            }
            fd.ty = parse_type(p);
            if (fd.ty == NULL) {
                vec_free(&fields);
                return NULL;
            }
            /* Optional default field value: `pub rounds: u32 = SPIN_ROUNDS,` */
            if (p_eat(p, MB_TOK_EQ)) {
                fd.default_expr = parse_expr(p, 1, true);
                if (fd.default_expr == NULL) {
                    vec_free(&fields);
                    return NULL;
                }
            }
            if (!vec_push(&fields, &fd)) {
                vec_free(&fields);
                p_error(p, fd.span, "out of memory");
                return NULL;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
        }
        if (!p_expect(p, MB_TOK_RBRACE)) {
            vec_free(&fields);
            return NULL;
        }
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_STRUCT;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->generics = generics;
    item->generic_count = generic_count;
    item->is_tuple_struct = is_tuple;
    item->is_unit_struct = is_unit;
    item->is_union = is_union;
    item->fields = (MbFieldDecl *)vec_freeze(p->arena, &fields, 8u, &item->field_count);
    return item;
}

static MbItem *parse_enum(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbVec variants;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_ENUM) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count) ||
        !parse_where_clause(p, generics, generic_count) ||
        !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&variants, sizeof(MbVariantDecl));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbVariantDecl vd;
        memset(&vd, 0, sizeof(vd));
        if (!parse_outer_attrs(p, NULL)) {
            vec_free(&variants);
            return NULL;
        }
        if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (!p_expect_ident(p, &vd.name, &vd.span)) {
            vec_free(&variants);
            return NULL;
        }
        vd.kind = MB_VAR_UNIT;
        if (p_eat(p, MB_TOK_LPAREN)) {
            MbVec ttys;
            vec_init(&ttys, sizeof(MbType *));
            vd.kind = MB_VAR_TUPLE;
            while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                MbType *ty;
                if (!parse_outer_attrs(p, NULL)) {
                    vec_free(&ttys);
                    vec_free(&variants);
                    return NULL;
                }
                if (p_at(p, MB_TOK_RPAREN) || p_at(p, MB_TOK_EOF)) {
                    break;
                }
                ty = parse_type(p);
                if (ty == NULL) {
                    vec_free(&ttys);
                    vec_free(&variants);
                    return NULL;
                }
                if (!vec_push(&ttys, &ty)) {
                    vec_free(&ttys);
                    vec_free(&variants);
                    p_error(p, vd.span, "out of memory");
                    return NULL;
                }
                if (!p_eat(p, MB_TOK_COMMA)) {
                    break;
                }
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                vec_free(&ttys);
                vec_free(&variants);
                return NULL;
            }
            vd.tuple_tys = (MbType **)vec_freeze(p->arena, &ttys, 8u, &vd.tuple_count);
        } else if (p_eat(p, MB_TOK_LBRACE)) {
            MbVec flds;
            vec_init(&flds, sizeof(MbFieldDecl));
            vd.kind = MB_VAR_STRUCT;
            while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
                MbFieldDecl fd;
                memset(&fd, 0, sizeof(fd));
                if (!parse_outer_attrs(p, NULL)) {
                    vec_free(&flds);
                    vec_free(&variants);
                    return NULL;
                }
                if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
                    break;
                }
                if (!p_expect_ident(p, &fd.name, &fd.span) || !p_expect(p, MB_TOK_COLON)) {
                    vec_free(&flds);
                    vec_free(&variants);
                    return NULL;
                }
                fd.ty = parse_type(p);
                if (fd.ty == NULL) {
                    vec_free(&flds);
                    vec_free(&variants);
                    return NULL;
                }
                if (!vec_push(&flds, &fd)) {
                    vec_free(&flds);
                    vec_free(&variants);
                    p_error(p, fd.span, "out of memory");
                    return NULL;
                }
                if (!p_eat(p, MB_TOK_COMMA)) {
                    break;
                }
            }
            if (!p_expect(p, MB_TOK_RBRACE)) {
                vec_free(&flds);
                vec_free(&variants);
                return NULL;
            }
            vd.fields = (MbFieldDecl *)vec_freeze(p->arena, &flds, 8u, &vd.field_count);
        }
        if (p_eat(p, MB_TOK_EQ)) {
            /* Explicit discriminant: `Variant = 0` or `Variant { f: u8 } = 1` */
            vd.discriminant = parse_expr(p, 1, true);
            if (vd.discriminant == NULL) {
                vec_free(&variants);
                return NULL;
            }
        }

        if (!vec_push(&variants, &vd)) {
            vec_free(&variants);
            p_error(p, vd.span, "out of memory");
            return NULL;
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&variants);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_ENUM;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->generics = generics;
    item->generic_count = generic_count;
    item->variants = (MbVariantDecl *)vec_freeze(p->arena, &variants, 8u, &item->variant_count);
    return item;
}

static MbItem *parse_const_or_static(MbParser *p, bool is_pub, bool is_static) {
    MbSpan sp = p_cur(p)->span;
    bool is_mut = false;
    bool is_anon = false;
    MbStr name;
    MbType *ty;
    MbExpr *val = NULL;
    MbItem *item;

    if (!p_expect(p, is_static ? MB_TOK_KW_STATIC : MB_TOK_KW_CONST)) {
        return NULL;
    }
    if (is_static) {
        is_mut = p_eat(p, MB_TOK_KW_MUT);
    }
    if (!p_expect_ident(p, &name, NULL) || !p_expect(p, MB_TOK_COLON)) {
        return NULL;
    }
    if (!is_static && mb_str_eq_cstr(name, "_")) {
        is_anon = true;
    }
    ty = parse_type(p);
    if (ty == NULL) {
        return NULL;
    }
    if (p_eat(p, MB_TOK_EQ)) {
        val = parse_expr(p, 1, true);
        if (val == NULL) {
            return NULL;
        }
    }
    if (!p_expect(p, MB_TOK_SEMI)) {
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = is_static ? MB_ITEM_STATIC : MB_ITEM_CONST;
    item->span = sp;
    item->is_pub = is_pub;
    item->is_mut = is_mut;
    item->is_anon_const = is_anon;
    item->name = name;
    item->const_ty = ty;
    item->const_val = val;
    return item;
}

static MbItem *parse_type_alias(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbType *target;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_TYPE) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count) || !p_expect(p, MB_TOK_EQ)) {
        return NULL;
    }
    target = parse_type(p);
    if (target == NULL || !p_expect(p, MB_TOK_SEMI)) {
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_TYPE_ALIAS;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->generics = generics;
    item->generic_count = generic_count;
    item->alias_ty = target;
    return item;
}

static MbItem *parse_fn_in_scope(
    MbParser *p,
    bool is_pub,
    bool is_const_fn,
    bool is_unsafe,
    bool allow_self,
    bool allow_bodyless,
    const MbGenericParam *parent_params,
    size_t parent_count
) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbGenericParam *outer_where_params = NULL;
    size_t outer_where_param_count = 0u;
    (void)parent_params;
    (void)parent_count;
    MbSelfKind self_kind = MB_SELF_NONE;
    MbItemAttrs receiver_attrs = {0};
    bool variadic = false;
    MbVec params;
    MbVec param_pats;
    MbVec usings;
    MbType *ret_ty = NULL;
    MbExpr *body = NULL;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_FN) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count) || !p_expect(p, MB_TOK_LPAREN)) {
        return NULL;
    }

    vec_init(&params, sizeof(MbParam));
    vec_init(&param_pats, sizeof(MbStmt *));
    vec_init(&usings, sizeof(MbUsingParam));

    if (allow_self) {
        if (!parse_outer_attrs_ex(p, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, &receiver_attrs)) {
            vec_free(&params);
            vec_free(&param_pats);
            vec_free(&usings);
            return NULL;
        }
        if (p_at(p, MB_TOK_AMP) &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_SELF_LOWER ||
             (p_peek(p, 1u)->kind == MB_TOK_KW_MUT && p_peek(p, 2u)->kind == MB_TOK_KW_SELF_LOWER) ||
             (p_peek(p, 1u)->kind == MB_TOK_LIFETIME &&
              (p_peek(p, 2u)->kind == MB_TOK_KW_SELF_LOWER ||
               (p_peek(p, 2u)->kind == MB_TOK_KW_MUT && p_peek(p, 3u)->kind == MB_TOK_KW_SELF_LOWER))))) {
            (void)p_advance(p); /* '&' */
            (void)p_eat(p, MB_TOK_LIFETIME);
            if (p_eat(p, MB_TOK_KW_MUT)) {
                self_kind = MB_SELF_REF_MUT;
            } else {
                self_kind = MB_SELF_REF;
            }
            (void)p_advance(p); /* 'self' */
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                return NULL;
            }
        } else if (p_at(p, MB_TOK_KW_SELF_LOWER)) {
            (void)p_advance(p);
            self_kind = MB_SELF_VAL;
            if (p_eat(p, MB_TOK_COLON)) {
                if (parse_type(p) == NULL) {
                    vec_free(&params);
                    vec_free(&param_pats);
                    vec_free(&usings);
                    return NULL;
                }
            }
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                return NULL;
            }
        } else if (p_at(p, MB_TOK_KW_MUT) && p_peek(p, 1u)->kind == MB_TOK_KW_SELF_LOWER) {
            (void)p_advance(p);
            (void)p_advance(p);
            self_kind = MB_SELF_VAL;
            if (p_eat(p, MB_TOK_COLON)) {
                if (parse_type(p) == NULL) {
                    vec_free(&params);
                    vec_free(&param_pats);
                    vec_free(&usings);
                    return NULL;
                }
            }
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                return NULL;
            }
        }
    }

    while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
        MbParam prm;
        MbPat *ppat = NULL;
        memset(&prm, 0, sizeof(prm));
        if (!parse_outer_attrs(p, NULL)) {
            vec_free(&params);
            vec_free(&param_pats);
            vec_free(&usings);
            return NULL;
        }
        if (p_at(p, MB_TOK_RPAREN) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (p_eat(p, MB_TOK_DOTDOTDOT)) {
            variadic = true;
            (void)p_eat(p, MB_TOK_COMMA);
            break;
        }
        if ((is_ident_or_using(p_cur(p)->kind) && p_peek(p, 1u)->kind == MB_TOK_COLON) ||
            (p_at(p, MB_TOK_KW_MUT) && is_ident_or_using(p_peek(p, 1u)->kind) &&
             p_peek(p, 2u)->kind == MB_TOK_COLON)) {
            prm.is_mut = p_eat(p, MB_TOK_KW_MUT);
            if (!p_expect_ident(p, &prm.name, &prm.span) || !p_expect(p, MB_TOK_COLON)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                return NULL;
            }
        } else {
            /* Destructuring pattern parameter: `fn f((a, b): (u32, u32))` */
            MbStrBuf syn;
            prm.span = p_cur(p)->span;
            ppat = parse_single_pattern(p);
            if (ppat == NULL || !p_expect(p, MB_TOK_COLON)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                return NULL;
            }
            mb_strbuf_init(&syn);
            mb_strbuf_push_cstr(&syn, "__mb_fp");
            mb_strbuf_push_u64(&syn, (uint64_t)params.len);
            prm.name = mb_arena_copy_str(p->arena, mb_strbuf_as_str(&syn));
            mb_strbuf_free(&syn);
        }
        if (p_eat(p, MB_TOK_DOTDOTDOT)) {
            /* C variadic parameter `mut rest: ...` */
            variadic = true;
            (void)p_eat(p, MB_TOK_COMMA);
            break;
        }
        prm.ty = parse_type(p);
        if (prm.ty == NULL) {
            vec_free(&params);
            vec_free(&param_pats);
            vec_free(&usings);
            return NULL;
        }
        if (ppat != NULL) {
            MbStmt *des = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
            MbExpr *rhs = alloc_expr(p, MB_EXPR_IDENT, prm.span);
            rhs->name = prm.name;
            des->kind = MB_STMT_LET;
            des->span = prm.span;
            des->pat = ppat;
            des->init = rhs;
            if (!vec_push(&param_pats, &des)) {
                vec_free(&params);
                vec_free(&param_pats);
                vec_free(&usings);
                p_error(p, prm.span, "out of memory");
                return NULL;
            }
        }
        if (!vec_push(&params, &prm)) {
            vec_free(&params);
            vec_free(&param_pats);
            vec_free(&usings);
            p_error(p, prm.span, "out of memory");
            return NULL;
        }
        if (!p_eat(p, MB_TOK_COMMA)) {
            break;
        }
    }

    if (!p_expect(p, MB_TOK_RPAREN)) {
        vec_free(&params);
        vec_free(&param_pats);
        vec_free(&usings);
        return NULL;
    }

    MbVec outer;
    bool explicit_empty = false;
    vec_init(&outer, sizeof(MbGenericParam));
    if (!parse_output(p, &ret_ty, &usings, &explicit_empty, false) ||
        !parse_where_bounds(p, generics, generic_count, allow_self ? &outer : NULL) ||
        !parse_using_clauses(p, &usings, &explicit_empty)) {
        vec_free(&params);
        vec_free(&param_pats);
        vec_free(&usings);
        vec_free(&outer);
        return NULL;
    }
    outer_where_params = (MbGenericParam *)vec_freeze(p->arena, &outer, 8u, &outer_where_param_count);
    if (variadic && usings.len != 0u) {
        p_error(p, sp, "variadic functions cannot have hidden `using` parameters");
        vec_free(&params);
        vec_free(&param_pats);
        vec_free(&usings);
        return NULL;
    }

    if (allow_bodyless && p_eat(p, MB_TOK_SEMI)) {
        body = NULL;
    } else {
        body = parse_block(p);
        if (body == NULL) {
            vec_free(&params);
            vec_free(&param_pats);
            vec_free(&usings);
            return NULL;
        }
        if (param_pats.len > 0u) {
            size_t total = param_pats.len + body->stmt_count;
            MbStmt **merged = (MbStmt **)mb_arena_alloc_array(p->arena, total, sizeof(MbStmt *), 8u);
            memcpy(merged, param_pats.data, param_pats.len * sizeof(MbStmt *));
            if (body->stmt_count > 0u) {
                memcpy(merged + param_pats.len, body->stmts, body->stmt_count * sizeof(MbStmt *));
            }
            body->stmts = merged;
            body->stmt_count = total;
        }
    }
    vec_free(&param_pats);

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_FN;
    item->span = sp;
    item->is_pub = is_pub;
    item->is_const_fn = is_const_fn;
    item->is_unsafe = is_unsafe;
    item->name = name;
    item->generics = generics;
    item->generic_count = generic_count;
    item->outer_where_params = outer_where_params;
    item->outer_where_param_count = outer_where_param_count;
    item->self_kind = self_kind;
    item->is_consumes = self_kind != MB_SELF_NONE && receiver_attrs.consumes;
    item->params = (MbParam *)vec_freeze(p->arena, &params, 8u, &item->param_count);
    item->usings = (MbUsingParam *)vec_freeze(p->arena, &usings, 8u, &item->using_count);
    item->explicit_empty_using = explicit_empty;
    item->ret_ty = ret_ty;
    item->body = body;
    return item;
}

static MbItem *parse_fn(MbParser *p, bool is_pub, bool is_const_fn, bool is_unsafe,
                        bool allow_self, bool allow_bodyless) {
    return parse_fn_in_scope(p, is_pub, is_const_fn, is_unsafe, allow_self, allow_bodyless, NULL, 0u);
}

static MbItem *parse_trait(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbVec methods;
    MbVec assoc_types;
    MbVec assoc_consts;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_TRAIT) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count)) {
        return NULL;
    }
    /* Skip optional supertrait bounds `: Super1 + Super2` */
    if (p_eat(p, MB_TOK_COLON)) {
        MbTraitBound *dummy_b = NULL;
        size_t dummy_n = 0u;
        if (!parse_trait_bounds(p, &dummy_b, &dummy_n)) {
            return NULL;
        }
    }
    if (!parse_where_clause(p, generics, generic_count) || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&methods, sizeof(MbItem *));
    vec_init(&assoc_types, sizeof(MbAssocType));
    vec_init(&assoc_consts, sizeof(MbItem *));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        bool m_pub = false;
        bool m_const = false;
        bool m_unsafe = false;
        bool skip_test = false;
        bool is_comptime = false;
        MbItemAttrs attrs = {0};
        if (!parse_outer_attrs_ex(p, &skip_test, NULL, &is_comptime, NULL, NULL, NULL, NULL, NULL, &attrs)) {
            vec_free(&methods);
            vec_free(&assoc_types);
            vec_free(&assoc_consts);
            return NULL;
        }
        if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (!parse_vis(p, &m_pub)) {
            vec_free(&methods);
            vec_free(&assoc_types);
            vec_free(&assoc_consts);
            return NULL;
        }
        if (p_at(p, MB_TOK_KW_TYPE)) {
            MbAssocType at;
            MbGenericParam *gat_params = NULL;
            size_t gat_count = 0u;
            memset(&at, 0, sizeof(at));
            (void)p_advance(p);
            if (!p_expect_ident(p, &at.name, &at.span)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!parse_generic_params(p, &gat_params, &gat_count)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            at.generics = gat_params;
            at.generic_count = gat_count;
            if (p_eat(p, MB_TOK_COLON)) {
                if (!parse_trait_bounds(p, &at.bounds, &at.bound_count)) {
                    vec_free(&methods);
                    vec_free(&assoc_types);
                    vec_free(&assoc_consts);
                    return NULL;
                }
            }
            if (p_eat(p, MB_TOK_EQ)) {
                at.ty = parse_type(p);
                if (at.ty == NULL) {
                    vec_free(&methods);
                    vec_free(&assoc_types);
                    vec_free(&assoc_consts);
                    return NULL;
                }
            }
            if (!parse_where_clause(p, gat_params, gat_count)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!p_expect(p, MB_TOK_SEMI)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!skip_test && !vec_push(&assoc_types, &at)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, at.span, "out of memory");
                return NULL;
            }
            continue;
        }
        if (p_at(p, MB_TOK_KW_CONST) &&
            p_peek(p, 1u)->kind != MB_TOK_KW_FN &&
            p_peek(p, 1u)->kind != MB_TOK_KW_UNSAFE) {
            MbItem *ac = parse_const_or_static(p, m_pub, false);
            if (ac == NULL) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!skip_test && !vec_push(&assoc_consts, &ac)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, ac->span, "out of memory");
                return NULL;
            }
            continue;
        }
        if (p_eat(p, MB_TOK_SEMI)) {
            continue;
        }
        m_const = p_eat(p, MB_TOK_KW_CONST);
        if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "async") &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) {
            (void)p_advance(p);
        }
        m_unsafe = p_eat(p, MB_TOK_KW_UNSAFE);
        if (p_eat(p, MB_TOK_KW_EXTERN)) {
            (void)p_eat(p, MB_TOK_STRING);
        }
        {
            MbItem *m = parse_fn_in_scope(p, m_pub, m_const, m_unsafe, true, true, generics, generic_count);
            if (m == NULL) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            apply_item_attrs(m, &attrs);
            if (is_comptime) { erase_comptime_body(p, m); }
            if (!skip_test && !vec_push(&methods, &m)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, m->span, "out of memory");
                return NULL;
            }
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&methods);
        vec_free(&assoc_types);
        vec_free(&assoc_consts);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_TRAIT;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->generics = generics;
    item->generic_count = generic_count;
    item->methods = (MbItem **)vec_freeze(p->arena, &methods, 8u, &item->method_count);
    item->assoc_types = (MbAssocType *)vec_freeze(p->arena, &assoc_types, 8u, &item->assoc_type_count);
    item->assoc_consts = (MbItem **)vec_freeze(p->arena, &assoc_consts, 8u, &item->assoc_const_count);
    return item;
}

static MbItem *parse_impl(MbParser *p, bool is_unsafe) {
    MbSpan sp = p_cur(p)->span;
    MbGenericParam *generics = NULL;
    size_t generic_count = 0u;
    MbType *first_ty;
    MbPathRef trait_path;
    MbType *target_ty;
    MbVec methods;
    MbVec assoc_types;
    MbVec assoc_consts;
    MbItem *item;

    memset(&trait_path, 0, sizeof(trait_path));

    if (!p_expect(p, MB_TOK_KW_IMPL)) {
        return NULL;
    }
    if (!parse_generic_params(p, &generics, &generic_count)) {
        return NULL;
    }
    (void)p_eat(p, MB_TOK_BANG); /* negative trait impl `impl !Trait for Ty {}` */
    first_ty = parse_type(p);
    if (first_ty == NULL) {
        return NULL;
    }
    if (p_eat(p, MB_TOK_KW_FOR)) {
        if (first_ty->kind != MB_TY_NAMED) {
            p_error(p, first_ty->span, "expected trait path before 'for' in impl");
            return NULL;
        }
        trait_path.segs = first_ty->path_segs;
        trait_path.seg_count = first_ty->path_seg_count;
        trait_path.span = first_ty->span;
        target_ty = parse_type(p);
        if (target_ty == NULL) {
            return NULL;
        }
    } else {
        target_ty = first_ty;
    }

    if (!parse_where_clause(p, generics, generic_count) || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&methods, sizeof(MbItem *));
    vec_init(&assoc_types, sizeof(MbAssocType));
    vec_init(&assoc_consts, sizeof(MbItem *));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        bool m_pub = false;
        bool m_const = false;
        bool m_unsafe = false;
        bool skip_test = false;
        bool is_comptime = false;
        MbItemAttrs attrs = {0};
        if (!parse_outer_attrs_ex(p, &skip_test, NULL, &is_comptime, NULL, NULL, NULL, NULL, NULL, &attrs)) {
            vec_free(&methods);
            vec_free(&assoc_types);
            vec_free(&assoc_consts);
            return NULL;
        }
        if (p_at(p, MB_TOK_RBRACE) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (!parse_vis(p, &m_pub)) {
            vec_free(&methods);
            vec_free(&assoc_types);
            vec_free(&assoc_consts);
            return NULL;
        }
        if (p_at(p, MB_TOK_KW_TYPE)) {
            MbAssocType at;
            MbGenericParam *gat_params = NULL;
            size_t gat_count = 0u;
            memset(&at, 0, sizeof(at));
            (void)p_advance(p);
            if (!p_expect_ident(p, &at.name, &at.span) ||
                !parse_generic_params(p, &gat_params, &gat_count) ||
                !p_expect(p, MB_TOK_EQ)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            at.generics = gat_params;
            at.generic_count = gat_count;
            at.ty = parse_type(p);
            if (at.ty == NULL || !parse_where_clause(p, gat_params, gat_count) || !p_expect(p, MB_TOK_SEMI)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!skip_test && !vec_push(&assoc_types, &at)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, at.span, "out of memory");
                return NULL;
            }
            continue;
        }
        if (p_at(p, MB_TOK_KW_CONST) &&
            p_peek(p, 1u)->kind != MB_TOK_KW_FN &&
            p_peek(p, 1u)->kind != MB_TOK_KW_UNSAFE) {
            MbItem *ac = parse_const_or_static(p, m_pub, false);
            if (ac == NULL) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            if (!skip_test && !vec_push(&assoc_consts, &ac)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, ac->span, "out of memory");
                return NULL;
            }
            continue;
        }
        if (p_eat(p, MB_TOK_SEMI)) {
            continue;
        }
        bool m_default = p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "default");
        if (m_default) { (void)p_advance(p); }
        m_const = p_eat(p, MB_TOK_KW_CONST);
        if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "async") &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) {
            (void)p_advance(p);
        }
        m_unsafe = p_eat(p, MB_TOK_KW_UNSAFE);
        if (p_eat(p, MB_TOK_KW_EXTERN)) {
            (void)p_eat(p, MB_TOK_STRING);
        }
        {
            MbItem *m = parse_fn_in_scope(p, m_pub, m_const, m_unsafe, true, false, generics, generic_count);
            if (m == NULL) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                return NULL;
            }
            m->is_default = m_default;
            apply_item_attrs(m, &attrs);
            if (is_comptime) { erase_comptime_body(p, m); }
            if (!skip_test && !vec_push(&methods, &m)) {
                vec_free(&methods);
                vec_free(&assoc_types);
                vec_free(&assoc_consts);
                p_error(p, m->span, "out of memory");
                return NULL;
            }
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&methods);
        vec_free(&assoc_types);
        vec_free(&assoc_consts);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_IMPL;
    item->span = sp;
    item->is_unsafe = is_unsafe;
    item->generics = generics;
    item->generic_count = generic_count;
    item->trait_path = trait_path;
    item->trait_ty = trait_path.seg_count > 0u ? first_ty : NULL;
    item->impl_target_ty = target_ty;
    if (target_ty->kind == MB_TY_NAMED) {
        item->name = target_ty->name;
    }
    item->methods = (MbItem **)vec_freeze(p->arena, &methods, 8u, &item->method_count);
    item->assoc_types = (MbAssocType *)vec_freeze(p->arena, &assoc_types, 8u, &item->assoc_type_count);
    item->assoc_consts = (MbItem **)vec_freeze(p->arena, &assoc_consts, 8u, &item->assoc_const_count);
    return item;
}

static bool parse_use_tree(MbParser *p, const MbStr *prefix, size_t prefix_len, MbVec *entries) {
    MbVec cur;
    MbSpan sp = p_cur(p)->span;
    size_t i;

    vec_init(&cur, sizeof(MbStr));
    for (i = 0u; i < prefix_len; i += 1u) {
        if (!vec_push(&cur, &prefix[i])) {
            vec_free(&cur);
            p_error(p, sp, "out of memory");
            return false;
        }
    }

    if (prefix_len == 0u) {
        (void)p_eat(p, MB_TOK_COLONCOLON); /* optional leading `::` e.g. `use ::alloc::format;` */
    }
    if (p_eat(p, MB_TOK_LBRACE)) {
        while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
            if (!parse_use_tree(p, (const MbStr *)cur.data, cur.len, entries)) {
                vec_free(&cur);
                return false;
            }
            if (!p_eat(p, MB_TOK_COMMA)) {
                break;
            }
        }
        vec_free(&cur);
        return p_expect(p, MB_TOK_RBRACE);
    }

    if (p_eat(p, MB_TOK_STAR)) {
        /* Glob inside brace group: `use Foo::{self, *};` */
        MbStr star = mb_str_from_cstr("*");
        MbUseEntry ue;
        if (!vec_push(&cur, &star)) {
            vec_free(&cur);
            p_error(p, sp, "out of memory");
            return false;
        }
        memset(&ue, 0, sizeof(ue));
        ue.span = sp;
        ue.is_glob = true;
        ue.alias = star;
        ue.segs = (MbStr *)vec_freeze(p->arena, &cur, 8u, &ue.seg_count);
        if (!vec_push(entries, &ue)) {
            p_error(p, sp, "out of memory");
            return false;
        }
        return true;
    }

    if (!is_path_segment_tok(p_cur(p)->kind)) {
        vec_free(&cur);
        p_error_expected(p, "use path segment");
        return false;
    }

    for (;;) {
        MbStr seg = p_advance(p)->text;
        if (!vec_push(&cur, &seg)) {
            vec_free(&cur);
            p_error(p, sp, "out of memory");
            return false;
        }
        if (p_eat(p, MB_TOK_COLONCOLON)) {
            if (p_at(p, MB_TOK_LBRACE)) {
                bool ok = parse_use_tree(p, (const MbStr *)cur.data, cur.len, entries);
                vec_free(&cur);
                return ok;
            }
            if (p_eat(p, MB_TOK_STAR)) {
                /* Glob import `use foo::*;` recorded with "*" tail */
                MbStr star = mb_str_from_cstr("*");
                if (!vec_push(&cur, &star)) {
                    vec_free(&cur);
                    p_error(p, sp, "out of memory");
                    return false;
                }
                break;
            }
            if (!is_path_segment_tok(p_cur(p)->kind)) {
                vec_free(&cur);
                p_error_expected(p, "path segment after '::' in use");
                return false;
            }
            continue;
        }
        break;
    }

    {
        MbUseEntry ue;
        memset(&ue, 0, sizeof(ue));
        ue.span = sp;
        if (cur.len >= 2u) {
            const MbStr *arr = (const MbStr *)cur.data;
            if (mb_str_eq_cstr(arr[cur.len - 1u], "self")) {
                cur.len -= 1u;
                ue.is_type_only = true;
            }
        }
        if (p_eat(p, MB_TOK_KW_AS)) {
            if (!p_expect_ident(p, &ue.alias, NULL)) {
                vec_free(&cur);
                return false;
            }
        } else if (cur.len > 0u) {
            const MbStr *arr = (const MbStr *)cur.data;
            if (mb_str_eq_cstr(arr[cur.len - 1u], "*")) {
                ue.is_glob = true;
            }
            ue.alias = arr[cur.len - 1u];
        }
        ue.segs = (MbStr *)vec_freeze(p->arena, &cur, 8u, &ue.seg_count);
        if (!vec_push(entries, &ue)) {
            p_error(p, sp, "out of memory");
            return false;
        }
    }
    return true;
}

static MbItem *parse_use(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbVec entries;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_USE)) {
        return NULL;
    }
    vec_init(&entries, sizeof(MbUseEntry));
    if (!parse_use_tree(p, NULL, 0u, &entries) || !p_expect(p, MB_TOK_SEMI)) {
        vec_free(&entries);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_USE;
    item->span = sp;
    item->is_pub = is_pub;
    item->use_entries = (MbUseEntry *)vec_freeze(p->arena, &entries, 8u, &item->use_entry_count);
    return item;
}

static bool load_file_to_arena(MbArena *arena, const char *path, char **out_buf, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    long sz;
    size_t len;
    char *buf;
    size_t nread;

    if (f == NULL) {
        return false;
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        return false;
    }
    sz = ftell(f);
    if (sz < 0L || fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        return false;
    }
    len = (size_t)sz;
    if (len == SIZE_MAX || (long)len != sz) {
        (void)fclose(f);
        return false;
    }
    buf = (char *)mb_arena_alloc(arena, len + 1u, 1u);
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    (void)fclose(f);
    if (nread != len) {
        return false;
    }
    buf[len] = '\0';
    *out_buf = buf;
    *out_len = len;
    return true;
}

static MbStr module_file_dir(const char *filename) {
    const char *file = filename != NULL ? filename : "";
    const char *slash = strrchr(file, '/');
    MbStr dir = {file, slash != NULL ? (size_t)(slash - file) + 1u : 0u};
    return dir;
}

/* Rust 2018: a non-root foo.rs owns foo/, never its siblings. Stage-0
 * treats #[path] files like crate roots, lib.rs, main.rs and mod.rs. */
static MbStr module_child_dir(MbArena *arena, const char *file, bool from_path_attr) {
    MbStr dir = module_file_dir(file);
    const char *base = file + dir.len;
    const char *dot = strrchr(base, '.');
    MbStr stem = {base, dot != NULL ? (size_t)(dot - base) : strlen(base)};
    MbStrBuf path;
    if (from_path_attr || stem.len == 0u || mb_str_eq_cstr(stem, "main") ||
        mb_str_eq_cstr(stem, "lib") || mb_str_eq_cstr(stem, "mod")) {
        return dir;
    }
    mb_strbuf_init(&path);
    mb_strbuf_push_str(&path, dir);
    mb_strbuf_push_str(&path, stem);
    mb_strbuf_push_char(&path, '/');
    dir = mb_arena_copy_str(arena, mb_strbuf_as_str(&path));
    mb_strbuf_free(&path);
    return dir;
}

static bool load_external_mod(
    MbParser *p,
    MbSpan sp,
    MbStr mod_name,
    MbStr custom_path,
    MbItem ***out_items,
    size_t *out_count,
    const char **out_path
) {
    MbStr dirs[2];
    size_t dir_count = 0u;
    size_t i;
    bool custom = custom_path.len != 0u;
    char *loaded_path = NULL;
    char *src = NULL;
    size_t src_len = 0u;

    if (p->mod_depth >= 32u) {
        p_error(p, sp, "module nesting depth exceeded (possible cyclic mod)");
        return false;
    }

    if (custom && custom_path.ptr[0] == '/') {
        dirs[dir_count++] = mb_str_empty();
    } else if (p->inline_dir.len != 0u) {
        /* Inline modules own all relative child paths, including #[path]. */
        dirs[dir_count++] = p->inline_dir;
    } else {
        /* A relative #[path] historically tries the file directory first,
         * then the stem directory when different. */
        if (custom) {
            MbStr physical = module_file_dir(p->filename);
            if (!mb_str_eq(physical, p->mod_dir)) {
                dirs[dir_count++] = physical;
            }
        }
        dirs[dir_count++] = p->mod_dir;
    }

    for (i = 0u; i < dir_count && loaded_path == NULL; i += 1u) {
        size_t attempt;
        for (attempt = 0u; attempt < (custom ? 1u : 2u); attempt += 1u) {
            MbStrBuf path;
            mb_strbuf_init(&path);
            mb_strbuf_push_str(&path, dirs[i]);
            mb_strbuf_push_str(&path, custom ? custom_path : mod_name);
            if (!custom) {
                mb_strbuf_push_cstr(&path, attempt == 0u ? ".rs" : "/mod.rs");
            }
            if (load_file_to_arena(p->arena, path.data, &src, &src_len)) {
                loaded_path = mb_arena_strdup(p->arena, mb_strbuf_as_str(&path));
            }
            mb_strbuf_free(&path);
            if (loaded_path != NULL) {
                break;
            }
        }
    }

    if (loaded_path == NULL) {
        p_error(p, sp, custom ? "cannot locate external module file specified by #[path]"
                              : "cannot locate external module file (.rs or /mod.rs)");
        return false;
    }
    *out_path = loaded_path;

    {
        MbTokenList raw_toks;
        MbTokenList sub_toks;
        MbParser sub_p;
        memset(&raw_toks, 0, sizeof(raw_toks));
        memset(&sub_toks, 0, sizeof(sub_toks));
        if (!mb_lex_all(p->arena, loaded_path, src, src_len, &raw_toks, p->err_out)) {
            p->had_error = true;
            p->err_count += 1u;
            return false;
        }
        if (p->macro_env != NULL) {
            if (!mb_expand_macros(p->arena, loaded_path, &raw_toks, &sub_toks, p->macro_env, p->err_out)) {
                p->had_error = true;
                p->err_count += 1u;
                return false;
            }
        } else {
            sub_toks = raw_toks;
        }
        memset(&sub_p, 0, sizeof(sub_p));
        sub_p.arena = p->arena;
        sub_p.filename = loaded_path;
        sub_p.tokens = sub_toks.items;
        sub_p.token_count = sub_toks.len;
        sub_p.mod_depth = p->mod_depth + 1u;
        sub_p.mod_dir = module_child_dir(p->arena, loaded_path, custom);
        sub_p.macro_env = p->macro_env;
        sub_p.err_out = p->err_out;
        sub_p.diag = p->diag;
        if (!skip_inner_attrs(&sub_p) ||
            !parse_items_into(&sub_p, MB_TOK_EOF, out_items, out_count)) {
            p->err_count += sub_p.err_count;
            if (p->diag == NULL || !p->diag->all_errors ||
                (!mb_diag_keep_going(p->diag) && sub_p.err_count == 0u)) {
                p->had_error = true;
                return false;
            }
        }
    }
    return true;
}

static MbItem *parse_mod(MbParser *p, bool is_pub, bool skip_cfg_test, MbStr custom_path) {
    MbSpan sp = p_cur(p)->span;
    size_t errors_before = p->err_count;
    bool has_path = !skip_cfg_test && custom_path.len != 0u;
    MbStr name;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_MOD) || !p_expect_ident(p, &name, NULL)) {
        return NULL;
    }
    if (has_path &&
        (custom_path.ptr == NULL || memchr(custom_path.ptr, '\0', custom_path.len) != NULL)) {
        p_error(p, sp, "invalid module path in #[path]");
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_MOD;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;

    if (p_eat(p, MB_TOK_SEMI)) {
        if (!skip_cfg_test) {
            if (!load_external_mod(p, sp, name, custom_path, &item->mod_items,
                                   &item->mod_item_count, &item->mod_filename)) {
                return NULL;
            }
        }
        return item;
    }

    if (!p_expect(p, MB_TOK_LBRACE) || !skip_inner_attrs(p)) {
        return NULL;
    }
    {
        MbStr parent = p->inline_dir;
        MbStr component = has_path ? custom_path : name;
        MbStrBuf path;
        bool parsed;
        mb_strbuf_init(&path);
        if (!has_path || custom_path.ptr[0] != '/') {
            mb_strbuf_push_str(&path, parent.len != 0u ? parent : p->mod_dir);
        }
        mb_strbuf_push_str(&path, component);
        mb_strbuf_push_char(&path, '/');
        p->inline_dir = mb_strbuf_as_str(&path);
        parsed = parse_items_into(p, MB_TOK_RBRACE, &item->mod_items, &item->mod_item_count);
        p->inline_dir = parent;
        mb_strbuf_free(&path);
        if (!parsed && !(!p->had_error && p_at(p, MB_TOK_RBRACE) &&
                         (p->err_count == errors_before || mb_diag_keep_going(p->diag)))) {
            return NULL;
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        return NULL;
    }
    return item;
}

static bool p_is_item_start(const MbParser *p) {
    switch (p_cur(p)->kind) {
        case MB_TOK_HASH:
        case MB_TOK_KW_PUB:
        case MB_TOK_KW_FN:
        case MB_TOK_KW_STRUCT:
        case MB_TOK_KW_ENUM:
        case MB_TOK_KW_IMPL:
        case MB_TOK_KW_TRAIT:
        case MB_TOK_KW_MOD:
        case MB_TOK_KW_USE:
        case MB_TOK_KW_CONST:
        case MB_TOK_KW_STATIC:
        case MB_TOK_KW_TYPE:
        case MB_TOK_KW_UNSAFE:
        case MB_TOK_KW_EXTERN:
            return true;
        case MB_TOK_IDENT: {
            MbStr ident = p_cur(p)->text;
            MbTokKind next = p_peek(p, 1u)->kind;
            return (mb_str_eq_cstr(ident, "async") &&
                    (next == MB_TOK_KW_FN || next == MB_TOK_KW_UNSAFE)) ||
                   (mb_str_eq_cstr(ident, "auto") && next == MB_TOK_KW_TRAIT) ||
                   (mb_str_eq_cstr(ident, "union") && next == MB_TOK_IDENT);
        }
        default:
            return false;
    }
}

static void p_sync_to_next_item(MbParser *p, MbTokKind end_tok, size_t start_pos) {
    size_t brace_depth = 0u;
    size_t k;
    p->pending_gt = 0u;
    p->pending_lt = 0u;
    for (k = start_pos; k < p->pos; k += 1u) {
        if (p->tokens[k].kind == MB_TOK_LBRACE) {
            brace_depth += 1u;
        } else if (p->tokens[k].kind == MB_TOK_RBRACE && brace_depth > 0u) {
            brace_depth -= 1u;
        }
    }
    while (!p_at(p, MB_TOK_EOF)) {
        if (brace_depth == 0u) {
            if (p_at(p, end_tok) || (p->pos > start_pos && p_is_item_start(p))) {
                break;
            }
            if (p_eat(p, MB_TOK_SEMI)) {
                break;
            }
        }
        if (p_eat(p, MB_TOK_LBRACE)) {
            brace_depth += 1u;
            continue;
        }
        if (p_at(p, MB_TOK_RBRACE)) {
            if (brace_depth > 0u) {
                brace_depth -= 1u;
                (void)p_advance(p);
                if (brace_depth == 0u) {
                    break;
                }
                continue;
            }
            if (end_tok != MB_TOK_RBRACE) {
                (void)p_advance(p);
            }
            break;
        }
        (void)p_advance(p);
    }
    if (p->pos == start_pos && !p_at(p, end_tok) && !p_at(p, MB_TOK_EOF)) {
        (void)p_advance(p);
    }
}

static bool parse_items_into(MbParser *p, MbTokKind end_tok, MbItem ***out_items, size_t *out_count) {
    MbVec items;
    vec_init(&items, sizeof(MbItem *));

    while (!p_at(p, end_tok) && !p_at(p, MB_TOK_EOF)) {
        size_t start_pos = p->pos;
        size_t start_item_count = items.len;
        bool skip_cfg_test = false;
        bool is_pub = false;
        bool is_const_fn = false;
        bool is_default = false;
        bool is_unsafe = false;
        bool is_comptime = false;
        bool derives_default = false;
        bool derives_copy = false;
        bool derives_clone = false;
        bool derives_debug = false;
        bool derives_ord = false;
        MbItemAttrs attrs = {0};
        MbStr path_attr = mb_str_empty();
        MbItem *it = NULL;

        if (!parse_outer_attrs_ex(p, &skip_cfg_test, &path_attr, &is_comptime, &derives_default,
                                  &derives_copy, &derives_clone, &derives_debug, &derives_ord, &attrs)) {
            goto item_failed;
        }
        if (p_eat(p, MB_TOK_SEMI)) {
            continue;
        }
        if (p_at(p, end_tok) || p_at(p, MB_TOK_EOF)) {
            break;
        }
        if (!parse_vis(p, &is_pub)) {
            goto item_failed;
        }

        if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "default") &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_IMPL || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) {
            (void)p_advance(p);
            is_default = true;
        }

        if (p_at(p, MB_TOK_KW_CONST) &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_FN ||
             (p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE && p_peek(p, 2u)->kind == MB_TOK_KW_FN))) {
            (void)p_advance(p);
            is_const_fn = true;
        }
        if (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "async") &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_FN || p_peek(p, 1u)->kind == MB_TOK_KW_UNSAFE)) {
            (void)p_advance(p);
        }
        if (p_at(p, MB_TOK_KW_UNSAFE) &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_FN ||
             p_peek(p, 1u)->kind == MB_TOK_KW_IMPL ||
             p_peek(p, 1u)->kind == MB_TOK_KW_TRAIT ||
             p_peek(p, 1u)->kind == MB_TOK_KW_EXTERN ||
             (p_peek(p, 1u)->kind == MB_TOK_IDENT &&
              mb_str_eq_cstr(p_peek(p, 1u)->text, "auto") &&
              p_peek(p, 2u)->kind == MB_TOK_KW_TRAIT))) {
            (void)p_advance(p);
            is_unsafe = true;
        }

        if (p_at(p, MB_TOK_KW_EXTERN)) {
            /* `extern crate foo [as bar];`, `extern ["ABI"] fn ...`, or `[unsafe] extern ["ABI"] { ... }` */
            (void)p_advance(p);
            if (p_eat(p, MB_TOK_KW_CRATE)) {
                MbStr cname;
                if (!p_expect_ident(p, &cname, NULL)) {
                    goto item_failed;
                }
                if (p_eat(p, MB_TOK_KW_AS)) {
                    if (!p_expect_ident(p, &cname, NULL)) {
                        goto item_failed;
                    }
                }
                if (!p_expect(p, MB_TOK_SEMI)) {
                    goto item_failed;
                }
                continue;
            }
            (void)p_eat(p, MB_TOK_STRING);
            if (p_at(p, MB_TOK_LBRACE)) {
                /* Parse foreign `extern "C" { fn ...; }` declarations cleanly */
                (void)p_advance(p);
                while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
                    bool f_skip = false;
                    bool f_pub = false;
                    if (!parse_outer_attrs_ex(p, &f_skip, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL)) {
                        goto item_failed;
                    }
                    if (!parse_vis(p, &f_pub)) {
                        goto item_failed;
                    }
                    if (p_at(p, MB_TOK_KW_UNSAFE) ||
                        (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "safe"))) {
                        (void)p_advance(p);
                    }
                    if (p_at(p, MB_TOK_KW_FN)) {
                        MbItem *efn = parse_fn(p, f_pub, false, true, false, true);
                        if (efn == NULL) {
                            goto item_failed;
                        }
                        efn->is_extern_c = true;
                        if (!skip_cfg_test && !f_skip && !vec_push(&items, &efn)) {
                            vec_free(&items);
                            p_error(p, efn->span, "out of memory");
                            return false;
                        }
                        continue;
                    }
                    /* Skip non-fn items inside extern block (e.g. `static`, `type`) */
                    while (!p_at(p, MB_TOK_SEMI) && !p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
                        (void)p_advance(p);
                    }
                    (void)p_eat(p, MB_TOK_SEMI);
                }
                if (!p_expect(p, MB_TOK_RBRACE)) {
                    goto item_failed;
                }
                continue;
            }
            if (p_at(p, MB_TOK_KW_FN)) {
                it = parse_fn(p, is_pub, is_const_fn, is_unsafe, false, false);
                if (it == NULL) {
                    goto item_failed;
                }
                if (is_comptime) { erase_comptime_body(p, it); }
                if (!skip_cfg_test && !vec_push(&items, &it)) {
                    vec_free(&items);
                    p_error(p, it->span, "out of memory");
                    return false;
                }
                continue;
            }
            p_error_expected(p, "'crate', 'fn', or '{' after 'extern'");
            goto item_failed;
        }

        if (p_at(p, MB_TOK_KW_STRUCT) ||
            (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "union") &&
             p_peek(p, 1u)->kind == MB_TOK_IDENT)) {
            it = parse_struct(p, is_pub);
        } else if (p_at(p, MB_TOK_KW_ENUM)) {
            it = parse_enum(p, is_pub);
        } else if (p_at(p, MB_TOK_KW_CONST)) {
            it = parse_const_or_static(p, is_pub, false);
        } else if (p_at(p, MB_TOK_KW_STATIC)) {
            it = parse_const_or_static(p, is_pub, true);
        } else if (p_at(p, MB_TOK_KW_TYPE)) {
            it = parse_type_alias(p, is_pub);
        } else if (p_at(p, MB_TOK_KW_FN)) {
            it = parse_fn(p, is_pub, is_const_fn, is_unsafe, false, false);
        } else if (p_at(p, MB_TOK_KW_TRAIT) ||
                   (p_at(p, MB_TOK_IDENT) && mb_str_eq_cstr(p_cur(p)->text, "auto") &&
                    p_peek(p, 1u)->kind == MB_TOK_KW_TRAIT)) {
            if (p_at(p, MB_TOK_IDENT)) {
                (void)p_advance(p); /* `auto` */
            }
            it = parse_trait(p, is_pub);
        } else if (p_at(p, MB_TOK_KW_IMPL)) {
            if (is_pub) {
                p_error(p, p_cur(p)->span, "'pub' is not allowed before 'impl'");
                (void)p_advance(p);
                goto item_failed;
            }
            it = parse_impl(p, is_unsafe);
            if (it != NULL) { it->is_default = is_default; }
        } else if (p_at(p, MB_TOK_KW_MOD)) {
            it = parse_mod(p, is_pub, skip_cfg_test, path_attr);
        } else if (p_at(p, MB_TOK_KW_USE)) {
            it = parse_use(p, is_pub);
        } else {
            p_error_expected(p, "top-level item ('fn', 'struct', 'enum', 'trait', 'impl', 'mod', 'use', 'const', 'static', 'type')");
            goto item_failed;
        }

        if (it == NULL) {
            goto item_failed;
        }
        if (skip_cfg_test) {
            continue;
        }
        apply_item_attrs(it, &attrs);
        it->derives_default = derives_default && it->kind == MB_ITEM_STRUCT;
        if (it->kind == MB_ITEM_STRUCT || it->kind == MB_ITEM_ENUM) {
            it->derives_copy = derives_copy;
            it->derives_clone = derives_clone;
            it->derives_debug = derives_debug;
            it->derives_ord = derives_ord;
            if (derives_debug) { it->debug_name = it->name; }
        }
        if (is_comptime) { erase_comptime_body(p, it); }
        if (!vec_push(&items, &it)) {
            vec_free(&items);
            p_error(p, it->span, "out of memory");
            return false;
        }
        continue;

item_failed:
        items.len = start_item_count;
        if (mb_diag_keep_going(p->diag)) {
            p_sync_to_next_item(p, end_tok, start_pos);
            p->had_error = false;
            continue;
        }
        if (p->diag != NULL && p->diag->all_errors) {
            *out_items = (MbItem **)vec_freeze(p->arena, &items, 8u, out_count);
            return false;
        }
        vec_free(&items);
        return false;
    }

    *out_items = (MbItem **)vec_freeze(p->arena, &items, 8u, out_count);
    return !p->had_error && p->err_count == 0u;
}

bool mb_parse_module(
    MbArena *arena,
    const char *filename,
    const MbTokenList *tokens,
    MbMacroEnv *macro_env,
    MbModule *out_mod,
    FILE *err_out
) {
    MbParser p;

    if (arena == NULL || tokens == NULL || out_mod == NULL ||
        tokens->items == NULL || tokens->len == 0u ||
        tokens->items[tokens->len - 1u].kind != MB_TOK_EOF) {
        return false;
    }

    memset(&p, 0, sizeof(p));
    p.arena = arena;
    p.filename = filename;
    p.mod_dir = module_file_dir(filename);
    p.tokens = tokens->items;
    p.token_count = tokens->len;
    p.macro_env = macro_env;
    p.err_out = err_out;
    p.diag = mb_diag_active();

    if (!skip_inner_attrs(&p)) {
        return false;
    }
    out_mod->filename = filename;
    return parse_items_into(&p, MB_TOK_EOF, &out_mod->items, &out_mod->item_count);
}
