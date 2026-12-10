#include "parser.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbParser {
    MbArena *arena;
    const char *filename;
    const MbToken *tokens;
    size_t token_count;
    size_t pos;
    FILE *err_out;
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
    return p_cur(p)->kind == kind;
}

static bool p_eat(MbParser *p, MbTokKind kind) {
    if (p_at(p, kind)) {
        (void)p_advance(p);
        return true;
    }
    return false;
}

static void p_error(MbParser *p, MbSpan span, const char *msg) {
    if (p->had_error) {
        return;
    }
    p->had_error = true;
    if (p->err_out != NULL) {
        (void)fprintf(p->err_out, "%s:%lu:%lu: parse error: %s\n",
                      p->filename != NULL ? p->filename : "<input>",
                      (unsigned long)span.line,
                      (unsigned long)span.col,
                      msg);
    }
}

static void p_error_expected(MbParser *p, const char *expected) {
    const MbToken *tok = p_cur(p);
    if (p->had_error) {
        return;
    }
    p->had_error = true;
    if (p->err_out != NULL) {
        (void)fprintf(p->err_out, "%s:%lu:%lu: parse error: expected %s, found %s\n",
                      p->filename != NULL ? p->filename : "<input>",
                      (unsigned long)tok->span.line,
                      (unsigned long)tok->span.col,
                      expected,
                      mb_tok_kind_name(tok->kind));
    }
}

static bool p_expect(MbParser *p, MbTokKind kind) {
    if (p_at(p, kind)) {
        (void)p_advance(p);
        return true;
    }
    p_error_expected(p, mb_tok_kind_name(kind));
    return false;
}

static bool p_expect_ident(MbParser *p, MbStr *out_name, MbSpan *out_span) {
    const MbToken *tok = p_cur(p);
    if (tok->kind != MB_TOK_IDENT) {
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

static MbPrimKind parse_prim_name(MbStr s) {
    if (mb_str_eq_cstr(s, "bool")) { return MB_PRIM_BOOL; }
    if (mb_str_eq_cstr(s, "u8")) { return MB_PRIM_U8; }
    if (mb_str_eq_cstr(s, "u16")) { return MB_PRIM_U16; }
    if (mb_str_eq_cstr(s, "u32")) { return MB_PRIM_U32; }
    if (mb_str_eq_cstr(s, "u64")) { return MB_PRIM_U64; }
    if (mb_str_eq_cstr(s, "usize")) { return MB_PRIM_USIZE; }
    if (mb_str_eq_cstr(s, "i8")) { return MB_PRIM_I8; }
    if (mb_str_eq_cstr(s, "i16")) { return MB_PRIM_I16; }
    if (mb_str_eq_cstr(s, "i32")) { return MB_PRIM_I32; }
    if (mb_str_eq_cstr(s, "i64")) { return MB_PRIM_I64; }
    if (mb_str_eq_cstr(s, "isize")) { return MB_PRIM_ISIZE; }
    if (mb_str_eq_cstr(s, "str")) { return MB_PRIM_STR; }
    return MB_PRIM_NONE;
}

static MbType *alloc_type(MbParser *p, MbTypeKind kind, MbSpan span) {
    MbType *ty = (MbType *)mb_arena_alloc(p->arena, sizeof(MbType), 8u);
    ty->kind = kind;
    ty->span = span;
    ty->resolved_sym_idx = -1;
    return ty;
}

static MbExpr *alloc_expr(MbParser *p, MbExprKind kind, MbSpan span) {
    MbExpr *e = (MbExpr *)mb_arena_alloc(p->arena, sizeof(MbExpr), 8u);
    e->kind = kind;
    e->span = span;
    e->resolved_fn_idx = -1;
    e->resolved_struct_idx = -1;
    e->resolved_enum_idx = -1;
    e->resolved_variant_idx = -1;
    return e;
}

static MbType *parse_type(MbParser *p);
static MbExpr *parse_expr(MbParser *p, int min_prec, bool allow_struct_lit);
static MbExpr *parse_block(MbParser *p);

static MbType *parse_type(MbParser *p) {
    const MbToken *tok = p_cur(p);

    if (tok->kind == MB_TOK_LPAREN) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        if (!p_expect(p, MB_TOK_RPAREN)) {
            return NULL;
        }
        {
            MbType *ty = alloc_type(p, MB_TY_PRIM, sp);
            ty->prim = MB_PRIM_UNIT;
            return ty;
        }
    }

    if (tok->kind == MB_TOK_AMP) {
        MbSpan sp = tok->span;
        bool is_mut = false;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_KW_MUT)) {
            is_mut = true;
        }
        if (p_at(p, MB_TOK_LBRACKET)) {
            MbType *elem;
            MbType *ty;
            (void)p_advance(p);
            elem = parse_type(p);
            if (elem == NULL || !p_expect(p, MB_TOK_RBRACKET)) {
                return NULL;
            }
            ty = alloc_type(p, MB_TY_SLICE, sp);
            ty->is_mut = is_mut;
            ty->inner = elem;
            return ty;
        }
        {
            MbType *inner = parse_type(p);
            MbType *ty;
            if (inner == NULL) {
                return NULL;
            }
            ty = alloc_type(p, MB_TY_REF, sp);
            ty->is_mut = is_mut;
            ty->inner = inner;
            return ty;
        }
    }

    if (tok->kind == MB_TOK_LBRACKET) {
        MbSpan sp = tok->span;
        MbType *elem;
        MbType *ty;
        (void)p_advance(p);
        elem = parse_type(p);
        if (elem == NULL || !p_expect(p, MB_TOK_SEMI)) {
            return NULL;
        }
        ty = alloc_type(p, MB_TY_ARRAY, sp);
        ty->inner = elem;
        if (p_at(p, MB_TOK_INT)) {
            ty->array_len = p_cur(p)->int_val;
            (void)p_advance(p);
        } else if (p_at(p, MB_TOK_IDENT)) {
            ty->array_len_const = p_cur(p)->text;
            (void)p_advance(p);
        } else {
            p_error_expected(p, "array length literal or const identifier");
            return NULL;
        }
        if (!p_expect(p, MB_TOK_RBRACKET)) {
            return NULL;
        }
        return ty;
    }

    if (tok->kind == MB_TOK_KW_SELF_UPPER) {
        MbType *ty = alloc_type(p, MB_TY_NAMED, tok->span);
        ty->name = tok->text;
        (void)p_advance(p);
        return ty;
    }

    if (tok->kind == MB_TOK_IDENT) {
        MbPrimKind prim = parse_prim_name(tok->text);
        MbType *ty;
        (void)p_advance(p);
        if (prim != MB_PRIM_NONE) {
            ty = alloc_type(p, MB_TY_PRIM, tok->span);
            ty->prim = prim;
            return ty;
        }
        ty = alloc_type(p, MB_TY_NAMED, tok->span);
        ty->name = tok->text;
        return ty;
    }

    p_error_expected(p, "type");
    return NULL;
}

static MbPat *parse_pattern(MbParser *p) {
    const MbToken *tok = p_cur(p);
    MbPat *pat = (MbPat *)mb_arena_alloc(p->arena, sizeof(MbPat), 8u);
    pat->span = tok->span;
    pat->resolved_enum_idx = -1;
    pat->resolved_variant_idx = -1;

    if (tok->kind == MB_TOK_MINUS) {
        (void)p_advance(p);
        if (!p_at(p, MB_TOK_INT)) {
            p_error_expected(p, "integer literal after '-' in pattern");
            return NULL;
        }
        pat->kind = MB_PAT_INT;
        pat->is_neg = true;
        pat->int_val = p_cur(p)->int_val;
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_INT) {
        pat->kind = MB_PAT_INT;
        pat->int_val = tok->int_val;
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_KW_TRUE || tok->kind == MB_TOK_KW_FALSE) {
        pat->kind = MB_PAT_BOOL;
        pat->bool_val = (tok->kind == MB_TOK_KW_TRUE);
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_CHAR) {
        pat->kind = MB_PAT_CHAR;
        pat->char_val = (uint8_t)(tok->int_val & 0xFFu);
        (void)p_advance(p);
        return pat;
    }

    if (tok->kind == MB_TOK_IDENT || tok->kind == MB_TOK_KW_SELF_UPPER) {
        MbStr first = tok->text;
        (void)p_advance(p);

        if (mb_str_eq_cstr(first, "_")) {
            pat->kind = MB_PAT_WILDCARD;
            return pat;
        }

        if (p_eat(p, MB_TOK_COLONCOLON)) {
            MbStr variant;
            if (!p_expect_ident(p, &variant, NULL)) {
                return NULL;
            }
            pat->kind = MB_PAT_VARIANT;
            pat->enum_name = first;
            pat->variant_name = variant;
            pat->var_kind = MB_VAR_UNIT;

            if (p_eat(p, MB_TOK_LPAREN)) {
                MbVec binds;
                vec_init(&binds, sizeof(MbStr));
                pat->var_kind = MB_VAR_TUPLE;
                while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                    MbStr bname;
                    if (!p_expect_ident(p, &bname, NULL)) {
                        vec_free(&binds);
                        return NULL;
                    }
                    if (!vec_push(&binds, &bname)) {
                        vec_free(&binds);
                        p_error(p, pat->span, "out of memory");
                        return NULL;
                    }
                    if (!p_eat(p, MB_TOK_COMMA)) {
                        break;
                    }
                }
                if (!p_expect(p, MB_TOK_RPAREN)) {
                    vec_free(&binds);
                    return NULL;
                }
                pat->tuple_binds = (MbStr *)vec_freeze(p->arena, &binds, 8u, &pat->tuple_bind_count);
            } else if (p_eat(p, MB_TOK_LBRACE)) {
                MbVec fpats;
                vec_init(&fpats, sizeof(MbFieldPat));
                pat->var_kind = MB_VAR_STRUCT;
                while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
                    MbFieldPat fp;
                    memset(&fp, 0, sizeof(fp));
                    if (!p_expect_ident(p, &fp.field_name, &fp.span)) {
                        vec_free(&fpats);
                        return NULL;
                    }
                    if (p_eat(p, MB_TOK_COLON)) {
                        if (!p_expect_ident(p, &fp.bind_name, NULL)) {
                            vec_free(&fpats);
                            return NULL;
                        }
                    } else {
                        fp.bind_name = fp.field_name;
                    }
                    if (!vec_push(&fpats, &fp)) {
                        vec_free(&fpats);
                        p_error(p, fp.span, "out of memory");
                        return NULL;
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

        pat->kind = MB_PAT_IDENT;
        pat->name = first;
        return pat;
    }

    p_error_expected(p, "pattern");
    return NULL;
}

static bool expr_ends_with_block(const MbExpr *e) {
    if (e == NULL) {
        return false;
    }
    return e->kind == MB_EXPR_BLOCK ||
           e->kind == MB_EXPR_IF ||
           e->kind == MB_EXPR_WHILE ||
           e->kind == MB_EXPR_LOOP ||
           e->kind == MB_EXPR_MATCH;
}

static MbExpr *parse_struct_lit_body(MbParser *p, MbSpan sp, MbStr base, MbStr variant) {
    MbVec fields;
    MbExpr *e;
    if (!p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }
    vec_init(&fields, sizeof(MbFieldInit));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbFieldInit fi;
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
            /* Field init shorthand: `Foo { x, y }` */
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
    e->path_base = base;
    e->path_member = variant;
    e->fields = (MbFieldInit *)vec_freeze(p->arena, &fields, 8u, &e->field_count);
    return e;
}

static MbExpr *parse_if_expr(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbExpr *cond;
    MbExpr *then_b;
    MbExpr *else_b = NULL;
    MbExpr *e;

    if (!p_expect(p, MB_TOK_KW_IF)) {
        return NULL;
    }
    cond = parse_expr(p, 1, false);
    if (cond == NULL) {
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
    e = alloc_expr(p, MB_EXPR_IF, sp);
    e->cond = cond;
    e->then_branch = then_b;
    e->else_branch = else_b;
    return e;
}

static MbExpr *parse_match_expr(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbExpr *scrut;
    MbVec arms;
    MbExpr *e;

    if (!p_expect(p, MB_TOK_KW_MATCH)) {
        return NULL;
    }
    scrut = parse_expr(p, 1, false);
    if (scrut == NULL || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }
    vec_init(&arms, sizeof(MbMatchArm));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbMatchArm arm;
        memset(&arm, 0, sizeof(arm));
        arm.span = p_cur(p)->span;
        arm.pat = parse_pattern(p);
        if (arm.pat == NULL || !p_expect(p, MB_TOK_FATARROW)) {
            vec_free(&arms);
            return NULL;
        }
        arm.body = parse_expr(p, 1, true);
        if (arm.body == NULL) {
            vec_free(&arms);
            return NULL;
        }
        if (!vec_push(&arms, &arm)) {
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

static MbExpr *parse_primary(MbParser *p, bool allow_struct_lit) {
    const MbToken *tok = p_cur(p);

    if (tok->kind == MB_TOK_INT) {
        MbExpr *e = alloc_expr(p, MB_EXPR_INT, tok->span);
        e->int_val = tok->int_val;
        if (tok->int_suffix.len > 0u) {
            e->int_suffix = parse_prim_name(tok->int_suffix);
            if (e->int_suffix == MB_PRIM_NONE || e->int_suffix == MB_PRIM_BOOL ||
                e->int_suffix == MB_PRIM_STR) {
                p_error(p, tok->span, "invalid integer literal suffix");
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
        e->char_val = (uint8_t)(tok->int_val & 0xFFu);
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_STRING) {
        MbExpr *e = alloc_expr(p, MB_EXPR_STR, tok->span);
        e->str_val = tok->str_val;
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_KW_SELF_LOWER) {
        MbExpr *e = alloc_expr(p, MB_EXPR_IDENT, tok->span);
        e->name = tok->text;
        (void)p_advance(p);
        return e;
    }

    if (tok->kind == MB_TOK_LPAREN) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_RPAREN)) {
            return alloc_expr(p, MB_EXPR_UNIT, sp);
        }
        {
            MbExpr *inner = parse_expr(p, 1, true);
            if (inner == NULL || !p_expect(p, MB_TOK_RPAREN)) {
                return NULL;
            }
            return inner;
        }
    }

    if (tok->kind == MB_TOK_LBRACKET) {
        MbSpan sp = tok->span;
        MbVec elems;
        MbExpr *e;
        (void)p_advance(p);
        if (p_eat(p, MB_TOK_RBRACKET)) {
            p_error(p, sp, "empty array literal is not allowed in ISO C99 Stage-0");
            return NULL;
        }
        {
            MbExpr *first = parse_expr(p, 1, true);
            if (first == NULL) {
                return NULL;
            }
            if (p_eat(p, MB_TOK_SEMI)) {
                uint64_t count;
                if (!p_at(p, MB_TOK_INT)) {
                    p_error_expected(p, "integer repeat count in array literal");
                    return NULL;
                }
                count = p_cur(p)->int_val;
                if (count == 0u) {
                    p_error(p, p_cur(p)->span, "zero-length array literal is not allowed in ISO C99");
                    return NULL;
                }
                (void)p_advance(p);
                if (!p_expect(p, MB_TOK_RBRACKET)) {
                    return NULL;
                }
                e = alloc_expr(p, MB_EXPR_ARRAY_LIT, sp);
                e->is_array_repeat = true;
                e->lhs = first;
                e->repeat_count = count;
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
        MbExpr *cond;
        MbExpr *body;
        MbExpr *e;
        (void)p_advance(p);
        cond = parse_expr(p, 1, false);
        if (cond == NULL) {
            return NULL;
        }
        body = parse_block(p);
        if (body == NULL) {
            return NULL;
        }
        e = alloc_expr(p, MB_EXPR_WHILE, sp);
        e->cond = cond;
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
        return parse_match_expr(p);
    }

    if (tok->kind == MB_TOK_KW_BREAK) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        return alloc_expr(p, MB_EXPR_BREAK, sp);
    }

    if (tok->kind == MB_TOK_KW_CONTINUE) {
        MbSpan sp = tok->span;
        (void)p_advance(p);
        return alloc_expr(p, MB_EXPR_CONTINUE, sp);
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

    if (tok->kind == MB_TOK_IDENT || tok->kind == MB_TOK_KW_SELF_UPPER) {
        MbSpan sp = tok->span;
        MbStr ident = tok->text;
        (void)p_advance(p);

        /* Built-in println!(...) / print!(...) */
        if (p_at(p, MB_TOK_BANG) &&
            (mb_str_eq_cstr(ident, "println") || mb_str_eq_cstr(ident, "print"))) {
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
                e->print_newline = mb_str_eq_cstr(ident, "println");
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
            e->print_newline = mb_str_eq_cstr(ident, "println");
            e->print_fmt = fmt;
            e->args = (MbExpr **)vec_freeze(p->arena, &args, 8u, &e->arg_count);
            return e;
        }

        /* Path: Base::Member or Base::Member { ... } */
        if (p_eat(p, MB_TOK_COLONCOLON)) {
            MbStr member;
            if (!p_expect_ident(p, &member, NULL)) {
                return NULL;
            }
            if (allow_struct_lit && p_at(p, MB_TOK_LBRACE)) {
                return parse_struct_lit_body(p, sp, ident, member);
            }
            {
                MbExpr *e = alloc_expr(p, MB_EXPR_PATH, sp);
                e->path_base = ident;
                e->path_member = member;
                return e;
            }
        }

        /* Struct literal: Name { field: val, ... } */
        if (allow_struct_lit && p_at(p, MB_TOK_LBRACE)) {
            return parse_struct_lit_body(p, sp, ident, mb_str_empty());
        }

        {
            MbExpr *e = alloc_expr(p, MB_EXPR_IDENT, sp);
            e->name = ident;
            return e;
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
        MbExpr *arg = parse_expr(p, 1, true);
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

static MbExpr *parse_postfix(MbParser *p, bool allow_struct_lit) {
    MbExpr *expr = parse_primary(p, allow_struct_lit);
    if (expr == NULL) {
        return NULL;
    }

    for (;;) {
        if (p_at(p, MB_TOK_LPAREN)) {
            MbSpan sp = p_cur(p)->span;
            MbExpr *call = alloc_expr(p, MB_EXPR_CALL, sp);
            call->callee = expr;
            if (!parse_arg_list(p, &call->args, &call->arg_count)) {
                return NULL;
            }
            expr = call;
            continue;
        }
        if (p_eat(p, MB_TOK_DOT)) {
            MbStr member;
            MbSpan mspan;
            if (!p_expect_ident(p, &member, &mspan)) {
                return NULL;
            }
            if (p_at(p, MB_TOK_LPAREN)) {
                MbExpr *mc = alloc_expr(p, MB_EXPR_METHOD_CALL, mspan);
                mc->lhs = expr;
                mc->name = member;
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
            continue;
        }
        if (p_at(p, MB_TOK_LBRACKET)) {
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
        break;
    }
    return expr;
}

static MbExpr *parse_unary(MbParser *p, bool allow_struct_lit) {
    const MbToken *tok = p_cur(p);
    if (tok->kind == MB_TOK_MINUS || tok->kind == MB_TOK_BANG ||
        tok->kind == MB_TOK_STAR || tok->kind == MB_TOK_AMP) {
        MbSpan sp = tok->span;
        MbUnOp op;
        MbExpr *operand;
        MbExpr *e;
        (void)p_advance(p);
        if (tok->kind == MB_TOK_MINUS) {
            op = MB_UN_NEG;
        } else if (tok->kind == MB_TOK_BANG) {
            op = MB_UN_NOT;
        } else if (tok->kind == MB_TOK_STAR) {
            op = MB_UN_DEREF;
        } else {
            op = p_eat(p, MB_TOK_KW_MUT) ? MB_UN_REF_MUT : MB_UN_REF;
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

        case MB_TOK_OROR: *out_op = MB_BIN_OR; return 2;
        case MB_TOK_ANDAND: *out_op = MB_BIN_AND; return 3;

        case MB_TOK_EQEQ: *out_op = MB_BIN_EQ; return 4;
        case MB_TOK_NE: *out_op = MB_BIN_NE; return 4;
        case MB_TOK_LT: *out_op = MB_BIN_LT; return 4;
        case MB_TOK_LE: *out_op = MB_BIN_LE; return 4;
        case MB_TOK_GT: *out_op = MB_BIN_GT; return 4;
        case MB_TOK_GE: *out_op = MB_BIN_GE; return 4;

        case MB_TOK_PIPE: *out_op = MB_BIN_BIT_OR; return 5;
        case MB_TOK_CARET: *out_op = MB_BIN_BIT_XOR; return 6;
        case MB_TOK_AMP: *out_op = MB_BIN_BIT_AND; return 7;
        case MB_TOK_SHL: *out_op = MB_BIN_SHL; return 8;
        case MB_TOK_SHR: *out_op = MB_BIN_SHR; return 8;

        case MB_TOK_PLUS: *out_op = MB_BIN_ADD; return 9;
        case MB_TOK_MINUS: *out_op = MB_BIN_SUB; return 9;

        case MB_TOK_STAR: *out_op = MB_BIN_MUL; return 10;
        case MB_TOK_SLASH: *out_op = MB_BIN_DIV; return 10;
        case MB_TOK_PERCENT: *out_op = MB_BIN_REM; return 10;
        default: return 0;
    }
}

static MbExpr *parse_expr(MbParser *p, int min_prec, bool allow_struct_lit) {
    MbExpr *lhs = parse_unary(p, allow_struct_lit);
    if (lhs == NULL) {
        return NULL;
    }

    for (;;) {
        if (p_at(p, MB_TOK_KW_AS) && 11 >= min_prec) {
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
        if (p_eat(p, MB_TOK_SEMI)) {
            continue;
        }
        if (p_at(p, MB_TOK_KW_LET)) {
            MbStmt *st = (MbStmt *)mb_arena_alloc(p->arena, sizeof(MbStmt), 8u);
            st->kind = MB_STMT_LET;
            st->span = p_cur(p)->span;
            (void)p_advance(p);
            st->is_mut = p_eat(p, MB_TOK_KW_MUT);
            if (!p_expect_ident(p, &st->name, NULL)) {
                vec_free(&stmts);
                return NULL;
            }
            if (p_eat(p, MB_TOK_COLON)) {
                st->ty = parse_type(p);
                if (st->ty == NULL) {
                    vec_free(&stmts);
                    return NULL;
                }
            }
            if (!p_expect(p, MB_TOK_EQ)) {
                vec_free(&stmts);
                return NULL;
            }
            st->init = parse_expr(p, 1, true);
            if (st->init == NULL || !p_expect(p, MB_TOK_SEMI)) {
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

        {
            MbExpr *e = parse_expr(p, 1, true);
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
    MbVec fields;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_STRUCT)) {
        return NULL;
    }
    if (!p_expect_ident(p, &name, NULL) || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&fields, sizeof(MbFieldDecl));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbFieldDecl fd;
        memset(&fd, 0, sizeof(fd));
        (void)p_eat(p, MB_TOK_KW_PUB);
        if (!p_expect_ident(p, &fd.name, &fd.span) || !p_expect(p, MB_TOK_COLON)) {
            vec_free(&fields);
            return NULL;
        }
        fd.ty = parse_type(p);
        if (fd.ty == NULL) {
            vec_free(&fields);
            return NULL;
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

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_STRUCT;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->fields = (MbFieldDecl *)vec_freeze(p->arena, &fields, 8u, &item->field_count);
    return item;
}

static MbItem *parse_enum(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbVec variants;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_ENUM)) {
        return NULL;
    }
    if (!p_expect_ident(p, &name, NULL) || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&variants, sizeof(MbVariantDecl));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        MbVariantDecl vd;
        memset(&vd, 0, sizeof(vd));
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
                MbType *ty = parse_type(p);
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
    item->variants = (MbVariantDecl *)vec_freeze(p->arena, &variants, 8u, &item->variant_count);
    return item;
}

static MbItem *parse_const(MbParser *p, bool is_pub) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbType *ty;
    MbExpr *val;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_CONST)) {
        return NULL;
    }
    if (!p_expect_ident(p, &name, NULL) || !p_expect(p, MB_TOK_COLON)) {
        return NULL;
    }
    ty = parse_type(p);
    if (ty == NULL || !p_expect(p, MB_TOK_EQ)) {
        return NULL;
    }
    val = parse_expr(p, 1, true);
    if (val == NULL || !p_expect(p, MB_TOK_SEMI)) {
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_CONST;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->const_ty = ty;
    item->const_val = val;
    return item;
}

static MbItem *parse_fn(MbParser *p, bool is_pub, MbStr impl_type) {
    MbSpan sp = p_cur(p)->span;
    MbStr name;
    MbSelfKind self_kind = MB_SELF_NONE;
    MbVec params;
    MbVec usings;
    MbType *ret_ty = NULL;
    MbExpr *body;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_FN)) {
        return NULL;
    }
    if (!p_expect_ident(p, &name, NULL) || !p_expect(p, MB_TOK_LPAREN)) {
        return NULL;
    }

    vec_init(&params, sizeof(MbParam));
    vec_init(&usings, sizeof(MbUsingParam));

    /* Optional self receiver inside impl block */
    if (impl_type.len > 0u) {
        if (p_at(p, MB_TOK_AMP) &&
            (p_peek(p, 1u)->kind == MB_TOK_KW_SELF_LOWER ||
             (p_peek(p, 1u)->kind == MB_TOK_KW_MUT &&
              p_peek(p, 2u)->kind == MB_TOK_KW_SELF_LOWER))) {
            (void)p_advance(p); /* '&' */
            if (p_eat(p, MB_TOK_KW_MUT)) {
                self_kind = MB_SELF_REF_MUT;
            } else {
                self_kind = MB_SELF_REF;
            }
            (void)p_advance(p); /* 'self' */
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
        } else if (p_at(p, MB_TOK_KW_SELF_LOWER)) {
            (void)p_advance(p);
            self_kind = MB_SELF_VAL;
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
        } else if (p_at(p, MB_TOK_KW_MUT) && p_peek(p, 1u)->kind == MB_TOK_KW_SELF_LOWER) {
            (void)p_advance(p);
            (void)p_advance(p);
            self_kind = MB_SELF_VAL;
            if (!p_at(p, MB_TOK_RPAREN) && !p_expect(p, MB_TOK_COMMA)) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
        }
    }

    while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
        MbParam prm;
        memset(&prm, 0, sizeof(prm));
        prm.is_mut = p_eat(p, MB_TOK_KW_MUT);
        if (!p_expect_ident(p, &prm.name, &prm.span) || !p_expect(p, MB_TOK_COLON)) {
            vec_free(&params);
            vec_free(&usings);
            return NULL;
        }
        prm.ty = parse_type(p);
        if (prm.ty == NULL) {
            vec_free(&params);
            vec_free(&usings);
            return NULL;
        }
        if (!vec_push(&params, &prm)) {
            vec_free(&params);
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
        vec_free(&usings);
        return NULL;
    }

    if (p_eat(p, MB_TOK_ARROW)) {
        ret_ty = parse_type(p);
        if (ret_ty == NULL) {
            vec_free(&params);
            vec_free(&usings);
            return NULL;
        }
    }

    /* Optional `using (cap: &mut Ty, ...)` or `using cap: &mut Ty` clause */
    if (p_eat(p, MB_TOK_KW_USING)) {
        if (p_eat(p, MB_TOK_LPAREN)) {
            while (!p_at(p, MB_TOK_RPAREN) && !p_at(p, MB_TOK_EOF)) {
                MbUsingParam up;
                memset(&up, 0, sizeof(up));
                if (!p_expect_ident(p, &up.name, &up.span) || !p_expect(p, MB_TOK_COLON)) {
                    vec_free(&params);
                    vec_free(&usings);
                    return NULL;
                }
                up.ty = parse_type(p);
                if (up.ty == NULL) {
                    vec_free(&params);
                    vec_free(&usings);
                    return NULL;
                }
                if (!vec_push(&usings, &up)) {
                    vec_free(&params);
                    vec_free(&usings);
                    p_error(p, up.span, "out of memory");
                    return NULL;
                }
                if (!p_eat(p, MB_TOK_COMMA)) {
                    break;
                }
            }
            if (!p_expect(p, MB_TOK_RPAREN)) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
        } else {
            MbUsingParam up;
            memset(&up, 0, sizeof(up));
            if (!p_expect_ident(p, &up.name, &up.span) || !p_expect(p, MB_TOK_COLON)) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
            up.ty = parse_type(p);
            if (up.ty == NULL) {
                vec_free(&params);
                vec_free(&usings);
                return NULL;
            }
            if (!vec_push(&usings, &up)) {
                vec_free(&params);
                vec_free(&usings);
                p_error(p, up.span, "out of memory");
                return NULL;
            }
        }
    }

    body = parse_block(p);
    if (body == NULL) {
        vec_free(&params);
        vec_free(&usings);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_FN;
    item->span = sp;
    item->is_pub = is_pub;
    item->name = name;
    item->impl_type = impl_type;
    item->self_kind = self_kind;
    item->params = (MbParam *)vec_freeze(p->arena, &params, 8u, &item->param_count);
    item->usings = (MbUsingParam *)vec_freeze(p->arena, &usings, 8u, &item->using_count);
    item->ret_ty = ret_ty;
    item->body = body;
    return item;
}

static MbItem *parse_impl(MbParser *p) {
    MbSpan sp = p_cur(p)->span;
    MbStr type_name;
    MbVec methods;
    MbItem *item;

    if (!p_expect(p, MB_TOK_KW_IMPL)) {
        return NULL;
    }
    if (!p_expect_ident(p, &type_name, NULL) || !p_expect(p, MB_TOK_LBRACE)) {
        return NULL;
    }

    vec_init(&methods, sizeof(MbItem *));
    while (!p_at(p, MB_TOK_RBRACE) && !p_at(p, MB_TOK_EOF)) {
        bool m_pub = p_eat(p, MB_TOK_KW_PUB);
        MbItem *m = parse_fn(p, m_pub, type_name);
        if (m == NULL) {
            vec_free(&methods);
            return NULL;
        }
        if (!vec_push(&methods, &m)) {
            vec_free(&methods);
            p_error(p, m->span, "out of memory");
            return NULL;
        }
    }
    if (!p_expect(p, MB_TOK_RBRACE)) {
        vec_free(&methods);
        return NULL;
    }

    item = (MbItem *)mb_arena_alloc(p->arena, sizeof(MbItem), 8u);
    item->kind = MB_ITEM_IMPL;
    item->span = sp;
    item->name = type_name;
    item->methods = (MbItem **)vec_freeze(p->arena, &methods, 8u, &item->method_count);
    return item;
}

bool mb_parse_module(
    MbArena *arena,
    const char *filename,
    const MbTokenList *tokens,
    MbModule *out_mod,
    FILE *err_out
) {
    MbParser p;
    MbVec items;

    if (arena == NULL || tokens == NULL || out_mod == NULL ||
        tokens->items == NULL || tokens->len == 0u) {
        return false;
    }

    p.arena = arena;
    p.filename = filename;
    p.tokens = tokens->items;
    p.token_count = tokens->len;
    p.pos = 0u;
    p.err_out = err_out;
    p.had_error = false;

    vec_init(&items, sizeof(MbItem *));

    while (!p_at(&p, MB_TOK_EOF)) {
        bool is_pub = p_eat(&p, MB_TOK_KW_PUB);
        MbItem *it = NULL;
        if (p_at(&p, MB_TOK_KW_STRUCT)) {
            it = parse_struct(&p, is_pub);
        } else if (p_at(&p, MB_TOK_KW_ENUM)) {
            it = parse_enum(&p, is_pub);
        } else if (p_at(&p, MB_TOK_KW_CONST)) {
            it = parse_const(&p, is_pub);
        } else if (p_at(&p, MB_TOK_KW_FN)) {
            it = parse_fn(&p, is_pub, mb_str_empty());
        } else if (p_at(&p, MB_TOK_KW_IMPL)) {
            if (is_pub) {
                p_error(&p, p_cur(&p)->span, "'pub' is not allowed before 'impl'");
                vec_free(&items);
                return false;
            }
            it = parse_impl(&p);
        } else {
            p_error_expected(&p, "top-level item ('fn', 'struct', 'enum', 'const', or 'impl')");
            vec_free(&items);
            return false;
        }
        if (it == NULL) {
            vec_free(&items);
            return false;
        }
        if (!vec_push(&items, &it)) {
            vec_free(&items);
            p_error(&p, it->span, "out of memory");
            return false;
        }
    }

    out_mod->filename = filename;
    out_mod->items = (MbItem **)vec_freeze(arena, &items, 8u, &out_mod->item_count);
    return !p.had_error;
}
