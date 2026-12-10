#include "emit_c99.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbEmitter {
    MbArena *arena;
    const MbResolvedProgram *prog;
    const MbItem *cur_fn;
    const char *filename;
    MbStrBuf *out;
    FILE *err_out;
    uint32_t indent;
    uint32_t next_tmp;
    bool had_error;
} MbEmitter;

static void em_error(MbEmitter *em, MbSpan sp, const char *msg) {
    if (em->had_error) {
        return;
    }
    em->had_error = true;
    if (em->err_out != NULL) {
        (void)fprintf(em->err_out, "%s:%lu:%lu: emit error: %s\n",
                      em->filename != NULL ? em->filename : "<input>",
                      (unsigned long)sp.line,
                      (unsigned long)sp.col,
                      msg);
    }
}

static void em_indent(MbEmitter *em) {
    uint32_t i;
    for (i = 0u; i < em->indent; i += 1u) {
        mb_strbuf_push_cstr(em->out, "    ");
    }
}

static MbStr em_fresh_tmp(MbEmitter *em, const char *prefix) {
    MbStrBuf sb;
    MbStr res;
    mb_strbuf_init(&sb);
    mb_strbuf_push_cstr(&sb, prefix);
    mb_strbuf_push_u64(&sb, (uint64_t)em->next_tmp);
    em->next_tmp += 1u;
    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

static void push_c_string_lit(MbStrBuf *sb, MbStr s) {
    size_t i;
    mb_strbuf_push_char(sb, '"');
    for (i = 0u; i < s.len; i += 1u) {
        unsigned char c = (unsigned char)s.ptr[i];
        switch (c) {
            case (unsigned char)'\\': mb_strbuf_push_cstr(sb, "\\\\"); break;
            case (unsigned char)'"':  mb_strbuf_push_cstr(sb, "\\\""); break;
            case (unsigned char)'\n': mb_strbuf_push_cstr(sb, "\\n"); break;
            case (unsigned char)'\r': mb_strbuf_push_cstr(sb, "\\r"); break;
            case (unsigned char)'\t': mb_strbuf_push_cstr(sb, "\\t"); break;
            default:
                if (c < 0x20u || c >= 0x7fu) {
                    char oct[5];
                    oct[0] = '\\';
                    oct[1] = (char)('0' + (int)((c >> 6) & 7u));
                    oct[2] = (char)('0' + (int)((c >> 3) & 7u));
                    oct[3] = (char)('0' + (int)(c & 7u));
                    oct[4] = '\0';
                    mb_strbuf_push_cstr(sb, oct);
                } else {
                    mb_strbuf_push_char(sb, (char)c);
                }
                break;
        }
    }
    mb_strbuf_push_char(sb, '"');
}

static const char *prim_c_name(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_UNIT:  return "void";
        case MB_PRIM_BOOL:  return "bool";
        case MB_PRIM_U8:    return "uint8_t";
        case MB_PRIM_U16:   return "uint16_t";
        case MB_PRIM_U32:   return "uint32_t";
        case MB_PRIM_U64:   return "uint64_t";
        case MB_PRIM_USIZE: return "size_t";
        case MB_PRIM_I8:    return "int8_t";
        case MB_PRIM_I16:   return "int16_t";
        case MB_PRIM_I32:   return "int32_t";
        case MB_PRIM_I64:   return "int64_t";
        case MB_PRIM_ISIZE: return "ptrdiff_t";
        case MB_PRIM_STR:   return "MbStrSlice";
        case MB_PRIM_NONE:  return "void";
    }
    return "void";
}

static const char *prim_slice_suffix(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_BOOL:  return "bool";
        case MB_PRIM_U8:    return "u8";
        case MB_PRIM_U16:   return "u16";
        case MB_PRIM_U32:   return "u32";
        case MB_PRIM_U64:   return "u64";
        case MB_PRIM_USIZE: return "usize";
        case MB_PRIM_I8:    return "i8";
        case MB_PRIM_I16:   return "i16";
        case MB_PRIM_I32:   return "i32";
        case MB_PRIM_I64:   return "i64";
        case MB_PRIM_ISIZE: return "isize";
        default:            return "u8";
    }
}

static void push_c_type(MbStrBuf *sb, const MbType *ty) {
    if (ty == NULL) {
        mb_strbuf_push_cstr(sb, "void");
        return;
    }
    switch (ty->kind) {
        case MB_TY_PRIM:
            mb_strbuf_push_cstr(sb, prim_c_name(ty->prim));
            return;
        case MB_TY_NAMED:
        case MB_TY_TYPE_PARAM:
        case MB_TY_TUPLE:
            mb_strbuf_push_str(sb, ty->name);
            return;
        case MB_TY_REF:
            if (ty->inner != NULL && ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) {
                mb_strbuf_push_cstr(sb, "MbStrSlice");
                return;
            }
            if (!ty->is_mut) {
                mb_strbuf_push_cstr(sb, "const ");
            }
            push_c_type(sb, ty->inner);
            mb_strbuf_push_cstr(sb, " *");
            return;
        case MB_TY_RAW_PTR:
            if (!ty->is_mut) {
                mb_strbuf_push_cstr(sb, "const ");
            }
            push_c_type(sb, ty->inner);
            mb_strbuf_push_cstr(sb, " *");
            return;
        case MB_TY_SLICE:
            mb_strbuf_push_cstr(sb, ty->is_mut ? "MbSlice_" : "MbSliceConst_");
            if (ty->inner != NULL && ty->inner->kind == MB_TY_PRIM) {
                mb_strbuf_push_cstr(sb, prim_slice_suffix(ty->inner->prim));
            } else if (ty->inner != NULL && (ty->inner->kind == MB_TY_NAMED || ty->inner->kind == MB_TY_TUPLE)) {
                mb_strbuf_push_str(sb, ty->inner->name);
            } else {
                mb_strbuf_push_cstr(sb, "u8");
            }
            return;
        case MB_TY_ARRAY:
            push_c_type(sb, ty->inner);
            return;
    }
}

static bool type_ends_with_star(const MbType *ty) {
    if (ty == NULL) {
        return false;
    }
    if (ty->kind == MB_TY_RAW_PTR) {
        return true;
    }
    if (ty->kind == MB_TY_REF &&
        !(ty->inner != NULL && ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR)) {
        return true;
    }
    return false;
}

static void push_c_decl(MbStrBuf *sb, const MbType *ty, MbStr var_name) {
    if (ty != NULL && ty->kind == MB_TY_ARRAY) {
        push_c_type(sb, ty->inner);
        mb_strbuf_push_char(sb, ' ');
        mb_strbuf_push_str(sb, var_name);
        mb_strbuf_push_char(sb, '[');
        mb_strbuf_push_u64(sb, ty->array_len);
        mb_strbuf_push_char(sb, ']');
        return;
    }
    push_c_type(sb, ty);
    if (!type_ends_with_star(ty)) {
        mb_strbuf_push_char(sb, ' ');
    }
    mb_strbuf_push_str(sb, var_name);
}

static void push_fn_c_name(MbStrBuf *sb, const MbItem *fn) {
    if (fn->impl_type.len > 0u) {
        mb_strbuf_push_str(sb, fn->impl_type);
        mb_strbuf_push_cstr(sb, "__");
        mb_strbuf_push_str(sb, fn->name);
    } else {
        mb_strbuf_push_cstr(sb, "mb_fn_");
        mb_strbuf_push_str(sb, fn->name);
    }
}

static void push_int_lit_typed(MbStrBuf *sb, uint64_t val, MbPrimKind pk) {
    switch (pk) {
        case MB_PRIM_I8:    mb_strbuf_push_cstr(sb, "((int8_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, ")"); break;
        case MB_PRIM_I16:   mb_strbuf_push_cstr(sb, "((int16_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, ")"); break;
        case MB_PRIM_I32:   mb_strbuf_push_cstr(sb, "((int32_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "L)"); break;
        case MB_PRIM_I64:   mb_strbuf_push_cstr(sb, "((int64_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "LL)"); break;
        case MB_PRIM_ISIZE: mb_strbuf_push_cstr(sb, "((ptrdiff_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "LL)"); break;
        case MB_PRIM_U8:    mb_strbuf_push_cstr(sb, "((uint8_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "u)"); break;
        case MB_PRIM_U16:   mb_strbuf_push_cstr(sb, "((uint16_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "u)"); break;
        case MB_PRIM_U32:   mb_strbuf_push_cstr(sb, "((uint32_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "u)"); break;
        case MB_PRIM_U64:   mb_strbuf_push_cstr(sb, "((uint64_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "ULL)"); break;
        case MB_PRIM_USIZE: mb_strbuf_push_cstr(sb, "((size_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "ULL)"); break;
        default:            mb_strbuf_push_cstr(sb, "((int64_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "LL)"); break;
    }
}

static MbStr emit_coerce(MbEmitter *em, MbStr val, const MbType *src_ty, const MbType *dst_ty) {
    if (src_ty == NULL || dst_ty == NULL || mb_type_eq(src_ty, dst_ty)) {
        return val;
    }
    if (dst_ty->kind == MB_TY_SLICE && !dst_ty->is_mut &&
        src_ty->kind == MB_TY_SLICE && src_ty->is_mut) {
        MbStr tmp = em_fresh_tmp(em, "_mb_sc");
        em_indent(em);
        push_c_decl(em->out, dst_ty, tmp);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".ptr = (");
        mb_strbuf_push_str(em->out, val);
        mb_strbuf_push_cstr(em->out, ").ptr;\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".len = (");
        mb_strbuf_push_str(em->out, val);
        mb_strbuf_push_cstr(em->out, ").len;\n");
        return tmp;
    }
    return val;
}

static MbStr emit_checked_binop(
    MbEmitter *em,
    MbBinOp op,
    MbStr lhs,
    MbStr rhs,
    const MbType *ty,
    MbSpan sp
) {
    MbStrBuf sb;
    MbStr res;
    MbPrimKind pk = (ty != NULL && ty->kind == MB_TY_PRIM) ? ty->prim : MB_PRIM_I64;

    mb_strbuf_init(&sb);

    if (op == MB_BIN_BIT_AND || op == MB_BIN_BIT_OR || op == MB_BIN_BIT_XOR) {
        const char *cop = (op == MB_BIN_BIT_AND) ? " & " : ((op == MB_BIN_BIT_OR) ? " | " : " ^ ");
        mb_strbuf_push_cstr(&sb, "((");
        mb_strbuf_push_cstr(&sb, prim_c_name(pk));
        mb_strbuf_push_cstr(&sb, ")((uint64_t)(");
        mb_strbuf_push_str(&sb, lhs);
        mb_strbuf_push_cstr(&sb, ")");
        mb_strbuf_push_cstr(&sb, cop);
        mb_strbuf_push_cstr(&sb, "(uint64_t)(");
        mb_strbuf_push_str(&sb, rhs);
        mb_strbuf_push_cstr(&sb, ")))");
        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return res;
    }

    if (op == MB_BIN_SHL || op == MB_BIN_SHR) {
        bool is_signed = mb_prim_is_signed(pk);
        const char *fn = is_signed ? ((op == MB_BIN_SHL) ? "mb_shl_i64" : "mb_shr_i64")
                                   : ((op == MB_BIN_SHL) ? "mb_shl_u64" : "mb_shr_u64");
        mb_strbuf_push_cstr(&sb, "((");
        mb_strbuf_push_cstr(&sb, prim_c_name(pk));
        mb_strbuf_push_cstr(&sb, ")");
        mb_strbuf_push_cstr(&sb, fn);
        mb_strbuf_push_cstr(&sb, is_signed ? "((int64_t)(" : "((uint64_t)(");
        mb_strbuf_push_str(&sb, lhs);
        mb_strbuf_push_cstr(&sb, "), (uint64_t)(");
        mb_strbuf_push_str(&sb, rhs);
        mb_strbuf_push_cstr(&sb, "), ");
        push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
        mb_strbuf_push_cstr(&sb, ", ");
        mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
        mb_strbuf_push_cstr(&sb, "u))");
        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return res;
    }

    {
        const char *op_base = "add";
        if (op == MB_BIN_SUB || op == MB_BIN_SUB_ASSIGN) { op_base = "sub"; }
        else if (op == MB_BIN_MUL || op == MB_BIN_MUL_ASSIGN) { op_base = "mul"; }
        else if (op == MB_BIN_DIV || op == MB_BIN_DIV_ASSIGN) { op_base = "div"; }
        else if (op == MB_BIN_REM || op == MB_BIN_REM_ASSIGN) { op_base = "rem"; }

        if (pk == MB_PRIM_I64 || pk == MB_PRIM_U64 || pk == MB_PRIM_USIZE) {
            const char *suf = (pk == MB_PRIM_I64) ? "i64" : ((pk == MB_PRIM_U64) ? "u64" : "usize");
            mb_strbuf_push_cstr(&sb, "mb_");
            mb_strbuf_push_cstr(&sb, op_base);
            mb_strbuf_push_char(&sb, '_');
            mb_strbuf_push_cstr(&sb, suf);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, lhs);
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_str(&sb, rhs);
            mb_strbuf_push_cstr(&sb, ", ");
            push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
            mb_strbuf_push_cstr(&sb, "u)");
        } else if (mb_prim_is_signed(pk)) {
            const char *narrow = (pk == MB_PRIM_I32) ? "mb_narrow_i32"
                               : (pk == MB_PRIM_I16) ? "mb_narrow_i16"
                               : (pk == MB_PRIM_I8)  ? "mb_narrow_i8"
                               : "mb_narrow_isize";
            mb_strbuf_push_cstr(&sb, narrow);
            mb_strbuf_push_cstr(&sb, "(mb_");
            mb_strbuf_push_cstr(&sb, op_base);
            mb_strbuf_push_cstr(&sb, "_i64((int64_t)(");
            mb_strbuf_push_str(&sb, lhs);
            mb_strbuf_push_cstr(&sb, "), (int64_t)(");
            mb_strbuf_push_str(&sb, rhs);
            mb_strbuf_push_cstr(&sb, "), ");
            push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
            mb_strbuf_push_cstr(&sb, "u), ");
            push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
            mb_strbuf_push_cstr(&sb, "u)");
        } else {
            const char *narrow = (pk == MB_PRIM_U32) ? "mb_narrow_u32"
                               : (pk == MB_PRIM_U16) ? "mb_narrow_u16"
                               : "mb_narrow_u8";
            mb_strbuf_push_cstr(&sb, narrow);
            mb_strbuf_push_cstr(&sb, "(mb_");
            mb_strbuf_push_cstr(&sb, op_base);
            mb_strbuf_push_cstr(&sb, "_u64((uint64_t)(");
            mb_strbuf_push_str(&sb, lhs);
            mb_strbuf_push_cstr(&sb, "), (uint64_t)(");
            mb_strbuf_push_str(&sb, rhs);
            mb_strbuf_push_cstr(&sb, "), ");
            push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
            mb_strbuf_push_cstr(&sb, "u), ");
            push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_u64(&sb, (uint64_t)sp.line);
            mb_strbuf_push_cstr(&sb, "u)");
        }
    }

    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

static MbStr emit_expr(MbEmitter *em, const MbExpr *e);

static void emit_bind_pat(MbEmitter *em, const MbPat *pat, MbStr src_expr) {
    size_t i;
    if (pat == NULL || pat->kind == MB_PAT_WILDCARD) {
        return;
    }
    if (pat->kind == MB_PAT_IDENT) {
        if (mb_str_eq_cstr(pat->name, "_")) {
            return;
        }
        em_indent(em);
        push_c_decl(em->out, pat->resolved_ident_ty, pat->name);
        mb_strbuf_push_cstr(em->out, " = ");
        mb_strbuf_push_str(em->out, src_expr);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "(void)");
        mb_strbuf_push_str(em->out, pat->name);
        mb_strbuf_push_cstr(em->out, ";\n");
        return;
    }
    if (pat->kind == MB_PAT_TUPLE) {
        MbStr tmp = em_fresh_tmp(em, "_mb_dt");
        em_indent(em);
        push_c_decl(em->out, pat->resolved_ident_ty, tmp);
        mb_strbuf_push_cstr(em->out, " = ");
        mb_strbuf_push_str(em->out, src_expr);
        mb_strbuf_push_cstr(em->out, ";\n");
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf f_sb;
            MbStr f_expr;
            mb_strbuf_init(&f_sb);
            mb_strbuf_push_str(&f_sb, tmp);
            mb_strbuf_push_cstr(&f_sb, "._");
            mb_strbuf_push_u64(&f_sb, (uint64_t)i);
            f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
            mb_strbuf_free(&f_sb);
            emit_bind_pat(em, pat->sub_pats[i], f_expr);
        }
    }
}

static void emit_stmt(MbEmitter *em, const MbStmt *st) {
    if (st->kind == MB_STMT_LET) {
        if (st->pat != NULL) {
            MbStr val = emit_expr(em, st->init);
            val = emit_coerce(em, val, st->init->resolved_ty, st->resolved_ty);
            emit_bind_pat(em, st->pat, val);
            return;
        }
        if (st->resolved_ty != NULL && st->resolved_ty->kind == MB_TY_ARRAY &&
            st->init->kind == MB_EXPR_ARRAY_LIT) {
            em_indent(em);
            push_c_decl(em->out, st->resolved_ty, st->name);
            mb_strbuf_push_cstr(em->out, ";\n");
            if (st->init->is_array_repeat) {
                MbStr iv = emit_expr(em, st->init->lhs);
                MbStr idx = em_fresh_tmp(em, "_mb_i");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_u64(em->out, st->init->repeat_count);
                mb_strbuf_push_cstr(em->out, "u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                mb_strbuf_push_str(em->out, st->name);
                mb_strbuf_push_char(em->out, '[');
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, "; }\n");
            } else {
                size_t k;
                for (k = 0u; k < st->init->elem_count; k += 1u) {
                    MbStr ev = emit_expr(em, st->init->elems[k]);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, st->name);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_u64(em->out, (uint64_t)k);
                    mb_strbuf_push_cstr(em->out, "u] = ");
                    mb_strbuf_push_str(em->out, ev);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            }
            return;
        }

        {
            MbStr val = emit_expr(em, st->init);
            if (mb_str_eq_cstr(st->name, "_")) {
                if (!mb_type_is_unit(st->resolved_ty) && val.len > 0u) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, val);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                return;
            }
            val = emit_coerce(em, val, st->init->resolved_ty, st->resolved_ty);
            em_indent(em);
            push_c_decl(em->out, st->resolved_ty, st->name);
            mb_strbuf_push_cstr(em->out, " = ");
            mb_strbuf_push_str(em->out, val);
            mb_strbuf_push_cstr(em->out, ";\n");
        }
        return;
    }

    if (st->kind == MB_STMT_EXPR) {
        MbStr val = emit_expr(em, st->expr);
        if (val.len > 0u && !mb_type_is_unit(st->expr->resolved_ty)) {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "(void)(");
            mb_strbuf_push_str(em->out, val);
            mb_strbuf_push_cstr(em->out, ");\n");
        }
    }
}

static void emit_block_body(MbEmitter *em, const MbExpr *blk, MbStr assign_target, const MbType *target_ty) {
    size_t i;
    for (i = 0u; i < blk->stmt_count; i += 1u) {
        emit_stmt(em, blk->stmts[i]);
    }
    if (blk->tail != NULL) {
        MbStr tv = emit_expr(em, blk->tail);
        if (assign_target.len > 0u && !mb_type_is_unit(target_ty) && tv.len > 0u) {
            tv = emit_coerce(em, tv, blk->tail->resolved_ty, target_ty);
            em_indent(em);
            mb_strbuf_push_str(em->out, assign_target);
            mb_strbuf_push_cstr(em->out, " = ");
            mb_strbuf_push_str(em->out, tv);
            mb_strbuf_push_cstr(em->out, ";\n");
        } else if (tv.len > 0u && !mb_type_is_unit(blk->tail->resolved_ty)) {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "(void)(");
            mb_strbuf_push_str(em->out, tv);
            mb_strbuf_push_cstr(em->out, ");\n");
        }
    }
}

static void emit_print_stmt(MbEmitter *em, const MbExpr *e) {
    size_t i = 0u;
    size_t arg_idx = 0u;
    size_t seg_start = 0u;
    const char *s = e->print_fmt.ptr;
    size_t n = e->print_fmt.len;
    MbStr *eval_args = NULL;

    if (e->arg_count > 0u) {
        size_t k;
        eval_args = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
        for (k = 0u; k < e->arg_count; k += 1u) {
            eval_args[k] = emit_expr(em, e->args[k]);
        }
    }

    while (i < n) {
        if ((s[i] == '{' && i + 1u < n && (s[i + 1u] == '}' || s[i + 1u] == '{')) ||
            (s[i] == '}' && i + 1u < n && s[i + 1u] == '}')) {
            if (i > seg_start) {
                MbStr seg;
                seg.ptr = s + seg_start;
                seg.len = i - seg_start;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "mb_print_cstr(");
                push_c_string_lit(em->out, seg);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)seg.len);
                mb_strbuf_push_cstr(em->out, "u);\n");
            }
            if (s[i] == '{' && s[i + 1u] == '}') {
                const MbType *at = e->args[arg_idx]->resolved_ty;
                em_indent(em);
                if (at->kind == MB_TY_PRIM && at->prim == MB_PRIM_BOOL) {
                    mb_strbuf_push_cstr(em->out, "mb_print_bool(");
                    mb_strbuf_push_str(em->out, eval_args[arg_idx]);
                    mb_strbuf_push_cstr(em->out, ");\n");
                } else if (at->kind == MB_TY_PRIM && mb_prim_is_signed(at->prim)) {
                    mb_strbuf_push_cstr(em->out, "mb_print_i64((int64_t)(");
                    mb_strbuf_push_str(em->out, eval_args[arg_idx]);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else if (at->kind == MB_TY_PRIM && mb_prim_is_unsigned(at->prim)) {
                    mb_strbuf_push_cstr(em->out, "mb_print_u64((uint64_t)(");
                    mb_strbuf_push_str(em->out, eval_args[arg_idx]);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else {
                    mb_strbuf_push_cstr(em->out, "mb_print_str(");
                    mb_strbuf_push_str(em->out, eval_args[arg_idx]);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                arg_idx += 1u;
            } else {
                MbStr lit;
                lit.ptr = s + i;
                lit.len = 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "mb_print_cstr(");
                push_c_string_lit(em->out, lit);
                mb_strbuf_push_cstr(em->out, ", 1u);\n");
            }
            i += 2u;
            seg_start = i;
            continue;
        }
        i += 1u;
    }

    if (n > seg_start) {
        MbStr seg;
        seg.ptr = s + seg_start;
        seg.len = n - seg_start;
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "mb_print_cstr(");
        push_c_string_lit(em->out, seg);
        mb_strbuf_push_cstr(em->out, ", ");
        mb_strbuf_push_u64(em->out, (uint64_t)seg.len);
        mb_strbuf_push_cstr(em->out, "u);\n");
    }

    if (e->print_newline) {
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "mb_print_newline();\n");
    }
}

static MbStr emit_match_expr(MbEmitter *em, const MbExpr *e) {
    MbStr scrut_val = emit_expr(em, e->cond);
    MbStr scrut_var = em_fresh_tmp(em, "_mb_scr");
    bool has_res = !mb_type_is_unit(e->resolved_ty);
    MbStr res_var = mb_str_empty();
    const MbType *scrut_ty = e->cond->resolved_ty;
    bool is_enum_match = (scrut_ty != NULL && scrut_ty->kind == MB_TY_NAMED && scrut_ty->is_enum_ty);
    size_t i;

    em_indent(em);
    push_c_decl(em->out, scrut_ty, scrut_var);
    mb_strbuf_push_cstr(em->out, " = ");
    mb_strbuf_push_str(em->out, scrut_val);
    mb_strbuf_push_cstr(em->out, ";\n");

    if (has_res) {
        res_var = em_fresh_tmp(em, "_mb_mres");
        em_indent(em);
        push_c_decl(em->out, e->resolved_ty, res_var);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "memset(&");
        mb_strbuf_push_str(em->out, res_var);
        mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
        mb_strbuf_push_str(em->out, res_var);
        mb_strbuf_push_cstr(em->out, "));\n");
    }

    if (is_enum_match) {
        bool has_default = false;
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "switch (");
        mb_strbuf_push_str(em->out, scrut_var);
        mb_strbuf_push_cstr(em->out, ".tag) {\n");
        em->indent += 1u;

        for (i = 0u; i < e->arm_count; i += 1u) {
            const MbMatchArm *arm = &e->arms[i];
            const MbPat *pat = arm->pat;
            em_indent(em);
            if (pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_IDENT) {
                has_default = true;
                mb_strbuf_push_cstr(em->out, "default: {\n");
            } else {
                const MbItem *en = em->prog->enums[pat->resolved_enum_idx];
                const MbVariantDecl *vd = &en->variants[pat->resolved_variant_idx];
                mb_strbuf_push_cstr(em->out, "case ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_");
                mb_strbuf_push_str(em->out, vd->name);
                mb_strbuf_push_cstr(em->out, ": {\n");
            }
            em->indent += 1u;

            if (pat->kind == MB_PAT_IDENT) {
                emit_bind_pat(em, pat, scrut_var);
            } else if (pat->kind == MB_PAT_VARIANT) {
                const MbItem *en = em->prog->enums[pat->resolved_enum_idx];
                const MbVariantDecl *vd = &en->variants[pat->resolved_variant_idx];
                if (vd->kind == MB_VAR_TUPLE) {
                    size_t bi;
                    for (bi = 0u; bi < pat->tuple_bind_count; bi += 1u) {
                        if (mb_str_eq_cstr(pat->tuple_binds[bi], "_")) { continue; }
                        em_indent(em);
                        push_c_decl(em->out, pat->resolved_bind_tys[bi], pat->tuple_binds[bi]);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, scrut_var);
                        mb_strbuf_push_cstr(em->out, ".data.");
                        mb_strbuf_push_str(em->out, vd->name);
                        mb_strbuf_push_cstr(em->out, "._");
                        mb_strbuf_push_u64(em->out, (uint64_t)bi);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "(void)");
                        mb_strbuf_push_str(em->out, pat->tuple_binds[bi]);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                } else if (vd->kind == MB_VAR_STRUCT) {
                    size_t fi;
                    for (fi = 0u; fi < pat->field_pat_count; fi += 1u) {
                        if (mb_str_eq_cstr(pat->field_pats[fi].bind_name, "_")) { continue; }
                        em_indent(em);
                        push_c_decl(em->out, pat->resolved_bind_tys[fi], pat->field_pats[fi].bind_name);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, scrut_var);
                        mb_strbuf_push_cstr(em->out, ".data.");
                        mb_strbuf_push_str(em->out, vd->name);
                        mb_strbuf_push_char(em->out, '.');
                        mb_strbuf_push_str(em->out, pat->field_pats[fi].field_name);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "(void)");
                        mb_strbuf_push_str(em->out, pat->field_pats[fi].bind_name);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                }
            }

            {
                MbStr av = emit_expr(em, arm->body);
                if (has_res && av.len > 0u) {
                    av = emit_coerce(em, av, arm->body->resolved_ty, e->resolved_ty);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "break;\n");
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
        }

        if (!has_default) {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "default: mb_unreachable(");
            push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
            mb_strbuf_push_cstr(em->out, "u); break;\n");
        }
        em->indent -= 1u;
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "}\n");
        return res_var;
    }

    for (i = 0u; i < e->arm_count; i += 1u) {
        const MbMatchArm *arm = &e->arms[i];
        const MbPat *pat = arm->pat;
        bool is_catchall = (pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_IDENT || pat->kind == MB_PAT_TUPLE);

        em_indent(em);
        if (i == 0u) {
            mb_strbuf_push_cstr(em->out, is_catchall ? "{\n" : "if (");
        } else {
            mb_strbuf_push_cstr(em->out, is_catchall ? "else {\n" : "else if (");
        }

        if (!is_catchall) {
            mb_strbuf_push_str(em->out, scrut_var);
            mb_strbuf_push_cstr(em->out, " == ");
            if (pat->kind == MB_PAT_BOOL) {
                mb_strbuf_push_cstr(em->out, pat->bool_val ? "true" : "false");
            } else if (pat->kind == MB_PAT_CHAR) {
                push_int_lit_typed(em->out, (uint64_t)pat->char_val, MB_PRIM_U8);
            } else {
                MbPrimKind pk = (scrut_ty != NULL && scrut_ty->kind == MB_TY_PRIM) ? scrut_ty->prim : MB_PRIM_I64;
                if (pat->is_neg) {
                    if (pk == MB_PRIM_I64 && pat->int_val == (uint64_t)INT64_MAX + 1u) {
                        mb_strbuf_push_cstr(em->out, "INT64_MIN");
                    } else {
                        mb_strbuf_push_cstr(em->out, "((");
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_cstr(em->out, ")(-");
                        push_int_lit_typed(em->out, pat->int_val, pk);
                        mb_strbuf_push_cstr(em->out, "))");
                    }
                } else {
                    push_int_lit_typed(em->out, pat->int_val, pk);
                }
            }
            mb_strbuf_push_cstr(em->out, ") {\n");
        }

        em->indent += 1u;
        if (pat->kind == MB_PAT_IDENT || pat->kind == MB_PAT_TUPLE) {
            emit_bind_pat(em, pat, scrut_var);
        }
        {
            MbStr av = emit_expr(em, arm->body);
            if (has_res && av.len > 0u) {
                av = emit_coerce(em, av, arm->body->resolved_ty, e->resolved_ty);
                em_indent(em);
                mb_strbuf_push_str(em->out, res_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
        }
        em->indent -= 1u;
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "}\n");
        if (is_catchall) {
            break;
        }
    }

    return res_var;
}

static MbStr emit_expr(MbEmitter *em, const MbExpr *e) {
    MbStrBuf sb;
    MbStr res;

    if (e == NULL) {
        return mb_str_empty();
    }

    switch (e->kind) {
        case MB_EXPR_UNIT:
            return mb_str_empty();

        case MB_EXPR_BOOL:
            return mb_str_from_cstr(e->bool_val ? "true" : "false");

        case MB_EXPR_CHAR:
            mb_strbuf_init(&sb);
            push_int_lit_typed(&sb, (uint64_t)e->char_val, MB_PRIM_U8);
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;

        case MB_EXPR_INT: {
            MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                ? e->resolved_ty->prim
                                : MB_PRIM_I64;
            mb_strbuf_init(&sb);
            push_int_lit_typed(&sb, e->int_val, pk);
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_STR: {
            MbStr tmp = em_fresh_tmp(em, "_mb_str");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "MbStrSlice ");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, " = { ");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "u };\n");
            return tmp;
        }

        case MB_EXPR_IDENT:
            if (e->resolved_ident_c_name.len > 0u) {
                return e->resolved_ident_c_name;
            }
            return e->name;

        case MB_EXPR_PATH: {
            const MbItem *en = em->prog->enums[e->resolved_enum_idx];
            const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
            mb_strbuf_init(&sb);
            mb_strbuf_push_str(&sb, en->name);
            mb_strbuf_push_cstr(&sb, "__make_");
            mb_strbuf_push_str(&sb, vd->name);
            mb_strbuf_push_cstr(&sb, "()");
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_TUPLE: {
            MbStr tmp = em_fresh_tmp(em, "_mb_tup");
            size_t i;
            em_indent(em);
            push_c_decl(em->out, e->resolved_ty, tmp);
            mb_strbuf_push_cstr(em->out, ";\n");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "memset(&");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, "));\n");
            for (i = 0u; i < e->elem_count; i += 1u) {
                MbStr ev = emit_expr(em, e->elems[i]);
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "._");
                mb_strbuf_push_u64(em->out, (uint64_t)i);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, ev);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
            return tmp;
        }

        case MB_EXPR_TUPLE_INDEX: {
            MbStr base = emit_expr(em, e->lhs);
            mb_strbuf_init(&sb);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, base);
            mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? ")->_" : ")._");
            mb_strbuf_push_u64(&sb, (uint64_t)e->tuple_idx);
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_RANGE:
            return mb_str_empty();

        case MB_EXPR_TRY: {
            MbStr lv = emit_expr(em, e->lhs);
            MbStr tmp = em_fresh_tmp(em, "_mb_try");
            const MbItem *src_en = em->prog->enums[e->resolved_enum_idx];
            const MbItem *ret_en = em->prog->enums[e->resolved_try_ret_enum_idx];

            em_indent(em);
            push_c_decl(em->out, e->lhs->resolved_ty, tmp);
            mb_strbuf_push_cstr(em->out, " = ");
            mb_strbuf_push_str(em->out, lv);
            mb_strbuf_push_cstr(em->out, ";\n");

            if (e->is_try_option) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                mb_strbuf_push_str(em->out, src_en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_None) { return ");
                mb_strbuf_push_str(em->out, ret_en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");

                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, ".data.Some._0)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "if (");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
            mb_strbuf_push_str(em->out, src_en->name);
            mb_strbuf_push_cstr(em->out, "__TAG_Err) { return ");
            mb_strbuf_push_str(em->out, ret_en->name);
            mb_strbuf_push_cstr(em->out, "__make_Err(");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, ".data.Err._0); }\n");

            mb_strbuf_init(&sb);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, tmp);
            mb_strbuf_push_cstr(&sb, ".data.Ok._0)");
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_CLOSURE: {
            MbStr tmp = em_fresh_tmp(em, "_mb_cl");
            size_t i;
            em_indent(em);
            push_c_decl(em->out, e->resolved_ty, tmp);
            mb_strbuf_push_cstr(em->out, ";\n");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "memset(&");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, "));\n");
            for (i = 0u; i < e->closure_cap_count; i += 1u) {
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_char(em->out, '.');
                mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
            return tmp;
        }

        case MB_EXPR_UNARY: {
            if (e->un_op == MB_UN_NEG && e->lhs->kind == MB_EXPR_INT &&
                e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                e->resolved_ty->prim == MB_PRIM_I64 &&
                e->lhs->int_val == (uint64_t)INT64_MAX + 1u) {
                return mb_str_from_cstr("INT64_MIN");
            }
            {
                MbStr opv = emit_expr(em, e->lhs);
                mb_strbuf_init(&sb);
                if (e->un_op == MB_UN_NEG) {
                    MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                        ? e->resolved_ty->prim
                                        : MB_PRIM_I64;
                    if (pk == MB_PRIM_I64) {
                        mb_strbuf_push_cstr(&sb, "mb_neg_i64(");
                        mb_strbuf_push_str(&sb, opv);
                        mb_strbuf_push_cstr(&sb, ", ");
                        push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                        mb_strbuf_push_cstr(&sb, ", ");
                        mb_strbuf_push_u64(&sb, (uint64_t)e->span.line);
                        mb_strbuf_push_cstr(&sb, "u)");
                    } else {
                        const char *narrow = (pk == MB_PRIM_I32) ? "mb_narrow_i32"
                                           : (pk == MB_PRIM_I16) ? "mb_narrow_i16"
                                           : (pk == MB_PRIM_I8)  ? "mb_narrow_i8"
                                           : "mb_narrow_isize";
                        mb_strbuf_push_cstr(&sb, narrow);
                        mb_strbuf_push_cstr(&sb, "(mb_neg_i64((int64_t)(");
                        mb_strbuf_push_str(&sb, opv);
                        mb_strbuf_push_cstr(&sb, "), ");
                        push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                        mb_strbuf_push_cstr(&sb, ", ");
                        mb_strbuf_push_u64(&sb, (uint64_t)e->span.line);
                        mb_strbuf_push_cstr(&sb, "u), ");
                        push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                        mb_strbuf_push_cstr(&sb, ", ");
                        mb_strbuf_push_u64(&sb, (uint64_t)e->span.line);
                        mb_strbuf_push_cstr(&sb, "u)");
                    }
                } else if (e->un_op == MB_UN_NOT) {
                    if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                        e->resolved_ty->prim == MB_PRIM_BOOL) {
                        mb_strbuf_push_cstr(&sb, "(!(");
                        mb_strbuf_push_str(&sb, opv);
                        mb_strbuf_push_cstr(&sb, "))");
                    } else {
                        MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                            ? e->resolved_ty->prim
                                            : MB_PRIM_U64;
                        mb_strbuf_push_cstr(&sb, "((");
                        mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                        mb_strbuf_push_cstr(&sb, ")(~(uint64_t)(");
                        mb_strbuf_push_str(&sb, opv);
                        mb_strbuf_push_cstr(&sb, ")))");
                    }
                } else if (e->un_op == MB_UN_DEREF) {
                    mb_strbuf_push_cstr(&sb, "(*(");
                    mb_strbuf_push_str(&sb, opv);
                    mb_strbuf_push_cstr(&sb, "))");
                } else if (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) {
                    if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_SLICE &&
                        e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                        MbStr tmp = em_fresh_tmp(em, "_mb_sl");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, tmp);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".ptr = ");
                        mb_strbuf_push_str(em->out, opv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".len = ");
                        mb_strbuf_push_u64(em->out, e->lhs->resolved_ty->array_len);
                        mb_strbuf_push_cstr(em->out, "u;\n");
                        mb_strbuf_free(&sb);
                        return tmp;
                    }
                    mb_strbuf_push_cstr(&sb, "(&(");
                    mb_strbuf_push_str(&sb, opv);
                    mb_strbuf_push_cstr(&sb, "))");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
        }

        case MB_EXPR_CAST: {
            MbStr v = emit_expr(em, e->lhs);
            const MbType *src = e->lhs->resolved_ty;
            const MbType *dst = e->resolved_ty;
            bool src_ptr = (src != NULL && (src->kind == MB_TY_RAW_PTR || src->kind == MB_TY_REF));
            bool dst_ptr = (dst != NULL && dst->kind == MB_TY_RAW_PTR);
            mb_strbuf_init(&sb);
            mb_strbuf_push_cstr(&sb, "((");
            push_c_type(&sb, dst);
            mb_strbuf_push_cstr(&sb, ")");
            if (src_ptr != dst_ptr) {
                mb_strbuf_push_cstr(&sb, "(uintptr_t)");
            }
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, v);
            mb_strbuf_push_cstr(&sb, "))");
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_BINARY: {
            if (e->bin_op == MB_BIN_AND || e->bin_op == MB_BIN_OR) {
                MbStr tmp = em_fresh_tmp(em, "_mb_sc");
                MbStr lv = emit_expr(em, e->lhs);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, e->bin_op == MB_BIN_AND ? "if (" : "if (!");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ") {\n");
                em->indent += 1u;
                {
                    MbStr rv = emit_expr(em, e->rhs);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return tmp;
            }

            if (e->bin_op == MB_BIN_ASSIGN) {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr rv = emit_expr(em, e->rhs);
                rv = emit_coerce(em, rv, e->rhs->resolved_ty, e->lhs->resolved_ty);
                em_indent(em);
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                return mb_str_empty();
            }

            if (e->bin_op > MB_BIN_ASSIGN && e->bin_op <= MB_BIN_SHR_ASSIGN) {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr ptr = em_fresh_tmp(em, "_mb_lhs");
                MbStr rv = emit_expr(em, e->rhs);
                MbStr deref_ptr;
                MbBinOp base_op = MB_BIN_ADD;

                switch (e->bin_op) {
                    case MB_BIN_ADD_ASSIGN: base_op = MB_BIN_ADD; break;
                    case MB_BIN_SUB_ASSIGN: base_op = MB_BIN_SUB; break;
                    case MB_BIN_MUL_ASSIGN: base_op = MB_BIN_MUL; break;
                    case MB_BIN_DIV_ASSIGN: base_op = MB_BIN_DIV; break;
                    case MB_BIN_REM_ASSIGN: base_op = MB_BIN_REM; break;
                    case MB_BIN_BIT_AND_ASSIGN: base_op = MB_BIN_BIT_AND; break;
                    case MB_BIN_BIT_OR_ASSIGN: base_op = MB_BIN_BIT_OR; break;
                    case MB_BIN_BIT_XOR_ASSIGN: base_op = MB_BIN_BIT_XOR; break;
                    case MB_BIN_SHL_ASSIGN: base_op = MB_BIN_SHL; break;
                    case MB_BIN_SHR_ASSIGN: base_op = MB_BIN_SHR; break;
                    default: break;
                }

                em_indent(em);
                push_c_type(em->out, e->lhs->resolved_ty);
                mb_strbuf_push_cstr(em->out, " *");
                mb_strbuf_push_str(em->out, ptr);
                mb_strbuf_push_cstr(em->out, " = &(");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, ");\n");

                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "(*");
                mb_strbuf_push_str(&sb, ptr);
                mb_strbuf_push_char(&sb, ')');
                deref_ptr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);

                {
                    MbStr updated = emit_checked_binop(em, base_op, deref_ptr, rv, e->lhs->resolved_ty, e->span);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, deref_ptr);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, updated);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                return mb_str_empty();
            }

            if (e->bin_op >= MB_BIN_EQ && e->bin_op <= MB_BIN_GE) {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr rv = emit_expr(em, e->rhs);
                const char *cop = "==";
                switch (e->bin_op) {
                    case MB_BIN_EQ: cop = "=="; break;
                    case MB_BIN_NE: cop = "!="; break;
                    case MB_BIN_LT: cop = "<"; break;
                    case MB_BIN_LE: cop = "<="; break;
                    case MB_BIN_GT: cop = ">"; break;
                    case MB_BIN_GE: cop = ">="; break;
                    default: break;
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, lv);
                mb_strbuf_push_cstr(&sb, ") ");
                mb_strbuf_push_cstr(&sb, cop);
                mb_strbuf_push_cstr(&sb, " (");
                mb_strbuf_push_str(&sb, rv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr rv = emit_expr(em, e->rhs);
                return emit_checked_binop(em, e->bin_op, lv, rv, e->resolved_ty, e->span);
            }
        }

        case MB_EXPR_CALL: {
            size_t i;
            MbStr *arg_strs = NULL;

            if (e->rt_method == MB_RT_BUMP_NEW) {
                return mb_str_from_cstr("MbBumpAlloc__new()");
            }

            /* Closure call */
            if (e->resolved_closure_call_id >= 0) {
                const MbItem *fn = em->prog->fns[e->resolved_fn_idx];
                MbStr cval = emit_expr(em, e->callee);
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_cstr(&sb, "(&(");
                mb_strbuf_push_str(&sb, cval);
                mb_strbuf_push_char(&sb, ')');
                for (i = 0u; i < e->arg_count; i += 1u) {
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, arg_strs[i]);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                if (mb_type_is_unit(e->resolved_ty)) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
                return res;
            }

            /* Enum tuple variant constructor */
            if (e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, vd->tuple_tys[i]);
                    }
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_str(&sb, en->name);
                mb_strbuf_push_cstr(&sb, "__make_");
                mb_strbuf_push_str(&sb, vd->name);
                mb_strbuf_push_char(&sb, '(');
                for (i = 0u; i < e->arg_count; i += 1u) {
                    if (i > 0u) { mb_strbuf_push_cstr(&sb, ", "); }
                    mb_strbuf_push_str(&sb, arg_strs[i]);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            /* User function or associated function */
            {
                const MbItem *fn = em->prog->fns[e->resolved_fn_idx];
                bool need_comma = false;
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                for (i = 0u; i < e->arg_count; i += 1u) {
                    if (need_comma) { mb_strbuf_push_cstr(&sb, ", "); }
                    mb_strbuf_push_str(&sb, arg_strs[i]);
                    need_comma = true;
                }
                for (i = 0u; i < e->resolved_using_arg_count; i += 1u) {
                    if (need_comma) { mb_strbuf_push_cstr(&sb, ", "); }
                    if (e->resolved_using_args[i].take_addr) {
                        mb_strbuf_push_char(&sb, '&');
                    }
                    mb_strbuf_push_str(&sb, e->resolved_using_args[i].var_name);
                    need_comma = true;
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);

                if (mb_type_is_unit(e->resolved_ty)) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
                return res;
            }
        }

        case MB_EXPR_METHOD_CALL: {
            MbStr recv = emit_expr(em, e->lhs);
            size_t i;

            if (e->is_slice_len) {
                mb_strbuf_init(&sb);
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(&sb, "((size_t)");
                    mb_strbuf_push_u64(&sb, e->resolved_array_len);
                    mb_strbuf_push_cstr(&sb, "ULL)");
                } else {
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, ").len)");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            /* Raw pointer & slice pointer built-in methods */
            if (e->rt_method == MB_RT_SLICE_AS_PTR || e->rt_method == MB_RT_SLICE_AS_MUT_PTR) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")((");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ").ptr))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_IS_NULL) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ") == NULL)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_ADD || e->rt_method == MB_RT_PTR_SUB) {
                MbStr off = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_PTR_ADD ? ") + (" : ") - (");
                mb_strbuf_push_str(&sb, off);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_READ) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "(*(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_WRITE) {
                MbStr val = emit_expr(em, e->args[0]);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "(*(");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ")) = ");
                mb_strbuf_push_str(em->out, val);
                mb_strbuf_push_cstr(em->out, ";\n");
                return mb_str_empty();
            }

            /* Built-in MbBumpAlloc runtime methods */
            if (e->rt_method != MB_RT_NONE) {
                const char *rt_fn = "MbBumpAlloc__used";
                MbStr arg0 = mb_str_empty();
                if (e->arg_count == 1u) {
                    arg0 = emit_expr(em, e->args[0]);
                }
                switch (e->rt_method) {
                    case MB_RT_BUMP_ALLOC_U8:  rt_fn = "MbBumpAlloc__alloc_u8"; break;
                    case MB_RT_BUMP_ALLOC_U32: rt_fn = "MbBumpAlloc__alloc_u32"; break;
                    case MB_RT_BUMP_ALLOC_U64: rt_fn = "MbBumpAlloc__alloc_u64"; break;
                    case MB_RT_BUMP_ALLOC_I64: rt_fn = "MbBumpAlloc__alloc_i64"; break;
                    case MB_RT_BUMP_USED:      rt_fn = "MbBumpAlloc__used"; break;
                    case MB_RT_BUMP_FREE:      rt_fn = "MbBumpAlloc__free"; break;
                    default: break;
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, rt_fn);
                mb_strbuf_push_char(&sb, '(');
                if (!e->receiver_is_ptr) {
                    mb_strbuf_push_cstr(&sb, "&(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_char(&sb, ')');
                } else {
                    mb_strbuf_push_str(&sb, recv);
                }
                if (e->arg_count == 1u) {
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, arg0);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                if (mb_type_is_unit(e->resolved_ty)) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
                return res;
            }

            /* User inherent or trait method */
            {
                const MbItem *fn = em->prog->fns[e->resolved_fn_idx];
                MbStr *arg_strs = NULL;
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                if (e->is_method_self_ref) {
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_str(&sb, recv);
                    } else {
                        /* If recv is a non-lvalue rvalue (e.g. literal or call), hoist to temp before taking & */
                        if (e->lhs->kind != MB_EXPR_IDENT && e->lhs->kind != MB_EXPR_FIELD &&
                            e->lhs->kind != MB_EXPR_INDEX && e->lhs->kind != MB_EXPR_TUPLE_INDEX) {
                            MbStr rtmp = em_fresh_tmp(em, "_mb_rcv");
                            em_indent(em);
                            push_c_decl(em->out, e->lhs->resolved_ty, rtmp);
                            mb_strbuf_push_cstr(em->out, " = ");
                            mb_strbuf_push_str(em->out, recv);
                            mb_strbuf_push_cstr(em->out, ";\n");
                            recv = rtmp;
                        }
                        mb_strbuf_push_cstr(&sb, "&(");
                        mb_strbuf_push_str(&sb, recv);
                        mb_strbuf_push_char(&sb, ')');
                    }
                } else {
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_cstr(&sb, "(*(");
                        mb_strbuf_push_str(&sb, recv);
                        mb_strbuf_push_cstr(&sb, "))");
                    } else {
                        mb_strbuf_push_str(&sb, recv);
                    }
                }
                for (i = 0u; i < e->arg_count; i += 1u) {
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, arg_strs[i]);
                }
                for (i = 0u; i < e->resolved_using_arg_count; i += 1u) {
                    mb_strbuf_push_cstr(&sb, ", ");
                    if (e->resolved_using_args[i].take_addr) {
                        mb_strbuf_push_char(&sb, '&');
                    }
                    mb_strbuf_push_str(&sb, e->resolved_using_args[i].var_name);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                if (mb_type_is_unit(e->resolved_ty)) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
                return res;
            }
        }

        case MB_EXPR_FIELD: {
            MbStr base = emit_expr(em, e->lhs);
            mb_strbuf_init(&sb);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, base);
            mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? ")->" : ").");
            mb_strbuf_push_str(&sb, e->name);
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_INDEX: {
            MbStr base = emit_expr(em, e->lhs);
            MbStr idx = emit_expr(em, e->rhs);
            mb_strbuf_init(&sb);
            if (e->is_array_index) {
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, base);
                mb_strbuf_push_cstr(&sb, ")[mb_bounds_check((size_t)(");
                mb_strbuf_push_str(&sb, idx);
                mb_strbuf_push_cstr(&sb, "), ((size_t)");
                mb_strbuf_push_u64(&sb, e->resolved_array_len);
                mb_strbuf_push_cstr(&sb, "ULL), ");
                push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_u64(&sb, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(&sb, "u)])");
            } else {
                if (e->lhs->kind != MB_EXPR_IDENT) {
                    MbStr sl_tmp = em_fresh_tmp(em, "_mb_ixs");
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl_tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, base);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    base = sl_tmp;
                }
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, base);
                mb_strbuf_push_cstr(&sb, ").ptr[mb_bounds_check((size_t)(");
                mb_strbuf_push_str(&sb, idx);
                mb_strbuf_push_cstr(&sb, "), (");
                mb_strbuf_push_str(&sb, base);
                mb_strbuf_push_cstr(&sb, ").len, ");
                push_c_string_lit(&sb, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_u64(&sb, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(&sb, "u)])");
            }
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_STRUCT_LIT: {
            size_t i;
            if (e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
                MbStr *ordered = (MbStr *)mb_arena_alloc_array(em->arena, vd->field_count, sizeof(MbStr), 8u);
                for (i = 0u; i < e->field_count; i += 1u) {
                    size_t k;
                    MbStr fv = emit_expr(em, e->fields[i].value);
                    for (k = 0u; k < vd->field_count; k += 1u) {
                        if (mb_str_eq(vd->fields[k].name, e->fields[i].name)) {
                            ordered[k] = emit_coerce(em, fv, e->fields[i].value->resolved_ty, vd->fields[k].ty);
                            break;
                        }
                    }
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_str(&sb, en->name);
                mb_strbuf_push_cstr(&sb, "__make_");
                mb_strbuf_push_str(&sb, vd->name);
                mb_strbuf_push_char(&sb, '(');
                for (i = 0u; i < vd->field_count; i += 1u) {
                    if (i > 0u) { mb_strbuf_push_cstr(&sb, ", "); }
                    mb_strbuf_push_str(&sb, ordered[i]);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            {
                const MbItem *st = em->prog->structs[e->resolved_struct_idx];
                MbStr tmp = em_fresh_tmp(em, "_mb_st");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                for (i = 0u; i < e->field_count; i += 1u) {
                    size_t k;
                    const MbType *fty = NULL;
                    MbStr fv = emit_expr(em, e->fields[i].value);
                    for (k = 0u; k < st->field_count; k += 1u) {
                        if (mb_str_eq(st->fields[k].name, e->fields[i].name)) {
                            fty = st->fields[k].ty;
                            break;
                        }
                    }
                    fv = emit_coerce(em, fv, e->fields[i].value->resolved_ty, fty);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '.');
                    mb_strbuf_push_str(em->out, e->fields[i].name);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, fv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                return tmp;
            }
        }

        case MB_EXPR_ARRAY_LIT: {
            MbStr tmp = em_fresh_tmp(em, "_mb_arr");
            em_indent(em);
            push_c_decl(em->out, e->resolved_ty, tmp);
            mb_strbuf_push_cstr(em->out, ";\n");
            if (e->is_array_repeat) {
                MbStr iv = emit_expr(em, e->lhs);
                MbStr idx = em_fresh_tmp(em, "_mb_i");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_u64(em->out, e->repeat_count);
                mb_strbuf_push_cstr(em->out, "u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_char(em->out, '[');
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, "; }\n");
            } else {
                size_t k;
                for (k = 0u; k < e->elem_count; k += 1u) {
                    MbStr ev = emit_expr(em, e->elems[k]);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_u64(em->out, (uint64_t)k);
                    mb_strbuf_push_cstr(em->out, "u] = ");
                    mb_strbuf_push_str(em->out, ev);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            }
            return tmp;
        }

        case MB_EXPR_BLOCK: {
            bool has_res = !mb_type_is_unit(e->resolved_ty);
            MbStr tmp = mb_str_empty();
            if (has_res) {
                tmp = em_fresh_tmp(em, "_mb_blk");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "{\n");
            em->indent += 1u;
            emit_block_body(em, e, tmp, e->resolved_ty);
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            return tmp;
        }

        case MB_EXPR_IF: {
            bool has_res = !mb_type_is_unit(e->resolved_ty) && e->else_branch != NULL;
            MbStr tmp = mb_str_empty();
            MbStr cv = emit_expr(em, e->cond);
            if (has_res) {
                tmp = em_fresh_tmp(em, "_mb_if");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "if ((bool)(");
            mb_strbuf_push_str(em->out, cv);
            mb_strbuf_push_cstr(em->out, ")) {\n");
            em->indent += 1u;
            emit_block_body(em, e->then_branch, tmp, e->resolved_ty);
            em->indent -= 1u;
            if (e->else_branch != NULL) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "} else {\n");
                em->indent += 1u;
                if (e->else_branch->kind == MB_EXPR_BLOCK) {
                    emit_block_body(em, e->else_branch, tmp, e->resolved_ty);
                } else {
                    MbStr ev = emit_expr(em, e->else_branch);
                    if (has_res && ev.len > 0u) {
                        ev = emit_coerce(em, ev, e->else_branch->resolved_ty, e->resolved_ty);
                        em_indent(em);
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, ev);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                }
                em->indent -= 1u;
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            return tmp;
        }

        case MB_EXPR_WHILE: {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "for (;;) {\n");
            em->indent += 1u;
            {
                MbStr cv = emit_expr(em, e->cond);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (!(");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ")) { break; }\n");
            }
            emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            return mb_str_empty();
        }

        case MB_EXPR_FOR: {
            const MbPat *bind_pat = (e->for_pat->kind == MB_PAT_REF) ? e->for_pat->inner : e->for_pat;
            if (e->for_is_range) {
                MbStr sv = emit_expr(em, e->cond->lhs);
                MbStr ev = emit_expr(em, e->cond->rhs);
                MbStr s_var = em_fresh_tmp(em, "_mb_rs");
                MbStr e_var = em_fresh_tmp(em, "_mb_re");
                MbStr cur_var = em_fresh_tmp(em, "_mb_rc");
                MbPrimKind pk = (e->for_elem_ty != NULL && e->for_elem_ty->kind == MB_TY_PRIM)
                                    ? e->for_elem_ty->prim
                                    : MB_PRIM_I64;
                MbStr one_lit;
                MbStr inc_expr;

                mb_strbuf_init(&sb);
                push_int_lit_typed(&sb, 1u, pk);
                one_lit = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                inc_expr = emit_checked_binop(em, MB_BIN_ADD, cur_var, one_lit, e->for_elem_ty, e->span);

                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, s_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, e_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, ev);
                mb_strbuf_push_cstr(em->out, ";\n");

                if (e->cond->range_inclusive) {
                    MbStr first_var = em_fresh_tmp(em, "_mb_rf");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, " <= ");
                    mb_strbuf_push_str(em->out, e_var);
                    mb_strbuf_push_cstr(em->out, ") {\n");
                    em->indent += 1u;
                    em_indent(em);
                    push_c_decl(em->out, e->for_elem_ty, cur_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, first_var);
                    mb_strbuf_push_cstr(em->out, " = true;\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (;;) {\n");
                    em->indent += 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (!");
                    mb_strbuf_push_str(em->out, first_var);
                    mb_strbuf_push_cstr(em->out, ") { if (");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " == ");
                    mb_strbuf_push_str(em->out, e_var);
                    mb_strbuf_push_cstr(em->out, ") { break; } ");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, inc_expr);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, first_var);
                    mb_strbuf_push_cstr(em->out, " = false;\n");
                    emit_bind_pat(em, bind_pat, cur_var);
                    emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                    em->indent -= 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                    em->indent -= 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (");
                    push_c_decl(em->out, e->for_elem_ty, cur_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, e_var);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, inc_expr);
                    mb_strbuf_push_cstr(em->out, ") {\n");
                    em->indent += 1u;
                    emit_bind_pat(em, bind_pat, cur_var);
                    emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                    em->indent -= 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                }
                return mb_str_empty();
            }

            /* Slice or fixed array iteration */
            {
                MbStr iv = emit_expr(em, e->cond);
                MbStr idx_var = em_fresh_tmp(em, "_mb_fi");
                MbStr sl_var = iv;
                MbStr elem_expr;

                if (!e->for_is_array) {
                    sl_var = em_fresh_tmp(em, "_mb_fsl");
                    em_indent(em);
                    push_c_decl(em->out, e->cond->resolved_ty, sl_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, iv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }

                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx_var);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx_var);
                mb_strbuf_push_cstr(em->out, " < ");
                if (e->for_is_array) {
                    mb_strbuf_push_cstr(em->out, "((size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "ULL)");
                } else {
                    mb_strbuf_push_str(em->out, sl_var);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, idx_var);
                mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                em->indent += 1u;

                mb_strbuf_init(&sb);
                if (!e->for_bind_by_val) {
                    mb_strbuf_push_cstr(&sb, "&(");
                }
                if (e->for_is_array) {
                    mb_strbuf_push_str(&sb, sl_var);
                    mb_strbuf_push_char(&sb, '[');
                    mb_strbuf_push_str(&sb, idx_var);
                    mb_strbuf_push_char(&sb, ']');
                } else {
                    mb_strbuf_push_str(&sb, sl_var);
                    mb_strbuf_push_cstr(&sb, ".ptr[");
                    mb_strbuf_push_str(&sb, idx_var);
                    mb_strbuf_push_char(&sb, ']');
                }
                if (!e->for_bind_by_val) {
                    mb_strbuf_push_char(&sb, ')');
                }
                elem_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);

                emit_bind_pat(em, bind_pat, elem_expr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }
        }

        case MB_EXPR_LOOP: {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "for (;;) {\n");
            em->indent += 1u;
            emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            return mb_str_empty();
        }

        case MB_EXPR_MATCH:
            return emit_match_expr(em, e);

        case MB_EXPR_BREAK:
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "break;\n");
            return mb_str_empty();

        case MB_EXPR_CONTINUE:
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "continue;\n");
            return mb_str_empty();

        case MB_EXPR_RETURN: {
            if (e->lhs != NULL && !mb_type_is_unit(e->lhs->resolved_ty)) {
                MbStr rv = emit_expr(em, e->lhs);
                if (em->cur_fn != NULL) {
                    rv = emit_coerce(em, rv, e->lhs->resolved_ty, em->cur_fn->ret_ty);
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "return ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
            } else {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "return;\n");
            }
            return mb_str_empty();
        }

        case MB_EXPR_PRINT:
            emit_print_stmt(em, e);
            return mb_str_empty();
    }

    em_error(em, e->span, "unhandled expression kind in C99 emitter");
    return mb_str_empty();
}

static void emit_const_expr(MbEmitter *em, const MbExpr *e) {
    if (e->kind == MB_EXPR_INT) {
        MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                            ? e->resolved_ty->prim
                            : MB_PRIM_I64;
        push_int_lit_typed(em->out, e->int_val, pk);
        return;
    }
    if (e->kind == MB_EXPR_BOOL) {
        mb_strbuf_push_cstr(em->out, e->bool_val ? "true" : "false");
        return;
    }
    if (e->kind == MB_EXPR_CHAR) {
        push_int_lit_typed(em->out, (uint64_t)e->char_val, MB_PRIM_U8);
        return;
    }
    if (e->kind == MB_EXPR_STR) {
        mb_strbuf_push_cstr(em->out, "{ ");
        push_c_string_lit(em->out, e->str_val);
        mb_strbuf_push_cstr(em->out, ", ");
        mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
        mb_strbuf_push_cstr(em->out, "u }");
        return;
    }
    if (e->kind == MB_EXPR_IDENT) {
        size_t ci;
        MbStr target = (e->resolved_ident_c_name.len > 0u) ? e->resolved_ident_c_name : e->name;
        for (ci = 0u; ci < em->prog->const_count; ci += 1u) {
            const MbItem *c = em->prog->consts[ci];
            if (mb_str_eq(c->name, target) && c->has_resolved_const_int) {
                MbPrimKind pk = (c->const_ty != NULL && c->const_ty->kind == MB_TY_PRIM)
                                    ? c->const_ty->prim
                                    : MB_PRIM_I64;
                push_int_lit_typed(em->out, c->resolved_const_u64, pk);
                return;
            }
        }
        mb_strbuf_push_str(em->out, target);
        return;
    }
    if (e->kind == MB_EXPR_CAST) {
        const MbType *src = e->lhs->resolved_ty;
        const MbType *dst = e->resolved_ty;
        bool src_ptr = (src != NULL && (src->kind == MB_TY_RAW_PTR || src->kind == MB_TY_REF));
        bool dst_ptr = (dst != NULL && dst->kind == MB_TY_RAW_PTR);
        mb_strbuf_push_cstr(em->out, "((");
        push_c_type(em->out, dst);
        mb_strbuf_push_cstr(em->out, ")");
        if (src_ptr != dst_ptr) {
            mb_strbuf_push_cstr(em->out, "(uintptr_t)");
        }
        mb_strbuf_push_char(em->out, '(');
        emit_const_expr(em, e->lhs);
        mb_strbuf_push_cstr(em->out, "))");
        return;
    }
    if (e->kind == MB_EXPR_UNARY && e->un_op == MB_UN_NEG && e->lhs->kind == MB_EXPR_INT) {
        if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
            e->resolved_ty->prim == MB_PRIM_I64 &&
            e->lhs->int_val == (uint64_t)INT64_MAX + 1u) {
            mb_strbuf_push_cstr(em->out, "INT64_MIN");
            return;
        }
        mb_strbuf_push_cstr(em->out, "((");
        push_c_type(em->out, e->resolved_ty);
        mb_strbuf_push_cstr(em->out, ")(-");
        emit_const_expr(em, e->lhs);
        mb_strbuf_push_cstr(em->out, "))");
        return;
    }
    if (e->kind == MB_EXPR_BINARY) {
        const char *op = "+";
        switch (e->bin_op) {
            case MB_BIN_ADD: op = "+"; break;
            case MB_BIN_SUB: op = "-"; break;
            case MB_BIN_MUL: op = "*"; break;
            case MB_BIN_DIV: op = "/"; break;
            case MB_BIN_REM: op = "%"; break;
            default:
                em_error(em, e->span, "unsupported operator in const initializer");
                return;
        }
        mb_strbuf_push_cstr(em->out, "((");
        push_c_type(em->out, e->resolved_ty);
        mb_strbuf_push_cstr(em->out, ")(");
        emit_const_expr(em, e->lhs);
        mb_strbuf_push_char(em->out, ' ');
        mb_strbuf_push_cstr(em->out, op);
        mb_strbuf_push_char(em->out, ' ');
        emit_const_expr(em, e->rhs);
        mb_strbuf_push_cstr(em->out, "))");
        return;
    }
    em_error(em, e->span, "unsupported const initializer expression");
}

static void emit_fn_sig(MbEmitter *em, const MbItem *fn) {
    size_t i;
    bool need_comma = false;
    bool has_any_param = (fn->self_kind != MB_SELF_NONE) || (fn->param_count > 0u) || (fn->using_count > 0u);

    mb_strbuf_push_cstr(em->out, "static inline ");
    push_c_type(em->out, fn->ret_ty);
    mb_strbuf_push_char(em->out, ' ');
    push_fn_c_name(em->out, fn);
    mb_strbuf_push_char(em->out, '(');

    if (!has_any_param) {
        mb_strbuf_push_cstr(em->out, "void)");
        return;
    }

    if (fn->self_kind != MB_SELF_NONE) {
        if (fn->self_kind == MB_SELF_REF) {
            mb_strbuf_push_cstr(em->out, "const ");
            if (fn->impl_target_ty != NULL) {
                push_c_type(em->out, fn->impl_target_ty);
            } else {
                mb_strbuf_push_str(em->out, fn->impl_type);
            }
            mb_strbuf_push_cstr(em->out, " *self");
        } else if (fn->self_kind == MB_SELF_REF_MUT) {
            if (fn->impl_target_ty != NULL) {
                push_c_type(em->out, fn->impl_target_ty);
            } else {
                mb_strbuf_push_str(em->out, fn->impl_type);
            }
            mb_strbuf_push_cstr(em->out, " *self");
        } else {
            if (fn->impl_target_ty != NULL) {
                push_c_type(em->out, fn->impl_target_ty);
            } else {
                mb_strbuf_push_str(em->out, fn->impl_type);
            }
            mb_strbuf_push_cstr(em->out, " self");
        }
        need_comma = true;
    }

    for (i = 0u; i < fn->param_count; i += 1u) {
        if (need_comma) { mb_strbuf_push_cstr(em->out, ", "); }
        push_c_decl(em->out, fn->params[i].ty, fn->params[i].name);
        need_comma = true;
    }

    for (i = 0u; i < fn->using_count; i += 1u) {
        if (need_comma) { mb_strbuf_push_cstr(em->out, ", "); }
        push_c_decl(em->out, fn->usings[i].ty, fn->usings[i].name);
        need_comma = true;
    }

    mb_strbuf_push_char(em->out, ')');
}

/* Topological emission of struct & enum value-type definitions */
static void emit_type_def_deps(
    const MbResolvedProgram *prog,
    MbStrBuf *out_c,
    const MbType *ty,
    uint8_t *struct_state,
    uint8_t *enum_state
);

static void emit_struct_def_topo(
    const MbResolvedProgram *prog,
    MbStrBuf *out_c,
    size_t idx,
    uint8_t *struct_state,
    uint8_t *enum_state
) {
    const MbItem *st = prog->structs[idx];
    size_t j;
    if (struct_state[idx] != 0u) {
        return;
    }
    struct_state[idx] = 1u; /* visiting */
    for (j = 0u; j < st->field_count; j += 1u) {
        emit_type_def_deps(prog, out_c, st->fields[j].ty, struct_state, enum_state);
    }
    struct_state[idx] = 2u; /* emitted */

    mb_strbuf_push_cstr(out_c, "struct ");
    mb_strbuf_push_str(out_c, st->name);
    mb_strbuf_push_cstr(out_c, " {\n");
    if (st->field_count == 0u) {
        mb_strbuf_push_cstr(out_c, "    uint8_t _empty;\n");
    } else {
        for (j = 0u; j < st->field_count; j += 1u) {
            mb_strbuf_push_cstr(out_c, "    ");
            push_c_decl(out_c, st->fields[j].ty, st->fields[j].name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
    }
    mb_strbuf_push_cstr(out_c, "};\n");
}

static void emit_enum_def_topo(
    const MbResolvedProgram *prog,
    MbStrBuf *out_c,
    size_t idx,
    uint8_t *struct_state,
    uint8_t *enum_state
) {
    const MbItem *en = prog->enums[idx];
    size_t j;
    if (enum_state[idx] != 0u) {
        return;
    }
    enum_state[idx] = 1u;
    for (j = 0u; j < en->variant_count; j += 1u) {
        const MbVariantDecl *vd = &en->variants[j];
        size_t k;
        if (vd->kind == MB_VAR_TUPLE) {
            for (k = 0u; k < vd->tuple_count; k += 1u) {
                emit_type_def_deps(prog, out_c, vd->tuple_tys[k], struct_state, enum_state);
            }
        } else if (vd->kind == MB_VAR_STRUCT) {
            for (k = 0u; k < vd->field_count; k += 1u) {
                emit_type_def_deps(prog, out_c, vd->fields[k].ty, struct_state, enum_state);
            }
        }
    }
    enum_state[idx] = 2u;

    mb_strbuf_push_cstr(out_c, "struct ");
    mb_strbuf_push_str(out_c, en->name);
    mb_strbuf_push_cstr(out_c, " {\n    uint32_t tag;\n    union {\n        uint8_t _empty;\n");
    for (j = 0u; j < en->variant_count; j += 1u) {
        const MbVariantDecl *vd = &en->variants[j];
        size_t k;
        if (vd->kind == MB_VAR_TUPLE && vd->tuple_count > 0u) {
            mb_strbuf_push_cstr(out_c, "        struct {\n");
            for (k = 0u; k < vd->tuple_count; k += 1u) {
                MbStrBuf fn_sb;
                mb_strbuf_init(&fn_sb);
                mb_strbuf_push_char(&fn_sb, '_');
                mb_strbuf_push_u64(&fn_sb, (uint64_t)k);
                mb_strbuf_push_cstr(out_c, "            ");
                push_c_decl(out_c, vd->tuple_tys[k], mb_strbuf_as_str(&fn_sb));
                mb_strbuf_push_cstr(out_c, ";\n");
                mb_strbuf_free(&fn_sb);
            }
            mb_strbuf_push_cstr(out_c, "        } ");
            mb_strbuf_push_str(out_c, vd->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        } else if (vd->kind == MB_VAR_STRUCT && vd->field_count > 0u) {
            mb_strbuf_push_cstr(out_c, "        struct {\n");
            for (k = 0u; k < vd->field_count; k += 1u) {
                mb_strbuf_push_cstr(out_c, "            ");
                push_c_decl(out_c, vd->fields[k].ty, vd->fields[k].name);
                mb_strbuf_push_cstr(out_c, ";\n");
            }
            mb_strbuf_push_cstr(out_c, "        } ");
            mb_strbuf_push_str(out_c, vd->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
    }
    mb_strbuf_push_cstr(out_c, "    } data;\n};\n");
}

static void emit_type_def_deps(
    const MbResolvedProgram *prog,
    MbStrBuf *out_c,
    const MbType *ty,
    uint8_t *struct_state,
    uint8_t *enum_state
) {
    if (ty == NULL) {
        return;
    }
    if (ty->kind == MB_TY_ARRAY) {
        emit_type_def_deps(prog, out_c, ty->inner, struct_state, enum_state);
        return;
    }
    if (ty->kind == MB_TY_TUPLE && ty->resolved_sym_idx >= 0) {
        emit_struct_def_topo(prog, out_c, (size_t)ty->resolved_sym_idx, struct_state, enum_state);
        return;
    }
    if (ty->kind == MB_TY_NAMED && ty->resolved_sym_idx >= 0) {
        if (ty->is_enum_ty) {
            emit_enum_def_topo(prog, out_c, (size_t)ty->resolved_sym_idx, struct_state, enum_state);
        } else {
            emit_struct_def_topo(prog, out_c, (size_t)ty->resolved_sym_idx, struct_state, enum_state);
        }
    }
}

bool mb_emit_c99(
    MbArena *arena,
    const MbResolvedProgram *prog,
    const char *rt_header,
    MbStrBuf *out_c,
    FILE *err_out
) {
    MbEmitter em;
    uint8_t *struct_state = NULL;
    uint8_t *enum_state = NULL;
    size_t i;

    if (arena == NULL || prog == NULL || out_c == NULL) {
        return false;
    }

    memset(&em, 0, sizeof(em));
    em.arena = arena;
    em.prog = prog;
    em.filename = (prog->mod != NULL) ? prog->mod->filename : "<input>";
    em.out = out_c;
    em.err_out = err_out;

    mb_strbuf_push_cstr(out_c, "/* Generated by mblaze (Stage-0 Core-Blaze -> ISO C99 transpiler) */\n");
    mb_strbuf_push_cstr(out_c, "#include ");
    push_c_string_lit(out_c, mb_str_from_cstr(rt_header != NULL ? rt_header : "mblaze_rt.h"));
    mb_strbuf_push_cstr(out_c, "\n\n");

    /* 1. Forward struct & enum typedefs + slice typedefs */
    for (i = 0u; i < prog->struct_count; i += 1u) {
        mb_strbuf_push_cstr(out_c, "typedef struct ");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_char(out_c, ' ');
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
        mb_strbuf_push_cstr(out_c, "typedef struct MbSlice_");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, " { ");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSlice_");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
        mb_strbuf_push_cstr(out_c, "typedef struct MbSliceConst_");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, " { const ");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSliceConst_");
        mb_strbuf_push_str(out_c, prog->structs[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->enum_count; i += 1u) {
        mb_strbuf_push_cstr(out_c, "typedef struct ");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_char(out_c, ' ');
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
        mb_strbuf_push_cstr(out_c, "typedef struct MbSlice_");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, " { ");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSlice_");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
        mb_strbuf_push_cstr(out_c, "typedef struct MbSliceConst_");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, " { const ");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSliceConst_");
        mb_strbuf_push_str(out_c, prog->enums[i]->name);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    if (prog->struct_count > 0u || prog->enum_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 2. Enum tag definitions */
    for (i = 0u; i < prog->enum_count; i += 1u) {
        const MbItem *en = prog->enums[i];
        size_t j;
        mb_strbuf_push_cstr(out_c, "typedef enum ");
        mb_strbuf_push_str(out_c, en->name);
        mb_strbuf_push_cstr(out_c, "__Tag {\n");
        if (en->variant_count == 0u) {
            mb_strbuf_push_cstr(out_c, "    ");
            mb_strbuf_push_str(out_c, en->name);
            mb_strbuf_push_cstr(out_c, "__TAG_EMPTY = 0\n");
        } else {
            for (j = 0u; j < en->variant_count; j += 1u) {
                mb_strbuf_push_cstr(out_c, "    ");
                mb_strbuf_push_str(out_c, en->name);
                mb_strbuf_push_cstr(out_c, "__TAG_");
                mb_strbuf_push_str(out_c, en->variants[j].name);
                mb_strbuf_push_cstr(out_c, " = ");
                mb_strbuf_push_u64(out_c, (uint64_t)j);
                if (j + 1u < en->variant_count) { mb_strbuf_push_char(out_c, ','); }
                mb_strbuf_push_char(out_c, '\n');
            }
        }
        mb_strbuf_push_cstr(out_c, "} ");
        mb_strbuf_push_str(out_c, en->name);
        mb_strbuf_push_cstr(out_c, "__Tag;\n\n");
    }

    /* 3. Topologically ordered struct & enum definitions */
    if (prog->struct_count > 0u) {
        struct_state = (uint8_t *)mb_arena_alloc_array(arena, prog->struct_count, sizeof(uint8_t), 1u);
    }
    if (prog->enum_count > 0u) {
        enum_state = (uint8_t *)mb_arena_alloc_array(arena, prog->enum_count, sizeof(uint8_t), 1u);
    }
    for (i = 0u; i < prog->struct_count; i += 1u) {
        emit_struct_def_topo(prog, out_c, i, struct_state, enum_state);
    }
    for (i = 0u; i < prog->enum_count; i += 1u) {
        emit_enum_def_topo(prog, out_c, i, struct_state, enum_state);
    }
    if (prog->struct_count > 0u || prog->enum_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 4. Enum constructor helpers */
    for (i = 0u; i < prog->enum_count; i += 1u) {
        const MbItem *en = prog->enums[i];
        size_t j;
        for (j = 0u; j < en->variant_count; j += 1u) {
            const MbVariantDecl *vd = &en->variants[j];
            size_t k;
            mb_strbuf_push_cstr(out_c, "static inline ");
            mb_strbuf_push_str(out_c, en->name);
            mb_strbuf_push_char(out_c, ' ');
            mb_strbuf_push_str(out_c, en->name);
            mb_strbuf_push_cstr(out_c, "__make_");
            mb_strbuf_push_str(out_c, vd->name);
            mb_strbuf_push_char(out_c, '(');
            if (vd->kind == MB_VAR_TUPLE && vd->tuple_count > 0u) {
                for (k = 0u; k < vd->tuple_count; k += 1u) {
                    MbStrBuf pname;
                    if (k > 0u) { mb_strbuf_push_cstr(out_c, ", "); }
                    mb_strbuf_init(&pname);
                    mb_strbuf_push_char(&pname, '_');
                    mb_strbuf_push_u64(&pname, (uint64_t)k);
                    push_c_decl(out_c, vd->tuple_tys[k], mb_strbuf_as_str(&pname));
                    mb_strbuf_free(&pname);
                }
            } else if (vd->kind == MB_VAR_STRUCT && vd->field_count > 0u) {
                for (k = 0u; k < vd->field_count; k += 1u) {
                    if (k > 0u) { mb_strbuf_push_cstr(out_c, ", "); }
                    push_c_decl(out_c, vd->fields[k].ty, vd->fields[k].name);
                }
            } else {
                mb_strbuf_push_cstr(out_c, "void");
            }
            mb_strbuf_push_cstr(out_c, ") {\n    ");
            mb_strbuf_push_str(out_c, en->name);
            mb_strbuf_push_cstr(out_c, " _v;\n    memset(&_v, 0, sizeof(_v));\n    _v.tag = (uint32_t)");
            mb_strbuf_push_str(out_c, en->name);
            mb_strbuf_push_cstr(out_c, "__TAG_");
            mb_strbuf_push_str(out_c, vd->name);
            mb_strbuf_push_cstr(out_c, ";\n");
            if (vd->kind == MB_VAR_TUPLE && vd->tuple_count > 0u) {
                for (k = 0u; k < vd->tuple_count; k += 1u) {
                    mb_strbuf_push_cstr(out_c, "    _v.data.");
                    mb_strbuf_push_str(out_c, vd->name);
                    mb_strbuf_push_cstr(out_c, "._");
                    mb_strbuf_push_u64(out_c, (uint64_t)k);
                    mb_strbuf_push_cstr(out_c, " = _");
                    mb_strbuf_push_u64(out_c, (uint64_t)k);
                    mb_strbuf_push_cstr(out_c, ";\n");
                }
            } else if (vd->kind == MB_VAR_STRUCT && vd->field_count > 0u) {
                for (k = 0u; k < vd->field_count; k += 1u) {
                    mb_strbuf_push_cstr(out_c, "    _v.data.");
                    mb_strbuf_push_str(out_c, vd->name);
                    mb_strbuf_push_char(out_c, '.');
                    mb_strbuf_push_str(out_c, vd->fields[k].name);
                    mb_strbuf_push_cstr(out_c, " = ");
                    mb_strbuf_push_str(out_c, vd->fields[k].name);
                    mb_strbuf_push_cstr(out_c, ";\n");
                }
            }
            mb_strbuf_push_cstr(out_c, "    return _v;\n}\n\n");
        }
    }

    /* 5. Constants & Statics */
    for (i = 0u; i < prog->const_count; i += 1u) {
        const MbItem *c = prog->consts[i];
        mb_strbuf_push_cstr(out_c, "static const ");
        push_c_decl(out_c, c->const_ty, c->name);
        mb_strbuf_push_cstr(out_c, " = ");
        if (c->has_resolved_const_int && c->const_ty != NULL && c->const_ty->kind == MB_TY_PRIM) {
            push_int_lit_typed(out_c, c->resolved_const_u64, c->const_ty->prim);
        } else {
            emit_const_expr(&em, c->const_val);
        }
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->static_count; i += 1u) {
        const MbItem *s = prog->statics[i];
        mb_strbuf_push_cstr(out_c, s->is_mut ? "static " : "static const ");
        push_c_decl(out_c, s->const_ty, s->name);
        mb_strbuf_push_cstr(out_c, " = ");
        emit_const_expr(&em, s->const_val);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    if (prog->const_count > 0u || prog->static_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 6. Forward declarations for all functions, methods, and closures */
    for (i = 0u; i < prog->fn_count; i += 1u) {
        emit_fn_sig(&em, prog->fns[i]);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    if (prog->fn_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 7. Function and method definitions */
    for (i = 0u; i < prog->fn_count; i += 1u) {
        const MbItem *fn = prog->fns[i];
        size_t j;
        em.cur_fn = fn;
        em.next_tmp = 0u;
        emit_fn_sig(&em, fn);
        mb_strbuf_push_cstr(out_c, " {\n");
        em.indent = 1u;

        if (fn->self_kind != MB_SELF_NONE) {
            em_indent(&em);
            mb_strbuf_push_cstr(out_c, "(void)self;\n");
        }
        for (j = 0u; j < fn->param_count; j += 1u) {
            em_indent(&em);
            mb_strbuf_push_cstr(out_c, "(void)");
            mb_strbuf_push_str(out_c, fn->params[j].name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        for (j = 0u; j < fn->using_count; j += 1u) {
            em_indent(&em);
            mb_strbuf_push_cstr(out_c, "(void)");
            mb_strbuf_push_str(out_c, fn->usings[j].name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }

        for (j = 0u; j < fn->body->stmt_count; j += 1u) {
            emit_stmt(&em, fn->body->stmts[j]);
        }
        if (fn->body->tail != NULL) {
            MbStr tv = emit_expr(&em, fn->body->tail);
            if (!mb_type_is_unit(fn->ret_ty)) {
                if (tv.len > 0u) {
                    tv = emit_coerce(&em, tv, fn->body->tail->resolved_ty, fn->ret_ty);
                    em_indent(&em);
                    mb_strbuf_push_cstr(out_c, "return ");
                    mb_strbuf_push_str(out_c, tv);
                    mb_strbuf_push_cstr(out_c, ";\n");
                }
            } else if (tv.len > 0u && !mb_type_is_unit(fn->body->tail->resolved_ty)) {
                em_indent(&em);
                mb_strbuf_push_cstr(out_c, "(void)(");
                mb_strbuf_push_str(out_c, tv);
                mb_strbuf_push_cstr(out_c, ");\n");
            }
        }

        em.indent = 0u;
        mb_strbuf_push_cstr(out_c, "}\n\n");
    }

    /* 8. C entry point wrapper if fn main() exists */
    if (prog->main_fn_idx >= 0) {
        const MbItem *mfn = prog->fns[prog->main_fn_idx];
        mb_strbuf_push_cstr(out_c, "int main(void) {\n");
        for (i = 0u; i < prog->const_count; i += 1u) {
            mb_strbuf_push_cstr(out_c, "    (void)");
            mb_strbuf_push_str(out_c, prog->consts[i]->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        for (i = 0u; i < prog->static_count; i += 1u) {
            mb_strbuf_push_cstr(out_c, "    (void)");
            mb_strbuf_push_str(out_c, prog->statics[i]->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        if (mb_type_is_unit(mfn->ret_ty)) {
            mb_strbuf_push_cstr(out_c, "    mb_fn_main();\n");
            mb_strbuf_push_cstr(out_c, "    return 0;\n");
        } else {
            mb_strbuf_push_cstr(out_c, "    return (int)mb_fn_main();\n");
        }
        mb_strbuf_push_cstr(out_c, "}\n");
    }

    return !em.had_error;
}
