#include "emit_c99.h"
#include "clone.h"
#include "const_eval.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbLabelFrame {
    MbStr label;
    uint32_t id;
    MbStr result_var;
    const MbType *result_ty;
    bool used_brk;
    bool used_cnt;
    bool is_loop;
} MbLabelFrame;

typedef struct MbEmitter {
    MbArena *arena;
    const MbResolvedProgram *prog;
    const MbItem *cur_fn;
    const char *filename;
    MbStrBuf *out;
    FILE *err_out;
    uint32_t indent;
    uint32_t next_tmp;
    MbLabelFrame label_stack[32];
    size_t label_depth;
    bool had_error;
    bool is_lib;
} MbEmitter;

static MbLabelFrame *em_push_label(MbEmitter *em, MbStr label, bool is_loop, MbStr res_var, const MbType *res_ty) {
    MbLabelFrame *f;
    if (em->label_depth >= 32u) {
        return NULL;
    }
    f = &em->label_stack[em->label_depth];
    em->label_depth += 1u;
    f->label = label;
    f->id = em->next_tmp;
    em->next_tmp += 1u;
    f->result_var = res_var;
    f->result_ty = res_ty;
    f->used_brk = false;
    f->used_cnt = false;
    f->is_loop = is_loop;
    return f;
}

static MbLabelFrame *em_find_label(MbEmitter *em, MbStr label) {
    size_t i = em->label_depth;
    while (i > 0u) {
        i -= 1u;
        if (label.len == 0u) {
            if (em->label_stack[i].is_loop) {
                return &em->label_stack[i];
            }
        } else if (mb_str_eq(em->label_stack[i].label, label)) {
            return &em->label_stack[i];
        }
    }
    return NULL;
}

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
        case MB_PRIM_NEVER: return "void";
        case MB_PRIM_BOOL:  return "bool";
        case MB_PRIM_U8:    return "uint8_t";
        case MB_PRIM_CHAR:  return "uint32_t";
        case MB_PRIM_U16:   return "uint16_t";
        case MB_PRIM_U32:   return "uint32_t";
        case MB_PRIM_U64:   return "uint64_t";
        case MB_PRIM_U128:  return "MbU128";
        case MB_PRIM_USIZE: return "size_t";
        case MB_PRIM_I8:    return "int8_t";
        case MB_PRIM_I16:   return "int16_t";
        case MB_PRIM_I32:   return "int32_t";
        case MB_PRIM_I64:   return "int64_t";
        case MB_PRIM_I128:  return "MbI128";
        case MB_PRIM_ISIZE: return "ptrdiff_t";
        case MB_PRIM_F32:   return "float";
        case MB_PRIM_F64:   return "double";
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
        case MB_TY_CONST_VAL:
            mb_strbuf_push_cstr(sb, ty->const_is_bool ? "bool" : "size_t");
            return;
        case MB_TY_REF:
            if (ty->inner != NULL && ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) {
                mb_strbuf_push_cstr(sb, "MbStrSlice");
                return;
            }
            if (ty->inner != NULL && ty->inner->is_dst_struct) {
                push_c_type(sb, ty->inner);
                return;
            }
            if (ty->inner != NULL && ty->inner->kind == MB_TY_DYN_TRAIT) {
                mb_strbuf_push_cstr(sb, "MbDyn_");
                mb_strbuf_push_str(sb, ty->inner->name);
                return;
            }
            if (ty->inner != NULL && (ty->inner->kind == MB_TY_REF || ty->inner->kind == MB_TY_RAW_PTR)) {
                push_c_type(sb, ty->inner);
                mb_strbuf_push_cstr(sb, ty->is_mut ? " *" : " const *");
                return;
            }
            if (!ty->is_mut) {
                mb_strbuf_push_cstr(sb, "const ");
            }
            push_c_type(sb, ty->inner);
            mb_strbuf_push_cstr(sb, " *");
            return;
        case MB_TY_DYN_TRAIT:
            mb_strbuf_push_cstr(sb, "MbDyn_");
            mb_strbuf_push_str(sb, ty->name);
            return;
        case MB_TY_FN_PTR:
            mb_strbuf_push_cstr(sb, "void *");
            return;
        case MB_TY_ASSOC_PROJ:
        case MB_TY_IMPL_TRAIT:
            mb_strbuf_push_cstr(sb, "void");
            return;
        case MB_TY_RAW_PTR:
            if (ty->inner != NULL && ty->inner->kind == MB_TY_DYN_TRAIT) {
                mb_strbuf_push_cstr(sb, "MbDyn_");
                mb_strbuf_push_str(sb, ty->inner->name);
                return;
            }
            if (ty->inner != NULL && ty->inner->is_dst_struct) {
                push_c_type(sb, ty->inner);
                return;
            }
            if (ty->inner != NULL && ty->inner->kind == MB_TY_SLICE && ty->inner->is_unsized_slice) {
                MbType sl = *ty->inner;
                sl.is_mut = ty->is_mut;
                push_c_type(sb, &sl);
                return;
            }
            if (ty->inner != NULL && ty->inner->kind == MB_TY_ARRAY) {
                const MbType *leaf = ty->inner;
                if (!ty->is_mut) { mb_strbuf_push_cstr(sb, "const "); }
                while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
                push_c_type(sb, leaf);
                mb_strbuf_push_cstr(sb, " (*)");
                for (leaf = ty->inner; leaf != NULL && leaf->kind == MB_TY_ARRAY; leaf = leaf->inner) {
                    mb_strbuf_push_char(sb, '[');
                    mb_strbuf_push_u64(sb, leaf->array_len > 0u ? leaf->array_len : 1u);
                    mb_strbuf_push_char(sb, ']');
                }
                return;
            }
            if (ty->inner != NULL && (ty->inner->kind == MB_TY_REF || ty->inner->kind == MB_TY_RAW_PTR)) {
                push_c_type(sb, ty->inner);
                mb_strbuf_push_cstr(sb, ty->is_mut ? " *" : " const *");
                return;
            }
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
            } else if (ty->inner != NULL && ty->inner->kind == MB_TY_REF &&
                       ty->inner->inner != NULL && ty->inner->inner->kind == MB_TY_PRIM &&
                       ty->inner->inner->prim == MB_PRIM_STR) {
                mb_strbuf_push_cstr(sb, "str");
            } else if (ty->inner != NULL && (ty->inner->kind == MB_TY_NAMED || ty->inner->kind == MB_TY_TUPLE)) {
                mb_strbuf_push_str(sb, ty->inner->name);
            } else if (ty->inner != NULL && (ty->inner->kind == MB_TY_ARRAY || ty->inner->kind == MB_TY_SLICE)) {
                mb_mangle_type_into(sb, ty->inner);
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
        if (ty->inner != NULL &&
            (ty->inner->is_dst_struct ||
             ty->inner->kind == MB_TY_DYN_TRAIT ||
             (ty->inner->kind == MB_TY_SLICE && ty->inner->is_unsized_slice) ||
             ty->inner->kind == MB_TY_ARRAY)) {
            return false;
        }
        return true;
    }
    if (ty->kind == MB_TY_FN_PTR) {
        return true;
    }
    if (ty->kind == MB_TY_REF &&
        !(ty->inner != NULL && ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) &&
        !(ty->inner != NULL && ty->inner->is_dst_struct) &&
        !(ty->inner != NULL && ty->inner->kind == MB_TY_DYN_TRAIT)) {
        return true;
    }
    return false;
}

static bool mb_type_is_c_void(const MbType *ty) {
    return mb_type_is_unit(ty) ||
           (ty != NULL && ty->kind == MB_TY_PRIM && ty->prim == MB_PRIM_NEVER);
}

static void push_c_val_type(MbStrBuf *sb, const MbType *ty) {
    if (mb_type_is_c_void(ty)) {
        mb_strbuf_push_cstr(sb, "uint8_t");
        return;
    }
    push_c_type(sb, ty);
}

static bool is_c99_reserved_ident(MbStr s) {
    static const char *const KWS[] = {
        "auto", "case", "char", "default", "do", "double", "float", "goto",
        "inline", "int", "long", "register", "restrict", "short", "signed",
        "sizeof", "switch", "typedef", "union", "unsigned", "void", "volatile",
        "errno"
    };
    size_t i;
    for (i = 0u; i < sizeof(KWS) / sizeof(KWS[0]); i += 1u) {
        if (mb_str_eq_cstr(s, KWS[i])) {
            return true;
        }
    }
    return false;
}

static MbStr escape_c99_ident(MbArena *arena, MbStr name) {
    if (!is_c99_reserved_ident(name)) {
        return name;
    }
    {
        MbStrBuf sb;
        MbStr res;
        mb_strbuf_init(&sb);
        mb_strbuf_push_cstr(&sb, "_mbk_");
        mb_strbuf_push_str(&sb, name);
        res = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return res;
    }
}

static void push_c_decl(MbStrBuf *sb, const MbType *ty, MbStr var_name) {
    if (ty != NULL && ty->kind == MB_TY_FN_PTR) {
        size_t i;
        push_c_type(sb, ty->inner);
        mb_strbuf_push_cstr(sb, " (*");
        mb_strbuf_push_str(sb, var_name);
        mb_strbuf_push_cstr(sb, ")(");
        if (ty->type_arg_count == 0u) {
            mb_strbuf_push_cstr(sb, "void");
        } else {
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(sb, ", "); }
                push_c_val_type(sb, ty->type_args[i]);
            }
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (ty != NULL && (ty->kind == MB_TY_REF || ty->kind == MB_TY_RAW_PTR) &&
        ty->inner != NULL && ty->inner->kind == MB_TY_FN_PTR) {
        const MbType *fp = ty->inner;
        size_t i;
        push_c_type(sb, fp->inner);
        mb_strbuf_push_cstr(sb, ty->is_mut ? " (**" : " (* const *");
        mb_strbuf_push_str(sb, var_name);
        mb_strbuf_push_cstr(sb, ")(");
        if (fp->type_arg_count == 0u) {
            mb_strbuf_push_cstr(sb, "void");
        } else {
            for (i = 0u; i < fp->type_arg_count; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(sb, ", "); }
                push_c_val_type(sb, fp->type_args[i]);
            }
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (ty != NULL && (ty->kind == MB_TY_REF || ty->kind == MB_TY_RAW_PTR) &&
        ty->inner != NULL && ty->inner->kind == MB_TY_ARRAY) {
        const MbType *leaf = ty->inner;
        bool leaf_is_ptr;
        if (ty->inner->inner != NULL &&
            (ty->inner->inner->kind == MB_TY_REF || ty->inner->inner->kind == MB_TY_RAW_PTR) &&
            ty->inner->inner->inner != NULL && ty->inner->inner->inner->kind == MB_TY_ARRAY) {
            const MbType *inner_ref = ty->inner->inner;
            const MbType *in_arr = inner_ref->inner;
            const MbType *el = in_arr;
            while (el->kind == MB_TY_ARRAY) { el = el->inner; }
            if (!inner_ref->is_mut) { mb_strbuf_push_cstr(sb, "const "); }
            push_c_val_type(sb, el);
            mb_strbuf_push_cstr(sb, !ty->is_mut ? " (*const (*" : " (*(*");
            mb_strbuf_push_str(sb, var_name);
            mb_strbuf_push_cstr(sb, ")[");
            mb_strbuf_push_u64(sb, ty->inner->array_len > 0u ? ty->inner->array_len : 1u);
            mb_strbuf_push_cstr(sb, "])");
            for (el = in_arr; el != NULL && el->kind == MB_TY_ARRAY; el = el->inner) {
                mb_strbuf_push_char(sb, '[');
                mb_strbuf_push_u64(sb, el->array_len > 0u ? el->array_len : 1u);
                mb_strbuf_push_char(sb, ']');
            }
            return;
        }
        while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
        leaf_is_ptr = (leaf->kind == MB_TY_REF || leaf->kind == MB_TY_RAW_PTR);
        if (!ty->is_mut && !leaf_is_ptr) { mb_strbuf_push_cstr(sb, "const "); }
        push_c_val_type(sb, leaf);
        if (!ty->is_mut && leaf_is_ptr) { mb_strbuf_push_cstr(sb, " const"); }
        mb_strbuf_push_cstr(sb, " (*");
        mb_strbuf_push_str(sb, var_name);
        mb_strbuf_push_char(sb, ')');
        for (leaf = ty->inner; leaf != NULL && leaf->kind == MB_TY_ARRAY; leaf = leaf->inner) {
            mb_strbuf_push_char(sb, '[');
            mb_strbuf_push_u64(sb, leaf->array_len > 0u ? leaf->array_len : 1u);
            mb_strbuf_push_char(sb, ']');
        }
        return;
    }
    if (ty != NULL && ty->kind == MB_TY_ARRAY) {
        const MbType *leaf = ty;
        if (ty->inner != NULL &&
            (ty->inner->kind == MB_TY_REF || ty->inner->kind == MB_TY_RAW_PTR) &&
            ty->inner->inner != NULL && ty->inner->inner->kind == MB_TY_ARRAY) {
            const MbType *inner_ref = ty->inner;
            const MbType *in_arr = inner_ref->inner;
            const MbType *el = in_arr;
            while (el->kind == MB_TY_ARRAY) { el = el->inner; }
            if (!inner_ref->is_mut) { mb_strbuf_push_cstr(sb, "const "); }
            push_c_val_type(sb, el);
            mb_strbuf_push_cstr(sb, " (*");
            mb_strbuf_push_str(sb, var_name);
            mb_strbuf_push_char(sb, '[');
            mb_strbuf_push_u64(sb, ty->array_len > 0u ? ty->array_len : 1u);
            mb_strbuf_push_cstr(sb, "])");
            for (el = in_arr; el != NULL && el->kind == MB_TY_ARRAY; el = el->inner) {
                mb_strbuf_push_char(sb, '[');
                mb_strbuf_push_u64(sb, el->array_len > 0u ? el->array_len : 1u);
                mb_strbuf_push_char(sb, ']');
            }
            return;
        }
        while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
        push_c_val_type(sb, leaf);
        mb_strbuf_push_char(sb, ' ');
        mb_strbuf_push_str(sb, var_name);
        for (leaf = ty; leaf != NULL && leaf->kind == MB_TY_ARRAY; leaf = leaf->inner) {
            mb_strbuf_push_char(sb, '[');
            mb_strbuf_push_u64(sb, leaf->array_len > 0u ? leaf->array_len : 1u);
            mb_strbuf_push_char(sb, ']');
        }
        return;
    }
    push_c_val_type(sb, ty);
    if (!type_ends_with_star(ty)) {
        mb_strbuf_push_char(sb, ' ');
    }
    mb_strbuf_push_str(sb, var_name);
}

static void push_fn_c_name(MbStrBuf *sb, const MbItem *fn) {
    if (fn->is_extern_c) {
        mb_strbuf_push_str(sb, fn->name);
        return;
    }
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
        case MB_PRIM_CHAR:  mb_strbuf_push_cstr(sb, "((uint32_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "u)"); break;
        case MB_PRIM_U64:   mb_strbuf_push_cstr(sb, "UINT64_C("); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, ")"); break;
        case MB_PRIM_USIZE: mb_strbuf_push_cstr(sb, "((size_t)UINT64_C("); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "))"); break;
        case MB_PRIM_U128:  mb_strbuf_push_cstr(sb, "mb_u128_from_u64(UINT64_C("); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "))"); break;
        case MB_PRIM_I128:  mb_strbuf_push_cstr(sb, "mb_i128_from_i64((int64_t)UINT64_C("); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "))"); break;
        default:            mb_strbuf_push_cstr(sb, "((int64_t)"); mb_strbuf_push_u64(sb, val); mb_strbuf_push_cstr(sb, "LL)"); break;
    }
}

static void push_type_mangle(MbStrBuf *sb, const MbType *ty) {
    if (ty == NULL) { mb_strbuf_push_cstr(sb, "unit"); return; }
    if (ty->kind == MB_TY_NAMED || ty->kind == MB_TY_TUPLE) {
        mb_strbuf_push_str(sb, ty->name);
        return;
    }
    if (ty->kind == MB_TY_PRIM) {
        switch (ty->prim) {
            case MB_PRIM_I64: mb_strbuf_push_cstr(sb, "i64"); return;
            case MB_PRIM_U64: mb_strbuf_push_cstr(sb, "u64"); return;
            case MB_PRIM_I32: mb_strbuf_push_cstr(sb, "i32"); return;
            case MB_PRIM_U32: mb_strbuf_push_cstr(sb, "u32"); return;
            case MB_PRIM_USIZE: mb_strbuf_push_cstr(sb, "usize"); return;
            case MB_PRIM_BOOL: mb_strbuf_push_cstr(sb, "bool"); return;
            default: mb_strbuf_push_cstr(sb, "prim"); return;
        }
    }
    mb_strbuf_push_cstr(sb, "ty");
}

static MbStr emit_coerce(MbEmitter *em, MbStr val, const MbType *src_ty, const MbType *dst_ty) {
    if (src_ty == NULL || dst_ty == NULL ||
        (mb_type_eq(src_ty, dst_ty) &&
         !(src_ty->kind == MB_TY_SLICE && dst_ty->kind == MB_TY_SLICE && src_ty->is_mut != dst_ty->is_mut))) {
        return val;
    }
    /* Coercion `&Concrete` -> `&dyn Trait` (construct fat pointer `{ (void *)ptr, &vtable }`) */
    if (dst_ty->kind == MB_TY_REF && dst_ty->inner != NULL && dst_ty->inner->kind == MB_TY_DYN_TRAIT &&
        src_ty->kind == MB_TY_REF && src_ty->inner != NULL && src_ty->inner->kind != MB_TY_DYN_TRAIT) {
        MbStr tmp = em_fresh_tmp(em, "_mb_dyn");
        em_indent(em);
        push_c_decl(em->out, dst_ty, tmp);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".data = (void *)(uintptr_t)(");
        mb_strbuf_push_str(em->out, val);
        mb_strbuf_push_cstr(em->out, ");\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".vtable = &mb_vtable_");
        mb_strbuf_push_str(em->out, dst_ty->inner->name);
        mb_strbuf_push_cstr(em->out, "_for_");
        push_type_mangle(em->out, src_ty->inner);
        mb_strbuf_push_cstr(em->out, ";\n");
        return tmp;
    }
    /* Coercion `&&[T]` -> `&[T]` (e.g. `&bytes[a..b]`) */
    if (dst_ty->kind == MB_TY_SLICE && src_ty->kind == MB_TY_REF &&
        src_ty->inner != NULL && src_ty->inner->kind == MB_TY_SLICE) {
        MbStrBuf sb;
        MbStr deref_v;
        mb_strbuf_init(&sb);
        mb_strbuf_push_cstr(&sb, "(*(");
        mb_strbuf_push_str(&sb, val);
        mb_strbuf_push_cstr(&sb, "))");
        deref_v = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return emit_coerce(em, deref_v, src_ty->inner, dst_ty);
    }
    /* Coercion `&mut [T]` -> `&[T]` */
    if (dst_ty->kind == MB_TY_SLICE && !dst_ty->is_mut &&
        src_ty->kind == MB_TY_SLICE && src_ty->is_mut) {
        MbStr tmp = em_fresh_tmp(em, "_mb_mc");
        MbStr src_t = em_fresh_tmp(em, "_mb_ms");
        em_indent(em);
        push_c_decl(em->out, src_ty, src_t);
        mb_strbuf_push_cstr(em->out, " = ");
        mb_strbuf_push_str(em->out, val);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        push_c_decl(em->out, dst_ty, tmp);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".ptr = ");
        mb_strbuf_push_str(em->out, src_t);
        mb_strbuf_push_cstr(em->out, ".ptr;\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".len = ");
        mb_strbuf_push_str(em->out, src_t);
        mb_strbuf_push_cstr(em->out, ".len;\n");
        return tmp;
    }
    /* Coercion `&[T; N]` -> `&[T]` */
    if (dst_ty->kind == MB_TY_SLICE && src_ty->kind == MB_TY_REF &&
        src_ty->inner != NULL && src_ty->inner->kind == MB_TY_ARRAY) {
        MbStr tmp = em_fresh_tmp(em, "_mb_as");
        em_indent(em);
        push_c_decl(em->out, dst_ty, tmp);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".ptr = *(");
        mb_strbuf_push_str(em->out, val);
        mb_strbuf_push_cstr(em->out, ");\n");
        em_indent(em);
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ".len = ((size_t)UINT64_C(");
        mb_strbuf_push_u64(em->out, src_ty->inner->array_len);
        mb_strbuf_push_cstr(em->out, "));\n");
        return tmp;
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

    if (pk == MB_PRIM_F32 || pk == MB_PRIM_F64) {
        const char *cop = " + ";
        if (op == MB_BIN_SUB || op == MB_BIN_SUB_ASSIGN) { cop = " - "; }
        else if (op == MB_BIN_MUL || op == MB_BIN_MUL_ASSIGN) { cop = " * "; }
        else if (op == MB_BIN_DIV || op == MB_BIN_DIV_ASSIGN) { cop = " / "; }
        mb_strbuf_push_cstr(&sb, "((");
        mb_strbuf_push_cstr(&sb, prim_c_name(pk));
        mb_strbuf_push_cstr(&sb, ")((");
        mb_strbuf_push_str(&sb, lhs);
        mb_strbuf_push_char(&sb, ')');
        mb_strbuf_push_cstr(&sb, cop);
        mb_strbuf_push_char(&sb, '(');
        mb_strbuf_push_str(&sb, rhs);
        mb_strbuf_push_cstr(&sb, ")))");
        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return res;
    }

    if (pk == MB_PRIM_U128 || pk == MB_PRIM_I128) {
        bool is_i = (pk == MB_PRIM_I128);
        if (op == MB_BIN_SHL || op == MB_BIN_SHR) {
            mb_strbuf_push_cstr(&sb, is_i ? "mb_i128_from_u128(" : "");
            mb_strbuf_push_cstr(&sb, op == MB_BIN_SHL ? "mb_u128_shl(" : "mb_u128_shr(");
            mb_strbuf_push_cstr(&sb, is_i ? "mb_u128_from_i128(" : "");
            mb_strbuf_push_str(&sb, lhs);
            mb_strbuf_push_cstr(&sb, is_i ? "), (uint32_t)(" : ", (uint32_t)(");
            mb_strbuf_push_str(&sb, rhs);
            mb_strbuf_push_cstr(&sb, is_i ? ")))" : "))");
        } else {
            const char *fn =
                (op == MB_BIN_ADD || op == MB_BIN_ADD_ASSIGN) ? (is_i ? "mb_i128_add" : "mb_u128_add") :
                (op == MB_BIN_SUB || op == MB_BIN_SUB_ASSIGN) ? (is_i ? "mb_i128_sub" : "mb_u128_sub") :
                (op == MB_BIN_MUL || op == MB_BIN_MUL_ASSIGN) ? (is_i ? "mb_i128_mul" : "mb_u128_mul") :
                (op == MB_BIN_BIT_AND) ? "mb_u128_and" :
                (op == MB_BIN_BIT_OR) ? "mb_u128_or" : "mb_u128_xor";
            mb_strbuf_push_cstr(&sb, fn);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, lhs);
            mb_strbuf_push_cstr(&sb, ", ");
            mb_strbuf_push_str(&sb, rhs);
            mb_strbuf_push_char(&sb, ')');
        }
        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return res;
    }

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

/* Helper: format dereferenced lvalue expression when scrutinee is a reference */
static MbStr pat_deref_if_ref(MbEmitter *em, MbStr src_expr, const MbType *ty) {
    if (ty != NULL && ty->kind == MB_TY_REF) {
        MbStrBuf sb;
        MbStr r;
        mb_strbuf_init(&sb);
        mb_strbuf_push_cstr(&sb, "(*(");
        mb_strbuf_push_str(&sb, src_expr);
        mb_strbuf_push_cstr(&sb, "))");
        r = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        return r;
    }
    return src_expr;
}

/* Recursively emit a C99 boolean condition checking whether `src_expr` matches `pat`. */
static void push_pat_cond(MbEmitter *em, MbStrBuf *sb, const MbPat *pat, MbStr src_expr) {
    size_t i;
    const MbType *ty = (pat != NULL) ? pat->resolved_pat_ty : NULL;
    if (pat == NULL || pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_IDENT) {
        mb_strbuf_push_cstr(sb, "true");
        return;
    }
    if (pat->kind == MB_PAT_BIND_AT) {
        push_pat_cond(em, sb, pat->inner, src_expr);
        return;
    }
    if (pat->kind == MB_PAT_REF) {
        MbStr inner_src = pat_deref_if_ref(em, src_expr, ty);
        push_pat_cond(em, sb, pat->inner, inner_src);
        return;
    }
    if (pat->kind == MB_PAT_BOOL) {
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ") == ");
        mb_strbuf_push_cstr(sb, pat->bool_val ? "true)" : "false)");
        return;
    }
    if (pat->kind == MB_PAT_CHAR) {
        const MbType *dt = (ty != NULL && ty->kind == MB_TY_REF) ? ty->inner : ty;
        MbPrimKind pk = (dt != NULL && dt->kind == MB_TY_PRIM && dt->prim == MB_PRIM_U8) ? MB_PRIM_U8 : MB_PRIM_CHAR;
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ") == ");
        push_int_lit_typed(sb, (uint64_t)pat->char_val, pk);
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_INT) {
        const MbType *dt = (ty != NULL && ty->kind == MB_TY_REF) ? ty->inner : ty;
        MbPrimKind pk = (dt != NULL && dt->kind == MB_TY_PRIM) ? dt->prim : MB_PRIM_I64;
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ") == ");
        if (pat->is_neg) {
            if (pk == MB_PRIM_I64 && pat->int_val == (uint64_t)INT64_MAX + 1u) {
                mb_strbuf_push_cstr(sb, "INT64_MIN");
            } else {
                mb_strbuf_push_cstr(sb, "((");
                mb_strbuf_push_cstr(sb, prim_c_name(pk));
                mb_strbuf_push_cstr(sb, ")(-");
                push_int_lit_typed(sb, pat->int_val, pk);
                mb_strbuf_push_cstr(sb, "))");
            }
        } else {
            push_int_lit_typed(sb, pat->int_val, pk);
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_STR) {
        MbStr sv = (ty != NULL && ty->kind == MB_TY_REF && ty->inner != NULL &&
                    ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR)
                       ? src_expr
                       : pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "(((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ").len == ");
        mb_strbuf_push_u64(sb, (uint64_t)pat->name.len);
        mb_strbuf_push_cstr(sb, "u) && (");
        if (pat->name.len == 0u) {
            mb_strbuf_push_cstr(sb, "true))");
        } else {
            mb_strbuf_push_cstr(sb, "memcmp((");
            mb_strbuf_push_str(sb, sv);
            mb_strbuf_push_cstr(sb, ").ptr, ");
            push_c_string_lit(sb, pat->name);
            mb_strbuf_push_cstr(sb, ", ");
            mb_strbuf_push_u64(sb, (uint64_t)pat->name.len);
            mb_strbuf_push_cstr(sb, "u) == 0))");
        }
        return;
    }
    if (pat->kind == MB_PAT_RANGE) {
        const MbType *dt = (ty != NULL && ty->kind == MB_TY_REF) ? ty->inner : ty;
        MbPrimKind pk = (dt != NULL && dt->kind == MB_TY_PRIM)
                            ? dt->prim
                            : (pat->range_is_char ? MB_PRIM_CHAR : MB_PRIM_I64);
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "(((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ") >= ");
        if (pat->is_neg) {
            mb_strbuf_push_cstr(sb, "((");
            mb_strbuf_push_cstr(sb, prim_c_name(pk));
            mb_strbuf_push_cstr(sb, ")(-");
            push_int_lit_typed(sb, pat->int_val, pk);
            mb_strbuf_push_cstr(sb, "))");
        } else {
            push_int_lit_typed(sb, pat->int_val, pk);
        }
        mb_strbuf_push_cstr(sb, ") && ((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, pat->range_inclusive ? ") <= " : ") < ");
        if (pat->range_end_neg) {
            mb_strbuf_push_cstr(sb, "((");
            mb_strbuf_push_cstr(sb, prim_c_name(pk));
            mb_strbuf_push_cstr(sb, ")(-");
            push_int_lit_typed(sb, pat->range_end_val, pk);
            mb_strbuf_push_cstr(sb, "))");
        } else {
            push_int_lit_typed(sb, pat->range_end_val, pk);
        }
        mb_strbuf_push_cstr(sb, "))");
        return;
    }
    if (pat->kind == MB_PAT_OR) {
        mb_strbuf_push_char(sb, '(');
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            if (i > 0u) { mb_strbuf_push_cstr(sb, " || "); }
            push_pat_cond(em, sb, pat->sub_pats[i], src_expr);
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_TUPLE) {
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "(true");
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf fsb;
            MbStr fe;
            mb_strbuf_init(&fsb);
            mb_strbuf_push_char(&fsb, '(');
            mb_strbuf_push_str(&fsb, sv);
            mb_strbuf_push_cstr(&fsb, ")._");
            mb_strbuf_push_u64(&fsb, (uint64_t)i);
            fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
            mb_strbuf_free(&fsb);
            mb_strbuf_push_cstr(sb, " && ");
            push_pat_cond(em, sb, pat->sub_pats[i], fe);
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_ARRAY) {
        const MbType *dt = (ty != NULL && ty->kind == MB_TY_REF) ? ty->inner : ty;
        bool is_slice = (dt != NULL && dt->kind == MB_TY_SLICE);
        MbStr sv = is_slice ? ((ty != NULL && ty->kind == MB_TY_REF) ? pat_deref_if_ref(em, src_expr, ty) : src_expr)
                            : pat_deref_if_ref(em, src_expr, ty);
        if (is_slice) {
            mb_strbuf_push_cstr(sb, "(((");
            mb_strbuf_push_str(sb, sv);
            mb_strbuf_push_cstr(sb, ").len ");
            mb_strbuf_push_cstr(sb, pat->has_rest ? ">= " : "== ");
            mb_strbuf_push_u64(sb, (uint64_t)pat->sub_pat_count);
            mb_strbuf_push_cstr(sb, "u)");
        } else {
            mb_strbuf_push_cstr(sb, "(true");
        }
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf fsb;
            MbStr fe;
            mb_strbuf_init(&fsb);
            mb_strbuf_push_char(&fsb, '(');
            mb_strbuf_push_str(&fsb, sv);
            mb_strbuf_push_cstr(&fsb, is_slice ? ").ptr[" : ")[");
            mb_strbuf_push_u64(&fsb, (uint64_t)i);
            mb_strbuf_push_cstr(&fsb, "u]");
            fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
            mb_strbuf_free(&fsb);
            mb_strbuf_push_cstr(sb, " && ");
            push_pat_cond(em, sb, pat->sub_pats[i], fe);
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_STRUCT && pat->resolved_struct_idx >= 0) {
        const MbItem *st = em->prog->structs[pat->resolved_struct_idx];
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "(true");
        if (st->is_tuple_struct && pat->var_kind == MB_VAR_TUPLE) {
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                MbStrBuf fsb;
                MbStr fe;
                mb_strbuf_init(&fsb);
                mb_strbuf_push_char(&fsb, '(');
                mb_strbuf_push_str(&fsb, sv);
                mb_strbuf_push_cstr(&fsb, ")._");
                mb_strbuf_push_u64(&fsb, (uint64_t)i);
                fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
                mb_strbuf_free(&fsb);
                mb_strbuf_push_cstr(sb, " && ");
                push_pat_cond(em, sb, pat->sub_pats[i], fe);
            }
        } else {
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                MbStrBuf fsb;
                MbStr fe;
                mb_strbuf_init(&fsb);
                mb_strbuf_push_char(&fsb, '(');
                mb_strbuf_push_str(&fsb, sv);
                mb_strbuf_push_cstr(&fsb, ").");
                mb_strbuf_push_str(&fsb, pat->field_pats[i].field_name);
                fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
                mb_strbuf_free(&fsb);
                mb_strbuf_push_cstr(sb, " && ");
                push_pat_cond(em, sb, pat->field_pats[i].pat, fe);
            }
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_VARIANT && pat->resolved_enum_idx >= 0 && pat->resolved_variant_idx >= 0) {
        const MbItem *en = em->prog->enums[pat->resolved_enum_idx];
        const MbVariantDecl *vd = &en->variants[pat->resolved_variant_idx];
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        mb_strbuf_push_cstr(sb, "((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ").tag == (uint32_t)");
        mb_strbuf_push_str(sb, en->name);
        mb_strbuf_push_cstr(sb, "__TAG_");
        mb_strbuf_push_str(sb, vd->name);
        if (vd->kind == MB_VAR_TUPLE) {
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                MbStrBuf fsb;
                MbStr fe;
                mb_strbuf_init(&fsb);
                mb_strbuf_push_char(&fsb, '(');
                mb_strbuf_push_str(&fsb, sv);
                mb_strbuf_push_cstr(&fsb, ").data.");
                mb_strbuf_push_str(&fsb, vd->name);
                mb_strbuf_push_cstr(&fsb, "._");
                mb_strbuf_push_u64(&fsb, (uint64_t)i);
                fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
                mb_strbuf_free(&fsb);
                mb_strbuf_push_cstr(sb, " && ");
                push_pat_cond(em, sb, pat->sub_pats[i], fe);
            }
        } else if (vd->kind == MB_VAR_STRUCT) {
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                MbStrBuf fsb;
                MbStr fe;
                mb_strbuf_init(&fsb);
                mb_strbuf_push_char(&fsb, '(');
                mb_strbuf_push_str(&fsb, sv);
                mb_strbuf_push_cstr(&fsb, ").data.");
                mb_strbuf_push_str(&fsb, vd->name);
                mb_strbuf_push_char(&fsb, '.');
                mb_strbuf_push_str(&fsb, pat->field_pats[i].field_name);
                fe = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&fsb));
                mb_strbuf_free(&fsb);
                mb_strbuf_push_cstr(sb, " && ");
                push_pat_cond(em, sb, pat->field_pats[i].pat, fe);
            }
        }
        mb_strbuf_push_char(sb, ')');
        return;
    }
    if (pat->kind == MB_PAT_VARIANT && ty != NULL && ty->kind == MB_TY_NAMED &&
        mb_str_eq_cstr(ty->name, "MbOrdering") && pat->path_seg_count > 0u) {
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        MbStr vname = pat->path_segs[pat->path_seg_count - 1u];
        const char *ord_c = mb_str_eq_cstr(vname, "Less") ? "MB_ORD_LESS" :
                            mb_str_eq_cstr(vname, "Equal") ? "MB_ORD_EQUAL" :
                            mb_str_eq_cstr(vname, "Greater") ? "MB_ORD_GREATER" : "MB_ORD_EQUAL";
        mb_strbuf_push_cstr(sb, "((");
        mb_strbuf_push_str(sb, sv);
        mb_strbuf_push_cstr(sb, ") == ");
        mb_strbuf_push_cstr(sb, ord_c);
        mb_strbuf_push_char(sb, ')');
        return;
    }
    mb_strbuf_push_cstr(sb, "true");
}

/* Pre-declare all bound variables in a pattern (used for OR-patterns so all branches assign to shared locals) */
static void emit_pat_declare_only(MbEmitter *em, const MbPat *pat) {
    size_t i;
    if (pat == NULL) { return; }
    if (pat->kind == MB_PAT_IDENT && !mb_str_eq_cstr(pat->name, "_")) {
        MbStr cname = escape_c99_ident(em->arena, (pat->resolved_c_name.len > 0u) ? pat->resolved_c_name : pat->name);
        em_indent(em);
        push_c_decl(em->out, pat->resolved_ident_ty, cname);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "memset(&");
        mb_strbuf_push_str(em->out, cname);
        mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
        mb_strbuf_push_str(em->out, cname);
        mb_strbuf_push_cstr(em->out, "));\n");
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "(void)");
        mb_strbuf_push_str(em->out, cname);
        mb_strbuf_push_cstr(em->out, ";\n");
        return;
    }
    if (pat->kind == MB_PAT_BIND_AT) {
        if (!mb_str_eq_cstr(pat->name, "_")) {
            MbStr cname = escape_c99_ident(em->arena, (pat->resolved_c_name.len > 0u) ? pat->resolved_c_name : pat->name);
            em_indent(em);
            push_c_decl(em->out, pat->resolved_ident_ty, cname);
            mb_strbuf_push_cstr(em->out, ";\n");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "memset(&");
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, "));\n");
        }
        emit_pat_declare_only(em, pat->inner);
        return;
    }
    if (pat->kind == MB_PAT_REF) {
        emit_pat_declare_only(em, pat->inner);
        return;
    }
    if (pat->kind == MB_PAT_OR && pat->sub_pat_count > 0u) {
        emit_pat_declare_only(em, pat->sub_pats[0]);
        return;
    }
    for (i = 0u; i < pat->sub_pat_count; i += 1u) {
        emit_pat_declare_only(em, pat->sub_pats[i]);
    }
    for (i = 0u; i < pat->field_pat_count; i += 1u) {
        emit_pat_declare_only(em, pat->field_pats[i].pat);
    }
}

static void emit_bind_pat_mode(MbEmitter *em, const MbPat *pat, MbStr src_expr, bool assign_only) {
    size_t i;
    const MbType *ty = (pat != NULL) ? pat->resolved_pat_ty : NULL;
    if (pat == NULL || pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_INT ||
        pat->kind == MB_PAT_BOOL || pat->kind == MB_PAT_CHAR || pat->kind == MB_PAT_RANGE ||
        pat->kind == MB_PAT_STR) {
        return;
    }
    if (pat->kind == MB_PAT_IDENT) {
        MbStr cname = escape_c99_ident(em->arena, (pat->resolved_c_name.len > 0u) ? pat->resolved_c_name : pat->name);
        if (mb_str_eq_cstr(pat->name, "_")) {
            return;
        }
        if (pat->resolved_ident_ty != NULL && pat->resolved_ident_ty->kind == MB_TY_ARRAY && !pat->is_ref) {
            if (!assign_only) {
                em_indent(em);
                push_c_decl(em->out, pat->resolved_ident_ty, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "memcpy(");
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_str(em->out, src_expr);
            mb_strbuf_push_cstr(em->out, ", sizeof(");
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, "));\n");
            if (!assign_only) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "(void)");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
            return;
        }
        em_indent(em);
        if (!assign_only) {
            push_c_decl(em->out, pat->resolved_ident_ty, cname);
            mb_strbuf_push_cstr(em->out, " = ");
        } else {
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, " = ");
        }
        if (pat->is_ref) {
            mb_strbuf_push_cstr(em->out, "&(");
            mb_strbuf_push_str(em->out, src_expr);
            mb_strbuf_push_char(em->out, ')');
        } else {
            mb_strbuf_push_str(em->out, src_expr);
        }
        mb_strbuf_push_cstr(em->out, ";\n");
        if (!assign_only) {
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "(void)");
            mb_strbuf_push_str(em->out, cname);
            mb_strbuf_push_cstr(em->out, ";\n");
        }
        return;
    }
    if (pat->kind == MB_PAT_BIND_AT) {
        MbStr cname = escape_c99_ident(em->arena, (pat->resolved_c_name.len > 0u) ? pat->resolved_c_name : pat->name);
        if (!mb_str_eq_cstr(pat->name, "_")) {
            em_indent(em);
            if (!assign_only) {
                push_c_decl(em->out, pat->resolved_ident_ty, cname);
                mb_strbuf_push_cstr(em->out, " = ");
            } else {
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, " = ");
            }
            if (pat->is_ref) {
                mb_strbuf_push_cstr(em->out, "&(");
                mb_strbuf_push_str(em->out, src_expr);
                mb_strbuf_push_char(em->out, ')');
            } else {
                mb_strbuf_push_str(em->out, src_expr);
            }
            mb_strbuf_push_cstr(em->out, ";\n");
            if (!assign_only) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "(void)");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
        }
        emit_bind_pat_mode(em, pat->inner, src_expr, assign_only);
        return;
    }
    if (pat->kind == MB_PAT_REF) {
        MbStr inner_src = pat_deref_if_ref(em, src_expr, ty);
        emit_bind_pat_mode(em, pat->inner, inner_src, assign_only);
        return;
    }
    if (pat->kind == MB_PAT_OR) {
        if (!assign_only) {
            emit_pat_declare_only(em, pat);
        }
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf csb;
            mb_strbuf_init(&csb);
            push_pat_cond(em, &csb, pat->sub_pats[i], src_expr);
            em_indent(em);
            mb_strbuf_push_cstr(em->out, (i == 0u) ? "if ((bool)(" : "else if ((bool)(");
            mb_strbuf_push_str(em->out, mb_strbuf_as_str(&csb));
            mb_strbuf_push_cstr(em->out, ")) {\n");
            mb_strbuf_free(&csb);
            em->indent += 1u;
            emit_bind_pat_mode(em, pat->sub_pats[i], src_expr, true);
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
        }
        return;
    }
    if (pat->kind == MB_PAT_TUPLE) {
        bool is_ref_scrut = (ty != NULL && ty->kind == MB_TY_REF);
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        MbStr tmp;
        if (pat->sub_pat_count == 0u) {
            return;
        }
        tmp = em_fresh_tmp(em, "_mb_dt");
        em_indent(em);
        push_c_decl(em->out, pat->resolved_ident_ty, tmp);
        mb_strbuf_push_cstr(em->out, " = ");
        mb_strbuf_push_str(em->out, sv);
        mb_strbuf_push_cstr(em->out, ";\n");
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "(void)");
        mb_strbuf_push_str(em->out, tmp);
        mb_strbuf_push_cstr(em->out, ";\n");
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf f_sb;
            MbStr f_expr;
            mb_strbuf_init(&f_sb);
            if (is_ref_scrut && pat->sub_pats[i]->kind != MB_PAT_WILDCARD) {
                mb_strbuf_push_cstr(&f_sb, "&(");
            }
            mb_strbuf_push_str(&f_sb, tmp);
            mb_strbuf_push_cstr(&f_sb, "._");
            mb_strbuf_push_u64(&f_sb, (uint64_t)i);
            if (is_ref_scrut && pat->sub_pats[i]->kind != MB_PAT_WILDCARD) {
                mb_strbuf_push_char(&f_sb, ')');
            }
            f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
            mb_strbuf_free(&f_sb);
            emit_bind_pat_mode(em, pat->sub_pats[i], f_expr, assign_only);
        }
        return;
    }
    if (pat->kind == MB_PAT_ARRAY) {
        const MbType *dt = (ty != NULL && ty->kind == MB_TY_REF) ? ty->inner : ty;
        bool is_slice = (dt != NULL && dt->kind == MB_TY_SLICE);
        MbStr sv = is_slice ? ((ty != NULL && ty->kind == MB_TY_REF) ? pat_deref_if_ref(em, src_expr, ty) : src_expr)
                            : pat_deref_if_ref(em, src_expr, ty);
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            MbStrBuf f_sb;
            MbStr f_expr;
            bool need_addr = is_slice && !dt->is_unsized_slice &&
                             (pat->sub_pats[i]->kind == MB_PAT_IDENT || pat->sub_pats[i]->kind == MB_PAT_REF ||
                              pat->sub_pats[i]->kind == MB_PAT_BIND_AT);
            mb_strbuf_init(&f_sb);
            if (need_addr) { mb_strbuf_push_cstr(&f_sb, "&("); }
            mb_strbuf_push_char(&f_sb, '(');
            mb_strbuf_push_str(&f_sb, sv);
            mb_strbuf_push_cstr(&f_sb, is_slice ? ").ptr[" : ")[");
            mb_strbuf_push_u64(&f_sb, (uint64_t)i);
            mb_strbuf_push_cstr(&f_sb, "u]");
            if (need_addr) { mb_strbuf_push_char(&f_sb, ')'); }
            f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
            mb_strbuf_free(&f_sb);
            emit_bind_pat_mode(em, pat->sub_pats[i], f_expr, assign_only);
        }
        return;
    }
    if (pat->kind == MB_PAT_STRUCT && pat->resolved_struct_idx >= 0) {
        const MbItem *st = em->prog->structs[pat->resolved_struct_idx];
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        if (st->is_tuple_struct && pat->var_kind == MB_VAR_TUPLE) {
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                MbStrBuf f_sb;
                MbStr f_expr;
                mb_strbuf_init(&f_sb);
                mb_strbuf_push_char(&f_sb, '(');
                mb_strbuf_push_str(&f_sb, sv);
                mb_strbuf_push_cstr(&f_sb, ")._");
                mb_strbuf_push_u64(&f_sb, (uint64_t)i);
                f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
                mb_strbuf_free(&f_sb);
                emit_bind_pat_mode(em, pat->sub_pats[i], f_expr, assign_only);
            }
        } else {
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                MbStrBuf f_sb;
                MbStr f_expr;
                mb_strbuf_init(&f_sb);
                mb_strbuf_push_char(&f_sb, '(');
                mb_strbuf_push_str(&f_sb, sv);
                mb_strbuf_push_cstr(&f_sb, ").");
                mb_strbuf_push_str(&f_sb, pat->field_pats[i].field_name);
                f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
                mb_strbuf_free(&f_sb);
                emit_bind_pat_mode(em, pat->field_pats[i].pat, f_expr, assign_only);
            }
        }
        return;
    }
    if (pat->kind == MB_PAT_VARIANT && pat->resolved_enum_idx >= 0 && pat->resolved_variant_idx >= 0) {
        const MbItem *en = em->prog->enums[pat->resolved_enum_idx];
        const MbVariantDecl *vd = &en->variants[pat->resolved_variant_idx];
        MbStr sv = pat_deref_if_ref(em, src_expr, ty);
        if (vd->kind == MB_VAR_TUPLE) {
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                MbStrBuf f_sb;
                MbStr f_expr;
                bool take_ref = (pat->sub_pats[i]->resolved_pat_ty != NULL &&
                                 pat->sub_pats[i]->resolved_pat_ty->kind == MB_TY_REF &&
                                 vd->tuple_tys[i]->kind != MB_TY_REF);
                mb_strbuf_init(&f_sb);
                if (take_ref) { mb_strbuf_push_cstr(&f_sb, "&("); }
                mb_strbuf_push_char(&f_sb, '(');
                mb_strbuf_push_str(&f_sb, sv);
                mb_strbuf_push_cstr(&f_sb, ").data.");
                mb_strbuf_push_str(&f_sb, vd->name);
                mb_strbuf_push_cstr(&f_sb, "._");
                mb_strbuf_push_u64(&f_sb, (uint64_t)i);
                if (take_ref) { mb_strbuf_push_char(&f_sb, ')'); }
                f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
                mb_strbuf_free(&f_sb);
                emit_bind_pat_mode(em, pat->sub_pats[i], f_expr, assign_only);
            }
        } else if (vd->kind == MB_VAR_STRUCT) {
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                MbStrBuf f_sb;
                MbStr f_expr;
                mb_strbuf_init(&f_sb);
                mb_strbuf_push_char(&f_sb, '(');
                mb_strbuf_push_str(&f_sb, sv);
                mb_strbuf_push_cstr(&f_sb, ").data.");
                mb_strbuf_push_str(&f_sb, vd->name);
                mb_strbuf_push_char(&f_sb, '.');
                mb_strbuf_push_str(&f_sb, pat->field_pats[i].field_name);
                f_expr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&f_sb));
                mb_strbuf_free(&f_sb);
                emit_bind_pat_mode(em, pat->field_pats[i].pat, f_expr, assign_only);
            }
        }
    }
}

static void emit_bind_pat(MbEmitter *em, const MbPat *pat, MbStr src_expr) {
    emit_bind_pat_mode(em, pat, src_expr, false);
}

static void emit_block_body(MbEmitter *em, const MbExpr *blk, MbStr assign_target, const MbType *target_ty);

static void emit_stmt(MbEmitter *em, const MbStmt *st) {
    if (st->kind == MB_STMT_ITEM) {
        return;
    }
    if (st->kind == MB_STMT_LET) {
        if (st->init == NULL) {
            MbStr cname = (st->resolved_c_name.len > 0u) ? st->resolved_c_name : st->name;
            if (st->pat == NULL && !mb_str_eq_cstr(st->name, "_") && !mb_type_is_unit(st->resolved_ty)) {
                em_indent(em);
                push_c_decl(em->out, st->resolved_ty, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "(void)");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
            return;
        }
        if (st->pat != NULL) {
            MbStr val = emit_expr(em, st->init);
            val = emit_coerce(em, val, st->init->resolved_ty, st->resolved_ty);
            if (st->else_branch != NULL) {
                MbStr scrut_var = em_fresh_tmp(em, "_mb_le");
                MbStrBuf csb;
                em_indent(em);
                push_c_decl(em->out, st->resolved_ty, scrut_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, val);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&csb);
                push_pat_cond(em, &csb, st->pat, scrut_var);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (!(");
                mb_strbuf_push_str(em->out, mb_strbuf_as_str(&csb));
                mb_strbuf_push_cstr(em->out, ")) {\n");
                mb_strbuf_free(&csb);
                em->indent += 1u;
                emit_block_body(em, st->else_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                emit_bind_pat(em, st->pat, scrut_var);
                return;
            }
            emit_bind_pat(em, st->pat, val);
            return;
        }
        if (st->resolved_ty != NULL && st->resolved_ty->kind == MB_TY_ARRAY &&
            st->init->kind == MB_EXPR_ARRAY_LIT) {
            MbStr cname = (st->resolved_c_name.len > 0u) ? st->resolved_c_name : st->name;
            em_indent(em);
            push_c_decl(em->out, st->resolved_ty, cname);
            mb_strbuf_push_cstr(em->out, ";\n");
            if (st->init->is_array_repeat) {
                MbStr iv = emit_expr(em, st->init->lhs);
                MbStr idx = em_fresh_tmp(em, "_mb_i");
                bool elem_is_arr = (st->resolved_ty->inner != NULL && st->resolved_ty->inner->kind == MB_TY_ARRAY);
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
                if (elem_is_arr) {
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, cname);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "], ");
                    mb_strbuf_push_str(em->out, iv);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, cname);
                    mb_strbuf_push_cstr(em->out, "[0u])); }\n");
                } else {
                    mb_strbuf_push_str(em->out, cname);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, iv);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                }
            } else {
                size_t k;
                bool elem_is_arr = (st->resolved_ty->inner != NULL && st->resolved_ty->inner->kind == MB_TY_ARRAY);
                for (k = 0u; k < st->init->elem_count; k += 1u) {
                    MbStr ev = emit_expr(em, st->init->elems[k]);
                    em_indent(em);
                    if (elem_is_arr) {
                        mb_strbuf_push_cstr(em->out, "memcpy(");
                        mb_strbuf_push_str(em->out, cname);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                        mb_strbuf_push_cstr(em->out, "u], ");
                        mb_strbuf_push_str(em->out, ev);
                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                        mb_strbuf_push_str(em->out, cname);
                        mb_strbuf_push_cstr(em->out, "[0u]));\n");
                    } else {
                        mb_strbuf_push_str(em->out, cname);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                        mb_strbuf_push_cstr(em->out, "u] = ");
                        mb_strbuf_push_str(em->out, ev);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                }
            }
            return;
        }

        {
            MbStr val = emit_expr(em, st->init);
            MbStr cname = (st->resolved_c_name.len > 0u) ? st->resolved_c_name : st->name;
            if (mb_str_eq_cstr(st->name, "_")) {
                if (!mb_type_is_unit(st->resolved_ty) && val.len > 0u) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, val);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                return;
            }
            if (st->resolved_ty != NULL && st->resolved_ty->kind == MB_TY_ARRAY) {
                em_indent(em);
                push_c_decl(em->out, st->resolved_ty, cname);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memcpy(");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, val);
                mb_strbuf_push_cstr(em->out, ", sizeof(");
                mb_strbuf_push_str(em->out, cname);
                mb_strbuf_push_cstr(em->out, "));\n");
                return;
            }
            val = emit_coerce(em, val, st->init->resolved_ty, st->resolved_ty);
            em_indent(em);
            push_c_decl(em->out, st->resolved_ty, cname);
            mb_strbuf_push_cstr(em->out, " = ");
            mb_strbuf_push_str(em->out, val);
            mb_strbuf_push_cstr(em->out, ";\n");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "(void)");
            mb_strbuf_push_str(em->out, cname);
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
            if (target_ty != NULL && target_ty->kind == MB_TY_ARRAY) {
                mb_strbuf_push_cstr(em->out, "memcpy(");
                mb_strbuf_push_str(em->out, assign_target);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, tv);
                mb_strbuf_push_cstr(em->out, ", sizeof(");
                mb_strbuf_push_str(em->out, assign_target);
                mb_strbuf_push_cstr(em->out, "));\n");
            } else {
                mb_strbuf_push_str(em->out, assign_target);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, tv);
                mb_strbuf_push_cstr(em->out, ";\n");
            }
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
    MbStr matched_var = em_fresh_tmp(em, "_mb_mm");
    bool has_res = !mb_type_is_c_void(e->resolved_ty);
    MbStr res_var = mb_str_empty();
    const MbType *scrut_ty = e->cond->resolved_ty;
    size_t i;

    em_indent(em);
    push_c_decl(em->out, scrut_ty, scrut_var);
    mb_strbuf_push_cstr(em->out, " = ");
    mb_strbuf_push_str(em->out, scrut_val);
    mb_strbuf_push_cstr(em->out, ";\n");

    em_indent(em);
    mb_strbuf_push_cstr(em->out, "bool ");
    mb_strbuf_push_str(em->out, matched_var);
    mb_strbuf_push_cstr(em->out, " = false;\n");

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

    for (i = 0u; i < e->arm_count; i += 1u) {
        const MbMatchArm *arm = &e->arms[i];
        MbStrBuf csb;
        mb_strbuf_init(&csb);
        push_pat_cond(em, &csb, arm->pat, scrut_var);
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "if (!");
        mb_strbuf_push_str(em->out, matched_var);
        mb_strbuf_push_cstr(em->out, " && (");
        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&csb));
        mb_strbuf_push_cstr(em->out, ")) {\n");
        mb_strbuf_free(&csb);
        em->indent += 1u;

        emit_bind_pat(em, arm->pat, scrut_var);

        if (arm->guard_pat != NULL && arm->guard_scrut != NULL) {
            MbStr gsv = emit_expr(em, arm->guard_scrut);
            MbStr gs_var = em_fresh_tmp(em, "_mb_gs");
            MbStrBuf gsb;
            em_indent(em);
            push_c_decl(em->out, arm->guard_scrut->resolved_ty, gs_var);
            mb_strbuf_push_cstr(em->out, " = ");
            mb_strbuf_push_str(em->out, gsv);
            mb_strbuf_push_cstr(em->out, ";\n");
            mb_strbuf_init(&gsb);
            push_pat_cond(em, &gsb, arm->guard_pat, gs_var);
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "if (");
            mb_strbuf_push_str(em->out, mb_strbuf_as_str(&gsb));
            mb_strbuf_push_cstr(em->out, ") {\n");
            mb_strbuf_free(&gsb);
            em->indent += 1u;
            emit_bind_pat(em, arm->guard_pat, gs_var);
        }

        if (arm->guard != NULL) {
            MbStr gv = emit_expr(em, arm->guard);
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "if ((bool)(");
            mb_strbuf_push_str(em->out, gv);
            mb_strbuf_push_cstr(em->out, ")) {\n");
            em->indent += 1u;
        }

        em_indent(em);
        mb_strbuf_push_str(em->out, matched_var);
        mb_strbuf_push_cstr(em->out, " = true;\n");
        {
            MbStr av = emit_expr(em, arm->body);
            if (arm->body->resolved_ty != NULL && arm->body->resolved_ty->kind == MB_TY_PRIM &&
                arm->body->resolved_ty->prim == MB_PRIM_NEVER) {
                if (av.len > 0u) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            } else if (has_res && av.len > 0u) {
                av = emit_coerce(em, av, arm->body->resolved_ty, e->resolved_ty);
                em_indent(em);
                if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_ARRAY) {
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, res_var);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, res_var);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else {
                    mb_strbuf_push_str(em->out, res_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            }
        }

        if (arm->guard != NULL) {
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
        }
        if (arm->guard_pat != NULL && arm->guard_scrut != NULL) {
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
        }

        em->indent -= 1u;
        em_indent(em);
        mb_strbuf_push_cstr(em->out, "}\n");
    }

    em_indent(em);
    mb_strbuf_push_cstr(em->out, "if (!");
    mb_strbuf_push_str(em->out, matched_var);
    mb_strbuf_push_cstr(em->out, ") { mb_unreachable(");
    push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
    mb_strbuf_push_cstr(em->out, ", ");
    mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
    mb_strbuf_push_cstr(em->out, "u); }\n");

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

        case MB_EXPR_CHAR: {
            MbPrimKind cpk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                 ? e->resolved_ty->prim
                                 : MB_PRIM_CHAR;
            mb_strbuf_init(&sb);
            push_int_lit_typed(&sb, (uint64_t)e->char_val, cpk);
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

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

        case MB_EXPR_FLOAT: {
            mb_strbuf_init(&sb);
            mb_strbuf_push_str(&sb, e->str_val);
            if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                e->resolved_ty->prim == MB_PRIM_F32) {
                mb_strbuf_push_char(&sb, 'f');
            }
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_BYTE_STR: {
            if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_REF &&
                e->resolved_ty->inner != NULL && e->resolved_ty->inner->kind == MB_TY_ARRAY) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((const uint8_t (*)[");
                mb_strbuf_push_u64(&sb, (uint64_t)e->str_val.len);
                mb_strbuf_push_cstr(&sb, "])");
                push_c_string_lit(&sb, e->str_val);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            MbStr tmp = em_fresh_tmp(em, "_mb_bstr");
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "MbSliceConst_u8 ");
            mb_strbuf_push_str(em->out, tmp);
            mb_strbuf_push_cstr(em->out, " = { (const uint8_t *)");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "u };\n");
            return tmp;
        }

        case MB_EXPR_IDENT:
            if (e->resolved_fn_idx >= 0 && e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_FN_PTR) {
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, em->prog->fns[e->resolved_fn_idx]);
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->resolved_ident_c_name.len > 0u) {
                return escape_c99_ident(em->arena, e->resolved_ident_c_name);
            }
            return escape_c99_ident(em->arena, e->name);

        case MB_EXPR_PATH: {
            if (e->rt_method == MB_RT_STR_CMP && e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_FN_PTR) {
                return mb_str_from_cstr("mb_str_slice_cmp");
            }
            if (e->resolved_fn_idx >= 0) {
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, em->prog->fns[e->resolved_fn_idx]);
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->is_prim_const && e->resolved_struct_idx >= 0 &&
                e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_NAMED) {
                const MbItem *nst = em->prog->structs[e->resolved_struct_idx];
                MbPrimKind npk = (nst->field_count == 1u && nst->fields[0].ty != NULL)
                                     ? nst->fields[0].ty->prim : MB_PRIM_USIZE;
                MbStr out = em_fresh_tmp(em, "_mb_nzc");
                em_indent(em);
                mb_strbuf_push_str(em->out, nst->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                if (mb_prim_is_signed(npk) && e->prim_const_i64 < 0) {
                    mb_strbuf_push_cstr(em->out, (npk == MB_PRIM_I8) ? "INT8_MIN" :
                                                 (npk == MB_PRIM_I16) ? "INT16_MIN" :
                                                 (npk == MB_PRIM_I32) ? "INT32_MIN" :
                                                 (npk == MB_PRIM_ISIZE) ? "PTRDIFF_MIN" : "INT64_MIN");
                } else {
                    push_int_lit_typed(em->out, mb_prim_is_signed(npk) ? (uint64_t)e->prim_const_i64 : e->prim_const_u64, npk);
                }
                mb_strbuf_push_cstr(em->out, " };\n");
                return out;
            }
            if (e->is_prim_const && e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM) {
                MbPrimKind pk = e->resolved_ty->prim;
                mb_strbuf_init(&sb);
                if (pk == MB_PRIM_F64) {
                    mb_strbuf_push_cstr(&sb, "mb_f64_from_bits(UINT64_C(");
                    mb_strbuf_push_u64(&sb, e->prim_const_u64);
                    mb_strbuf_push_cstr(&sb, "))");
                } else if (pk == MB_PRIM_F32) {
                    mb_strbuf_push_cstr(&sb, "mb_f32_from_bits(UINT32_C(");
                    mb_strbuf_push_u64(&sb, e->prim_const_u64 & UINT64_C(0xFFFFFFFF));
                    mb_strbuf_push_cstr(&sb, "))");
                } else if (pk == MB_PRIM_U128) {
                    mb_strbuf_push_cstr(&sb, (e->prim_const_u64 == 0u) ? "mb_u128_from_u64(UINT64_C(0))" : "mb_u128_max()");
                } else if (pk == MB_PRIM_I128) {
                    mb_strbuf_push_cstr(&sb, (e->prim_const_i64 < 0) ? "mb_i128_min()" : "mb_i128_max()");
                } else if (mb_prim_is_signed(pk) && e->prim_const_i64 < 0) {
                    if (pk == MB_PRIM_I64 && e->prim_const_i64 == INT64_MIN) {
                        mb_strbuf_push_cstr(&sb, "INT64_MIN");
                    } else if (pk == MB_PRIM_I32 && e->prim_const_i64 == INT32_MIN) {
                        mb_strbuf_push_cstr(&sb, "INT32_MIN");
                    } else if (pk == MB_PRIM_I16 && e->prim_const_i64 == INT16_MIN) {
                        mb_strbuf_push_cstr(&sb, "INT16_MIN");
                    } else if (pk == MB_PRIM_I8 && e->prim_const_i64 == INT8_MIN) {
                        mb_strbuf_push_cstr(&sb, "INT8_MIN");
                    } else {
                        mb_strbuf_push_cstr(&sb, "PTRDIFF_MIN");
                    }
                } else {
                    uint64_t uv = mb_prim_is_signed(pk) ? (uint64_t)e->prim_const_i64 : e->prim_const_u64;
                    push_int_lit_typed(&sb, uv, pk);
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            {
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
                if (e->elems[i]->resolved_ty != NULL && e->elems[i]->resolved_ty->kind == MB_TY_ARRAY) {
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "._");
                    mb_strbuf_push_u64(em->out, (uint64_t)i);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, ev);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "._");
                    mb_strbuf_push_u64(em->out, (uint64_t)i);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else {
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "._");
                    mb_strbuf_push_u64(em->out, (uint64_t)i);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ev);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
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
            if (e->resolved_struct_idx >= 0 && e->lhs != NULL && e->rhs != NULL) {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr rv = emit_expr(em, e->rhs);
                MbStr tmp = em_fresh_tmp(em, "_mb_rng");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".start = ");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".end = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                return tmp;
            }
            return mb_str_empty();

        case MB_EXPR_TRY: {
            MbStr lv = emit_expr(em, e->lhs);
            MbStr tmp = em_fresh_tmp(em, "_mb_try");
            const MbItem *src_en = em->prog->enums[e->resolved_enum_idx];
            int32_t ret_ei = (e->resolved_try_ret_enum_idx >= 0)
                                 ? e->resolved_try_ret_enum_idx
                                 : ((em->cur_fn != NULL && em->cur_fn->ret_ty != NULL)
                                        ? em->cur_fn->ret_ty->resolved_sym_idx
                                        : e->resolved_enum_idx);
            const MbItem *ret_en = em->prog->enums[ret_ei];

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
            mb_strbuf_push_cstr(em->out, "__TAG_Err) { ");
            if (ret_en->variant_count >= 2u && ret_en->variants[1].tuple_count >= 1u &&
                ret_en->variants[1].tuple_tys[0]->kind == MB_TY_NAMED &&
                mb_str_eq_cstr(ret_en->variants[1].tuple_tys[0]->name, "MbTryFromIntError") &&
                src_en->variant_count >= 2u && src_en->variants[1].tuple_count >= 1u &&
                src_en->variants[1].tuple_tys[0]->kind == MB_TY_PRIM &&
                src_en->variants[1].tuple_tys[0]->prim == MB_PRIM_UNIT) {
                mb_strbuf_push_cstr(em->out, "MbTryFromIntError _mb_tfe = { 0u }; return ");
                mb_strbuf_push_str(em->out, ret_en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err(_mb_tfe); }\n");
            } else if (e->resolved_fn_idx >= 0) {
                mb_strbuf_push_cstr(em->out, "return ");
                mb_strbuf_push_str(em->out, ret_en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err(");
                push_fn_c_name(em->out, em->prog->fns[e->resolved_fn_idx]);
                mb_strbuf_push_char(em->out, '(');
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".data.Err._0)); }\n");
            } else {
                mb_strbuf_push_cstr(em->out, "return ");
                mb_strbuf_push_str(em->out, ret_en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".data.Err._0); }\n");
            }

            mb_strbuf_init(&sb);
            mb_strbuf_push_char(&sb, '(');
            mb_strbuf_push_str(&sb, tmp);
            mb_strbuf_push_cstr(&sb, ".data.Ok._0)");
            res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return res;
        }

        case MB_EXPR_CLOSURE: {
            if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_FN_PTR && e->resolved_fn_idx >= 0) {
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, em->prog->fns[e->resolved_fn_idx]);
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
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
            const MbItem *cl_st = (e->resolved_struct_idx >= 0) ? em->prog->structs[e->resolved_struct_idx] : NULL;
            const MbItem *outer_cl_st = NULL;
            if (em->cur_fn != NULL && em->cur_fn->impl_type.len >= 10u &&
                memcmp(em->cur_fn->impl_type.ptr, "MbClosure_", 10u) == 0) {
                size_t si_k;
                for (si_k = 0u; si_k < em->prog->struct_count; si_k += 1u) {
                    if (mb_str_eq(em->prog->structs[si_k]->name, em->cur_fn->impl_type)) {
                        outer_cl_st = em->prog->structs[si_k];
                        break;
                    }
                }
            }
            for (i = 0u; i < e->closure_cap_count; i += 1u) {
                bool is_arr_cap = (cl_st != NULL && i < cl_st->field_count &&
                                   cl_st->fields[i].ty != NULL && cl_st->fields[i].ty->kind == MB_TY_ARRAY);
                bool from_outer_self = false;
                if (outer_cl_st != NULL) {
                    size_t oi;
                    bool is_param = false;
                    for (oi = 0u; oi < em->cur_fn->param_count; oi += 1u) {
                        if (mb_str_eq(em->cur_fn->params[oi].name, e->closure_cap_names[i])) {
                            is_param = true;
                            break;
                        }
                    }
                    if (!is_param) {
                        for (oi = 0u; oi < outer_cl_st->field_count; oi += 1u) {
                            if (mb_str_eq(outer_cl_st->fields[oi].name, e->closure_cap_names[i])) {
                                from_outer_self = true;
                                break;
                            }
                        }
                    }
                }
                em_indent(em);
                if (is_arr_cap) {
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '.');
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, ", ");
                    if (from_outer_self) { mb_strbuf_push_cstr(em->out, "self->"); }
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '.');
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else if (e->closure_cap_by_mut_ptr != NULL && e->closure_cap_by_mut_ptr[i]) {
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '.');
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, " = &(");
                    if (from_outer_self) { mb_strbuf_push_cstr(em->out, "self->"); }
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, ");\n");
                } else {
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_char(em->out, '.');
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (from_outer_self) { mb_strbuf_push_cstr(em->out, "self->"); }
                    mb_strbuf_push_str(em->out, e->closure_cap_names[i]);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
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
                    if (e->lhs->kind == MB_EXPR_BYTE_STR && e->resolved_ty != NULL &&
                        e->resolved_ty->kind == MB_TY_ARRAY) {
                        MbStr tmp = em_fresh_tmp(em, "_mb_bsa");
                        size_t bi;
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, tmp);
                        mb_strbuf_push_cstr(em->out, " = { ");
                        for (bi = 0u; bi < e->lhs->str_val.len; bi += 1u) {
                            if (bi > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                            mb_strbuf_push_cstr(em->out, "(uint8_t)");
                            mb_strbuf_push_u64(em->out, (uint64_t)(uint8_t)e->lhs->str_val.ptr[bi]);
                            mb_strbuf_push_char(em->out, 'u');
                        }
                        if (e->lhs->str_val.len == 0u) {
                            mb_strbuf_push_cstr(em->out, "0u");
                        }
                        mb_strbuf_push_cstr(em->out, " };\n");
                        mb_strbuf_free(&sb);
                        return tmp;
                    }
                    if ((e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_SLICE) ||
                        (e->resolved_ty != NULL && e->resolved_ty->is_dst_struct) ||
                        (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_SLICE &&
                         !(e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF))) {
                        mb_strbuf_free(&sb);
                        return opv;
                    }
                    mb_strbuf_push_cstr(&sb, "(*(");
                    mb_strbuf_push_str(&sb, opv);
                    mb_strbuf_push_cstr(&sb, "))");
                } else if (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT ||
                           e->un_op == MB_UN_RAW_CONST || e->un_op == MB_UN_RAW_MUT) {
                    if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_SLICE &&
                        e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                        MbStr tmp = em_fresh_tmp(em, "_mb_sl");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, tmp);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".ptr = ");
                        if (e->lhs->resolved_ty->array_len == 0u) {
                            mb_strbuf_push_cstr(em->out, "NULL");
                        } else {
                            mb_strbuf_push_str(em->out, opv);
                        }
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".len = ");
                        mb_strbuf_push_u64(em->out, e->lhs->resolved_ty->array_len);
                        mb_strbuf_push_cstr(em->out, "u;\n");
                        mb_strbuf_free(&sb);
                        return tmp;
                    }
                    if (e->lhs->kind == MB_EXPR_INDEX && e->lhs->is_slice_range_index &&
                        (e->resolved_ty->kind == MB_TY_SLICE ||
                         (e->resolved_ty->kind == MB_TY_REF && e->resolved_ty->inner != NULL &&
                          e->resolved_ty->inner->kind == MB_TY_PRIM && e->resolved_ty->inner->prim == MB_PRIM_STR))) {
                        mb_strbuf_free(&sb);
                        return emit_coerce(em, opv, e->lhs->resolved_ty, e->resolved_ty);
                    }
                    if (e->resolved_ty != NULL &&
                        ((e->resolved_ty->kind == MB_TY_REF && e->resolved_ty->inner != NULL &&
                          e->resolved_ty->inner->is_dst_struct) ||
                         (e->resolved_ty->kind == MB_TY_SLICE && e->lhs->resolved_ty != NULL &&
                          e->lhs->resolved_ty->kind == MB_TY_SLICE))) {
                        mb_strbuf_free(&sb);
                        return emit_coerce(em, opv, e->lhs->resolved_ty, e->resolved_ty);
                    }
                    if (e->lhs->kind != MB_EXPR_IDENT && e->lhs->kind != MB_EXPR_FIELD &&
                        e->lhs->kind != MB_EXPR_INDEX && e->lhs->kind != MB_EXPR_TUPLE_INDEX &&
                        !(e->lhs->kind == MB_EXPR_UNARY && e->lhs->un_op == MB_UN_DEREF)) {
                        MbStr tmp = em_fresh_tmp(em, "_mb_rv");
                        em_indent(em);
                        push_c_decl(em->out, e->lhs->resolved_ty, tmp);
                        if (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                            mb_strbuf_push_cstr(em->out, ";\n");
                            em_indent(em);
                            mb_strbuf_push_cstr(em->out, "memcpy(");
                            mb_strbuf_push_str(em->out, tmp);
                            mb_strbuf_push_cstr(em->out, ", ");
                            mb_strbuf_push_str(em->out, opv);
                            mb_strbuf_push_cstr(em->out, ", sizeof(");
                            mb_strbuf_push_str(em->out, tmp);
                            mb_strbuf_push_cstr(em->out, "));\n");
                        } else {
                            mb_strbuf_push_cstr(em->out, " = ");
                            mb_strbuf_push_str(em->out, opv);
                            mb_strbuf_push_cstr(em->out, ";\n");
                        }
                        mb_strbuf_push_cstr(&sb, "(&");
                        mb_strbuf_push_str(&sb, tmp);
                        mb_strbuf_push_char(&sb, ')');
                        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                        mb_strbuf_free(&sb);
                        return res;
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
            bool src_u128 = (src != NULL && src->kind == MB_TY_PRIM && src->prim == MB_PRIM_U128);
            bool src_i128 = (src != NULL && src->kind == MB_TY_PRIM && src->prim == MB_PRIM_I128);
            bool dst_u128 = (dst != NULL && dst->kind == MB_TY_PRIM && dst->prim == MB_PRIM_U128);
            bool dst_i128 = (dst != NULL && dst->kind == MB_TY_PRIM && dst->prim == MB_PRIM_I128);
            bool src_fat = (src != NULL &&
                            (src->kind == MB_TY_SLICE || src->is_dst_struct ||
                             ((src->kind == MB_TY_RAW_PTR || src->kind == MB_TY_REF) && src->inner != NULL &&
                              (src->inner->kind == MB_TY_SLICE || src->inner->is_dst_struct))));
            bool dst_fat = (dst != NULL &&
                            (dst->kind == MB_TY_SLICE || dst->is_dst_struct ||
                             ((dst->kind == MB_TY_RAW_PTR || dst->kind == MB_TY_REF) && dst->inner != NULL &&
                              (dst->inner->kind == MB_TY_SLICE || dst->inner->is_dst_struct))));
            mb_strbuf_init(&sb);
            if (src != NULL && src->kind == MB_TY_NAMED && src->is_enum_ty &&
                dst != NULL && dst->kind == MB_TY_PRIM) {
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, dst);
                mb_strbuf_push_cstr(&sb, ")((");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_cstr(&sb, ").tag))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (src_fat && dst_fat) {
                MbStr fsrc = em_fresh_tmp(em, "_mb_fsrc");
                MbStr fdst = em_fresh_tmp(em, "_mb_fdst");
                em_indent(em);
                push_c_decl(em->out, src, fsrc);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, dst, fdst);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memcpy(&");
                mb_strbuf_push_str(em->out, fdst);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, fsrc);
                mb_strbuf_push_cstr(em->out, ", sizeof(");
                mb_strbuf_push_str(em->out, fdst);
                mb_strbuf_push_cstr(em->out, "));\n");
                mb_strbuf_free(&sb);
                return fdst;
            }
            if (src_fat && !dst_fat) {
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, dst);
                mb_strbuf_push_cstr(&sb, ")(uintptr_t)((");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_cstr(&sb, ").ptr))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (dst_u128) {
                if (src_u128) {
                    mb_strbuf_push_str(&sb, v);
                } else if (src_i128) {
                    mb_strbuf_push_cstr(&sb, "mb_u128_from_i128(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_char(&sb, ')');
                } else if (src != NULL && src->kind == MB_TY_PRIM && mb_prim_is_signed(src->prim)) {
                    mb_strbuf_push_cstr(&sb, "mb_u128_from_i64((int64_t)(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_cstr(&sb, "))");
                } else {
                    mb_strbuf_push_cstr(&sb, "mb_u128_from_u64((uint64_t)(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_cstr(&sb, "))");
                }
            } else if (dst_i128) {
                if (src_i128) {
                    mb_strbuf_push_str(&sb, v);
                } else if (src_u128) {
                    mb_strbuf_push_cstr(&sb, "mb_i128_from_u128(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_char(&sb, ')');
                } else if (src != NULL && src->kind == MB_TY_PRIM && mb_prim_is_signed(src->prim)) {
                    mb_strbuf_push_cstr(&sb, "mb_i128_from_i64((int64_t)(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_cstr(&sb, "))");
                } else {
                    mb_strbuf_push_cstr(&sb, "mb_i128_from_u64((uint64_t)(");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_cstr(&sb, "))");
                }
            } else if (src_u128 || src_i128) {
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, dst);
                mb_strbuf_push_cstr(&sb, ")(");
                mb_strbuf_push_cstr(&sb, src_u128 ? "mb_u128_to_u64(" : "mb_i128_to_i64(");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_cstr(&sb, ")))");
            } else {
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, dst);
                mb_strbuf_push_cstr(&sb, ")");
                if (src_ptr != dst_ptr) {
                    mb_strbuf_push_cstr(&sb, "(uintptr_t)");
                }
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_cstr(&sb, "))");
            }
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

            if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_IDENT &&
                mb_str_eq_cstr(e->lhs->name, "_")) {
                MbStr rv = emit_expr(em, e->rhs);
                if (rv.len > 0u) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                return mb_str_empty();
            }
            if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_TUPLE) {
                MbStr rv = emit_expr(em, e->rhs);
                MbStr ta = em_fresh_tmp(em, "_mb_ta");
                size_t ti;
                em_indent(em);
                push_c_decl(em->out, e->rhs->resolved_ty, ta);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                for (ti = 0u; ti < e->lhs->elem_count; ti += 1u) {
                    MbStr lv = emit_expr(em, e->lhs->elems[ti]);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, lv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ta);
                    mb_strbuf_push_cstr(em->out, "._");
                    mb_strbuf_push_u64(em->out, (uint64_t)ti);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                return mb_str_empty();
            }
            if (e->bin_op == MB_BIN_ASSIGN) {
                MbStr lv = emit_expr(em, e->lhs);
                MbStr rv = emit_expr(em, e->rhs);
                if (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, lv);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, lv);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    return mb_str_empty();
                }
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
                const MbType *cty = e->lhs->resolved_ty;
                const char *cop = "==";
                if ((e->bin_op == MB_BIN_EQ || e->bin_op == MB_BIN_NE) && cty != NULL &&
                    (cty->kind == MB_TY_NAMED || cty->kind == MB_TY_TUPLE ||
                     cty->kind == MB_TY_REF || cty->kind == MB_TY_SLICE)) {
                    MbStr lt = em_fresh_tmp(em, "_mb_eql");
                    MbStr rt = em_fresh_tmp(em, "_mb_eqr");
                    MbStr out = em_fresh_tmp(em, "_mb_eqv");
                    em_indent(em);
                    push_c_decl(em->out, cty, lt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, lv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, cty, rt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = false;\n");
                    if (cty->kind == MB_TY_REF && cty->inner != NULL &&
                        cty->inner->kind == MB_TY_PRIM && cty->inner->prim == MB_PRIM_STR) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = (");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len == ");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ".len && (");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len) == 0));\n");
                    } else if (cty->kind == MB_TY_REF && cty->inner != NULL && cty->inner->is_dst_struct &&
                               cty->inner->resolved_sym_idx >= 0) {
                        const MbItem *dst_st = em->prog->structs[cty->inner->resolved_sym_idx];
                        MbStr fld = (dst_st->field_count > 0u) ? dst_st->fields[0].name : mb_str_from_cstr("_0");
                        const MbType *fty = (dst_st->field_count > 0u) ? dst_st->fields[0].ty : NULL;
                        /* Unwrap nested transparent DST wrappers (e.g. HostPath -> OsStr -> &[u8]) */
                        MbStrBuf lpath, rpath;
                        mb_strbuf_init(&lpath);
                        mb_strbuf_init(&rpath);
                        mb_strbuf_push_str(&lpath, lt);
                        mb_strbuf_push_str(&rpath, rt);
                        while (fty != NULL && fty->kind == MB_TY_NAMED && fty->is_dst_struct && fty->resolved_sym_idx >= 0) {
                            const MbItem *nst = em->prog->structs[fty->resolved_sym_idx];
                            mb_strbuf_push_char(&lpath, '.');
                            mb_strbuf_push_str(&lpath, fld);
                            mb_strbuf_push_char(&rpath, '.');
                            mb_strbuf_push_str(&rpath, fld);
                            fld = (nst->field_count > 0u) ? nst->fields[0].name : mb_str_from_cstr("_0");
                            fty = (nst->field_count > 0u) ? nst->fields[0].ty : NULL;
                        }
                        mb_strbuf_push_char(&lpath, '.');
                        mb_strbuf_push_str(&lpath, fld);
                        mb_strbuf_push_char(&rpath, '.');
                        mb_strbuf_push_str(&rpath, fld);
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = (");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&lpath));
                        mb_strbuf_push_cstr(em->out, ".len == ");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&rpath));
                        mb_strbuf_push_cstr(em->out, ".len && (");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&lpath));
                        mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&lpath));
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&rpath));
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, mb_strbuf_as_str(&lpath));
                        mb_strbuf_push_cstr(em->out, ".len) == 0));\n");
                        mb_strbuf_free(&lpath);
                        mb_strbuf_free(&rpath);
                    } else if (cty->kind == MB_TY_REF && cty->inner != NULL) {
                        const MbType *cur_r = cty;
                        size_t stars = 0u;
                        size_t si_r;
                        while (cur_r != NULL && cur_r->kind == MB_TY_REF &&
                               !(cur_r->inner != NULL && cur_r->inner->kind == MB_TY_PRIM && cur_r->inner->prim == MB_PRIM_STR)) {
                            stars += 1u;
                            cur_r = cur_r->inner;
                        }
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = (");
                        for (si_r = 0u; si_r < stars; si_r += 1u) { mb_strbuf_push_char(em->out, '*'); }
                        mb_strbuf_push_char(em->out, '(');
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ") == ");
                        for (si_r = 0u; si_r < stars; si_r += 1u) { mb_strbuf_push_char(em->out, '*'); }
                        mb_strbuf_push_char(em->out, '(');
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, "));\n");
                    } else if (cty->kind == MB_TY_SLICE) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = (");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len == ");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ".len && (");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".len * sizeof(*");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".ptr)) == 0));\n");
                    } else if (cty->kind == MB_TY_NAMED && cty->is_enum_ty && cty->resolved_sym_idx >= 0) {
                        const MbItem *en = em->prog->enums[cty->resolved_sym_idx];
                        size_t vi;
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "if (");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ".tag == ");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ".tag) {\n");
                        em->indent += 1u;
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = true;\n");
                        for (vi = 0u; vi < en->variant_count; vi += 1u) {
                            const MbVariantDecl *vd = &en->variants[vi];
                            if (vd->kind == MB_VAR_TUPLE && vd->tuple_count > 0u) {
                                size_t k;
                                em_indent(em);
                                mb_strbuf_push_cstr(em->out, "if (");
                                mb_strbuf_push_str(em->out, lt);
                                mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                                mb_strbuf_push_str(em->out, en->name);
                                mb_strbuf_push_cstr(em->out, "__TAG_");
                                mb_strbuf_push_str(em->out, vd->name);
                                mb_strbuf_push_cstr(em->out, ") { ");
                                mb_strbuf_push_str(em->out, out);
                                mb_strbuf_push_cstr(em->out, " = ");
                                for (k = 0u; k < vd->tuple_count; k += 1u) {
                                    const MbType *ft = vd->tuple_tys[k];
                                    bool is_ref_val = (ft != NULL && ft->kind == MB_TY_REF &&
                                                       !(ft->inner != NULL && ft->inner->kind == MB_TY_PRIM && ft->inner->prim == MB_PRIM_STR));
                                    bool is_str_val = (ft != NULL && ((ft->kind == MB_TY_REF &&
                                                       ft->inner != NULL && ft->inner->kind == MB_TY_PRIM && ft->inner->prim == MB_PRIM_STR) ||
                                                       ft->kind == MB_TY_SLICE));
                                    if (k > 0u) { mb_strbuf_push_cstr(em->out, " && "); }
                                    if (is_str_val) {
                                        mb_strbuf_push_cstr(em->out, "(");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".len == ");
                                        mb_strbuf_push_str(em->out, rt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".len && (");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                                        mb_strbuf_push_str(em->out, rt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".ptr, ");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".len * sizeof(*");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ".ptr)) == 0))");
                                    } else if (ft != NULL && (ft->kind == MB_TY_NAMED || ft->kind == MB_TY_TUPLE)) {
                                        mb_strbuf_push_cstr(em->out, "(memcmp(&");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ", &");
                                        mb_strbuf_push_str(em->out, rt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, ")) == 0)");
                                    } else {
                                        mb_strbuf_push_cstr(em->out, is_ref_val ? "(*(" : "(");
                                        mb_strbuf_push_str(em->out, lt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, is_ref_val ? ") == *(" : " == ");
                                        mb_strbuf_push_str(em->out, rt);
                                        mb_strbuf_push_cstr(em->out, ".data.");
                                        mb_strbuf_push_str(em->out, vd->name);
                                        mb_strbuf_push_cstr(em->out, "._");
                                        mb_strbuf_push_u64(em->out, (uint64_t)k);
                                        mb_strbuf_push_cstr(em->out, is_ref_val ? "))" : ")");
                                    }
                                }
                                mb_strbuf_push_cstr(em->out, "; }\n");
                            }
                        }
                        em->indent -= 1u;
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "}\n");
                    } else {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = (memcmp(&");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ", &");
                        mb_strbuf_push_str(em->out, rt);
                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                        mb_strbuf_push_str(em->out, lt);
                        mb_strbuf_push_cstr(em->out, ")) == 0);\n");
                    }
                    if (e->bin_op == MB_BIN_NE) {
                        mb_strbuf_init(&sb);
                        mb_strbuf_push_cstr(&sb, "(!");
                        mb_strbuf_push_str(&sb, out);
                        mb_strbuf_push_char(&sb, ')');
                        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                        mb_strbuf_free(&sb);
                        return res;
                    }
                    return out;
                }
                if (e->bin_op >= MB_BIN_EQ && e->bin_op <= MB_BIN_GE && cty != NULL &&
                    cty->kind == MB_TY_NAMED && mb_str_eq_cstr(cty->name, "MbDuration")) {
                    const char *rel = (e->bin_op == MB_BIN_EQ) ? "== 0" :
                                      (e->bin_op == MB_BIN_NE) ? "!= 0" :
                                      (e->bin_op == MB_BIN_LT) ? "< 0" :
                                      (e->bin_op == MB_BIN_LE) ? "<= 0" :
                                      (e->bin_op == MB_BIN_GT) ? "> 0" : ">= 0";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(MbDuration__cmp(");
                    mb_strbuf_push_str(&sb, lv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ") ");
                    mb_strbuf_push_cstr(&sb, rel);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->bin_op >= MB_BIN_LT && e->bin_op <= MB_BIN_GE && cty != NULL &&
                    cty->kind == MB_TY_REF && cty->inner != NULL &&
                    cty->inner->kind == MB_TY_PRIM && cty->inner->prim == MB_PRIM_STR) {
                    const char *rel = (e->bin_op == MB_BIN_LT) ? "< 0" :
                                      (e->bin_op == MB_BIN_LE) ? "<= 0" :
                                      (e->bin_op == MB_BIN_GT) ? "> 0" : ">= 0";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((int)mb_str_slice_cmp(");
                    mb_strbuf_push_str(&sb, lv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ") ");
                    mb_strbuf_push_cstr(&sb, rel);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->bin_op >= MB_BIN_EQ && e->bin_op <= MB_BIN_GE && cty != NULL &&
                    cty->kind == MB_TY_NAMED && mb_str_eq_cstr(cty->name, "MbDuration")) {
                    const char *rel = (e->bin_op == MB_BIN_EQ) ? "== 0" :
                                      (e->bin_op == MB_BIN_NE) ? "!= 0" :
                                      (e->bin_op == MB_BIN_LT) ? "< 0" :
                                      (e->bin_op == MB_BIN_LE) ? "<= 0" :
                                      (e->bin_op == MB_BIN_GT) ? "> 0" : ">= 0";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(MbDuration__cmp(");
                    mb_strbuf_push_str(&sb, lv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ") ");
                    mb_strbuf_push_cstr(&sb, rel);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->bin_op >= MB_BIN_LT && e->bin_op <= MB_BIN_GE && cty != NULL &&
                    cty->kind == MB_TY_NAMED && !cty->is_enum_ty && cty->resolved_sym_idx >= 0) {
                    const MbItem *st = em->prog->structs[cty->resolved_sym_idx];
                    if (st->field_count > 0u) {
                        MbStr lt = em_fresh_tmp(em, "_mb_cml");
                        MbStr rt = em_fresh_tmp(em, "_mb_cmr");
                        MbStr cmp_t = em_fresh_tmp(em, "_mb_cmp");
                        size_t fi;
                        const char *rel = (e->bin_op == MB_BIN_LT) ? "< 0" :
                                          (e->bin_op == MB_BIN_LE) ? "<= 0" :
                                          (e->bin_op == MB_BIN_GT) ? "> 0" : ">= 0";
                        em_indent(em);
                        push_c_decl(em->out, cty, lt);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, lv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        push_c_decl(em->out, cty, rt);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "int ");
                        mb_strbuf_push_str(em->out, cmp_t);
                        mb_strbuf_push_cstr(em->out, " = 0;\n");
                        for (fi = 0u; fi < st->field_count; fi += 1u) {
                            em_indent(em);
                            mb_strbuf_push_cstr(em->out, "if (");
                            mb_strbuf_push_str(em->out, cmp_t);
                            mb_strbuf_push_cstr(em->out, " == 0) { ");
                            mb_strbuf_push_str(em->out, cmp_t);
                            mb_strbuf_push_cstr(em->out, " = (");
                            mb_strbuf_push_str(em->out, lt);
                            mb_strbuf_push_char(em->out, '.');
                            mb_strbuf_push_str(em->out, st->fields[fi].name);
                            mb_strbuf_push_cstr(em->out, " < ");
                            mb_strbuf_push_str(em->out, rt);
                            mb_strbuf_push_char(em->out, '.');
                            mb_strbuf_push_str(em->out, st->fields[fi].name);
                            mb_strbuf_push_cstr(em->out, ") ? -1 : ((");
                            mb_strbuf_push_str(em->out, lt);
                            mb_strbuf_push_char(em->out, '.');
                            mb_strbuf_push_str(em->out, st->fields[fi].name);
                            mb_strbuf_push_cstr(em->out, " > ");
                            mb_strbuf_push_str(em->out, rt);
                            mb_strbuf_push_char(em->out, '.');
                            mb_strbuf_push_str(em->out, st->fields[fi].name);
                            mb_strbuf_push_cstr(em->out, ") ? 1 : 0); }\n");
                        }
                        mb_strbuf_init(&sb);
                        mb_strbuf_push_char(&sb, '(');
                        mb_strbuf_push_str(&sb, cmp_t);
                        mb_strbuf_push_char(&sb, ' ');
                        mb_strbuf_push_cstr(&sb, rel);
                        mb_strbuf_push_char(&sb, ')');
                        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                        mb_strbuf_free(&sb);
                        return res;
                    }
                }
                switch (e->bin_op) {
                    case MB_BIN_EQ: cop = "=="; break;
                    case MB_BIN_NE: cop = "!="; break;
                    case MB_BIN_LT: cop = "<"; break;
                    case MB_BIN_LE: cop = "<="; break;
                    case MB_BIN_GT: cop = ">"; break;
                    case MB_BIN_GE: cop = ">="; break;
                    default: break;
                }
                if (cty != NULL && cty->kind == MB_TY_PRIM &&
                    (cty->prim == MB_PRIM_U128 || cty->prim == MB_PRIM_I128)) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, cty->prim == MB_PRIM_U128 ? "(mb_u128_cmp(" : "(mb_i128_cmp(");
                    mb_strbuf_push_str(&sb, lv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ") ");
                    mb_strbuf_push_cstr(&sb, cop);
                    mb_strbuf_push_cstr(&sb, " 0)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (cty != NULL && cty->kind == MB_TY_NAMED && cty->is_enum_ty) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, lv);
                    mb_strbuf_push_cstr(&sb, ").tag ");
                    mb_strbuf_push_cstr(&sb, cop);
                    mb_strbuf_push_cstr(&sb, " (");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ").tag)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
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
                if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_NAMED &&
                    !e->resolved_ty->is_enum_ty && e->resolved_ty->resolved_sym_idx >= 0) {
                    const MbItem *sst = em->prog->structs[e->resolved_ty->resolved_sym_idx];
                    if (sst->name.len > 6u && memcmp(sst->name.ptr, "Simd__", 6u) == 0 &&
                        sst->field_count == 1u && sst->fields[0].ty != NULL &&
                        sst->fields[0].ty->kind == MB_TY_ARRAY) {
                        MbStr sl = em_fresh_tmp(em, "_mb_sml");
                        MbStr sr = em_fresh_tmp(em, "_mb_smr");
                        MbStr so = em_fresh_tmp(em, "_mb_smo");
                        MbStr si = em_fresh_tmp(em, "_mb_smi");
                        const char *sop = "+";
                        switch (e->bin_op) {
                            case MB_BIN_ADD: sop = "+"; break;
                            case MB_BIN_SUB: sop = "-"; break;
                            case MB_BIN_MUL: sop = "*"; break;
                            case MB_BIN_BIT_AND: sop = "&"; break;
                            case MB_BIN_BIT_OR: sop = "|"; break;
                            case MB_BIN_BIT_XOR: sop = "^"; break;
                            case MB_BIN_SHL: sop = "<<"; break;
                            case MB_BIN_SHR: sop = ">>"; break;
                            default: sop = "+"; break;
                        }
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, sl);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, lv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, sr);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, so);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, " = 0u; ");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, " < ");
                        mb_strbuf_push_u64(em->out, sst->fields[0].ty->array_len);
                        mb_strbuf_push_cstr(em->out, "u; ");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, " += 1u) { ");
                        mb_strbuf_push_str(em->out, so);
                        mb_strbuf_push_cstr(em->out, ".lanes[");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, "] = (");
                        push_c_type(em->out, sst->fields[0].ty->inner);
                        mb_strbuf_push_cstr(em->out, ")(");
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_cstr(em->out, ".lanes[");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, "] ");
                        mb_strbuf_push_cstr(em->out, sop);
                        mb_strbuf_push_cstr(em->out, " ");
                        mb_strbuf_push_str(em->out, sr);
                        mb_strbuf_push_cstr(em->out, ".lanes[");
                        mb_strbuf_push_str(em->out, si);
                        mb_strbuf_push_cstr(em->out, "]); }\n");
                        return so;
                    }
                }
                return emit_checked_binop(em, e->bin_op, lv, rv, e->resolved_ty, e->span);
            }
        }

        case MB_EXPR_CALL: {
            size_t i;
            MbStr *arg_strs = NULL;

            if (e->rt_method == MB_RT_SIMD_FROM_ARRAY || e->rt_method == MB_RT_SIMD_SPLAT ||
                e->rt_method == MB_RT_SIMD_FROM_SLICE || e->rt_method == MB_RT_SIMD_FROM_NE_BYTES ||
                e->rt_method == MB_RT_SIMD_FROM_LE_BYTES || e->rt_method == MB_RT_SIMD_SWIZZLE_BYTES) {
                MbStr av = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_sm");
                const MbItem *sst = em->prog->structs[e->resolved_ty->resolved_sym_idx];
                size_t lanes = sst->fields[0].ty->array_len;
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->rt_method == MB_RT_SIMD_FROM_ARRAY) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes, ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes));\n");
                } else if (e->rt_method == MB_RT_SIMD_SPLAT) {
                    MbStr vt = em_fresh_tmp(em, "_mb_spv");
                    MbStr si = em_fresh_tmp(em, "_mb_spi");
                    em_indent(em);
                    push_c_decl(em->out, sst->fields[0].ty->inner, vt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes[");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, vt);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                } else if (e->rt_method == MB_RT_SIMD_FROM_SLICE) {
                    bool is_ref_arr = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_REF &&
                                       e->args[0]->resolved_ty->inner != NULL &&
                                       e->args[0]->resolved_ty->inner->kind == MB_TY_ARRAY);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes, ");
                    if (is_ref_arr) {
                        mb_strbuf_push_cstr(em->out, "(*(");
                        mb_strbuf_push_str(em->out, av);
                        mb_strbuf_push_cstr(em->out, "))");
                    } else {
                        mb_strbuf_push_cstr(em->out, "(");
                        mb_strbuf_push_str(em->out, av);
                        mb_strbuf_push_cstr(em->out, ").ptr");
                    }
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes));\n");
                } else if (e->rt_method == MB_RT_SIMD_FROM_NE_BYTES || e->rt_method == MB_RT_SIMD_FROM_LE_BYTES) {
                    MbStr bt = em_fresh_tmp(em, "_mb_snb");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, bt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes, ");
                    mb_strbuf_push_str(em->out, bt);
                    mb_strbuf_push_cstr(em->out, ".lanes, sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes));\n");
                } else {
                    MbStr bt = em_fresh_tmp(em, "_mb_swb");
                    MbStr si = em_fresh_tmp(em, "_mb_swi");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, bt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes[");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, bt);
                    mb_strbuf_push_cstr(em->out, ".lanes[(");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " / 4u) * 4u + ((");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " % 4u + ");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u) % 4u)]; }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_ARRAY_TRY_FROM) {
                MbStr slv = emit_expr(em, e->args[0]);
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr slt = em_fresh_tmp(em, "_mb_tf");
                MbStr out = em_fresh_tmp(em, "_mb_tfr");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, slt);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, slv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, slt);
                mb_strbuf_push_cstr(em->out, ".len == ((size_t)UINT64_C(");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "))) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Ok(");
                mb_strbuf_push_str(em->out, slt);
                mb_strbuf_push_cstr(em->out, ".ptr); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err((uint8_t)0u); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHAR_FROM_U32) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr av = emit_expr(em, e->args[0]);
                MbStr cp = em_fresh_tmp(em, "_mb_cp");
                MbStr out = em_fresh_tmp(em, "_mb_cho");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = (uint32_t)(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " <= 0x10FFFFu && !(");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " >= 0xD800u && ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " <= 0xDFFFu)) ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ") : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                return out;
            }
            if (e->rt_method == MB_RT_ARRAY_FROM_FN) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr cl = em_fresh_tmp(em, "_mb_afc");
                MbStr out = em_fresh_tmp(em, "_mb_afa");
                MbStr idx = em_fresh_tmp(em, "_mb_afi");
                bool elem_is_arr = (e->resolved_ty->inner != NULL && e->resolved_ty->inner->kind == MB_TY_ARRAY);
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, cl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                if (elem_is_arr) {
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]), &(");
                    mb_strbuf_push_str(em->out, cl);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "); }\n");
                } else {
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, cl);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "); }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_ITER_FROM_FN) {
                return emit_expr(em, e->args[0]);
            }
            if (e->rt_method == MB_RT_BUMP_NEW) {
                return mb_str_from_cstr("MbBumpAlloc__new()");
            }
            if (e->rt_method == MB_RT_PANIC) {
                MbStr msg = (e->arg_count > 0u && e->args[0]->kind == MB_EXPR_STR)
                                ? e->args[0]->str_val
                                : mb_str_from_cstr("panic");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "mb_panic_cstr(");
                push_c_string_lit(em->out, msg);
                mb_strbuf_push_cstr(em->out, ", ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); abort();\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_FMT_WRITE) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                if (e->arg_count > 0u) {
                    MbStr fv = emit_expr(em, e->args[0]);
                    const MbType *ft = e->args[0]->resolved_ty;
                    bool is_fmt = (ft != NULL && ft->kind == MB_TY_REF && ft->inner != NULL &&
                                   ft->inner->kind == MB_TY_NAMED &&
                                   mb_str_eq_cstr(ft->inner->name, "MbFmtFormatter"));
                    em_indent(em);
                    if (is_fmt) {
                        mb_strbuf_push_cstr(em->out, "(void)mb_fmt_write_cstr(");
                        mb_strbuf_push_str(em->out, fv);
                        mb_strbuf_push_cstr(em->out, ", \"\", 0u);\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, "(void)(");
                        mb_strbuf_push_str(em->out, fv);
                        mb_strbuf_push_cstr(em->out, ");\n");
                    }
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_str(&sb, en->name);
                mb_strbuf_push_cstr(&sb, "__make_Ok((uint8_t)0u)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_READ_UNALIGNED) {
                MbStr pv = emit_expr(em, e->args[0]);
                MbStr tmp = em_fresh_tmp(em, "_mb_ru");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memcpy(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", (const void *)(");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, "), sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                return tmp;
            }
            if (e->rt_method == MB_RT_PTR_WRITE_UNALIGNED) {
                MbStr pv = emit_expr(em, e->args[0]);
                MbStr vv = emit_expr(em, e->args[1]);
                MbStr tmp = em_fresh_tmp(em, "_mb_wu");
                em_indent(em);
                push_c_decl(em->out, e->args[1]->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, vv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memcpy((void *)(");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, "), &");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_DROPGUARD_NEW) {
                MbStr vv = mb_type_is_unit(e->args[0]->resolved_ty) ? mb_str_from_cstr("(uint8_t)0u") : emit_expr(em, e->args[0]);
                MbStr fv = emit_expr(em, e->args[1]);
                MbStr out = em_fresh_tmp(em, "_mb_dg");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".value = ");
                mb_strbuf_push_str(em->out, vv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".f = ");
                mb_strbuf_push_str(em->out, fv);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_DROPGUARD_DISMISS) {
                MbStr gv = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, gv);
                mb_strbuf_push_cstr(&sb, ").value");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_FROM_REF) {
                MbStr av = emit_expr(em, e->args[0]);
                if (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_SLICE) {
                    return av;
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(");
                mb_strbuf_push_str(&sb, av);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_NULL || e->rt_method == MB_RT_PTR_NULL_MUT) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")NULL)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_COPY_NONOVERLAPPING || e->rt_method == MB_RT_PTR_COPY) {
                MbStr src = emit_expr(em, e->args[0]);
                MbStr dst = emit_expr(em, e->args[1]);
                MbStr cnt = emit_expr(em, e->args[2]);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if ((");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, e->rt_method == MB_RT_PTR_COPY
                                                 ? ") > 0u) { memmove((void *)("
                                                 : ") > 0u) { memcpy((void *)(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, "), (const void *)(");
                mb_strbuf_push_str(em->out, src);
                mb_strbuf_push_cstr(em->out, "), (size_t)(");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, ") * sizeof(*(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, "))); }\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_PTR_WRITE_BYTES) {
                MbStr dst = emit_expr(em, e->args[0]);
                MbStr val = emit_expr(em, e->args[1]);
                MbStr cnt = emit_expr(em, e->args[2]);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if ((");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, ") > 0u) { memset((void *)(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, "), (int)(");
                mb_strbuf_push_str(em->out, val);
                mb_strbuf_push_cstr(em->out, "), (size_t)(");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, ") * sizeof(*(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, "))); }\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_PTR_EQ) {
                MbStr a = emit_expr(em, e->args[0]);
                MbStr b = emit_expr(em, e->args[1]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((const void *)(");
                mb_strbuf_push_str(&sb, a);
                mb_strbuf_push_cstr(&sb, ") == (const void *)(");
                mb_strbuf_push_str(&sb, b);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_FROM_RAW_PARTS) {
                MbStr p = emit_expr(em, e->args[0]);
                MbStr m = emit_expr(em, e->args[1]);
                MbStr out = em_fresh_tmp(em, "_mb_prp");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                if (e->resolved_ty != NULL && e->resolved_ty->inner != NULL &&
                    e->resolved_ty->inner->kind == MB_TY_DYN_TRAIT) {
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data = (void *)(uintptr_t)(");
                    mb_strbuf_push_str(em->out, p);
                    mb_strbuf_push_cstr(em->out, "); ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".vtable = (const MbVtable_");
                    mb_strbuf_push_str(em->out, e->resolved_ty->inner->name);
                    mb_strbuf_push_cstr(em->out, " *)(uintptr_t)((");
                    mb_strbuf_push_str(em->out, m);
                    mb_strbuf_push_cstr(em->out, ").ptr);\n");
                } else {
                    mb_strbuf_push_cstr(em->out, " = (");
                    push_c_type(em->out, e->resolved_ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, p);
                    mb_strbuf_push_cstr(em->out, "); (void)(");
                    mb_strbuf_push_str(em->out, m);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_FROM_RAW_PARTS) {
                MbStr p = emit_expr(em, e->args[0]);
                MbStr l = emit_expr(em, e->args[1]);
                MbStr out = em_fresh_tmp(em, "_mb_srp");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                mb_strbuf_push_str(em->out, p);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = (size_t)(");
                mb_strbuf_push_str(em->out, l);
                mb_strbuf_push_cstr(em->out, ");\n");
                return out;
            }
            if (e->rt_method == MB_RT_MEM_OFFSET_OF) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "offsetof(");
                push_c_type(&sb, e->rt_extra_ty);
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_str(&sb, e->rt_field_name);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_MEM_SIZE_OF || e->rt_method == MB_RT_MEM_ALIGN_OF) {
                mb_strbuf_init(&sb);
                if (e->rt_method == MB_RT_MEM_SIZE_OF) {
                    mb_strbuf_push_cstr(&sb, "sizeof(");
                    push_c_type(&sb, e->rt_extra_ty);
                    mb_strbuf_push_char(&sb, ')');
                } else {
                    mb_strbuf_push_cstr(&sb, "((size_t)8u)");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_MEM_SWAP) {
                MbStr a = emit_expr(em, e->args[0]);
                MbStr b = emit_expr(em, e->args[1]);
                const MbType *inner_t = e->args[0]->resolved_ty->inner;
                MbStr tmp = em_fresh_tmp(em, "_mb_sw");
                if (inner_t != NULL && inner_t->kind == MB_TY_ARRAY) {
                    em_indent(em);
                    push_c_decl(em->out, inner_t, tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                } else {
                    em_indent(em);
                    push_c_decl(em->out, inner_t, tmp);
                    mb_strbuf_push_cstr(em->out, " = *(");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "*(");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ") = *(");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "*(");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ") = ");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_MEM_REPLACE) {
                MbStr dst = emit_expr(em, e->args[0]);
                MbStr src = emit_expr(em, e->args[1]);
                MbStr tmp = em_fresh_tmp(em, "_mb_rep");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, " = *(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "*(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ") = ");
                mb_strbuf_push_str(em->out, src);
                mb_strbuf_push_cstr(em->out, ";\n");
                return tmp;
            }
            if (e->rt_method == MB_RT_STR_FROM_UTF8_UNCHECKED) {
                MbStr sv = em_fresh_tmp(em, "_mb_u8s");
                MbStr arg = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_st");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, arg);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = (const char *)");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_FROM_UTF8) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sv = em_fresh_tmp(em, "_mb_u8s");
                MbStr arg = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_u8r");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, arg);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; memset(&");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (mb_utf8_validate_ex(");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len, &");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".data.Err._0.valid_up_to, &");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".data.Err._0.error_len)) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_Ok; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".data.Ok._0.ptr = (const char *)");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".data.Ok._0.len = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len; } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_Err; }\n");
                return out;
            }
            if (e->rt_method == MB_RT_MEM_TAKE) {
                MbStr dst = emit_expr(em, e->args[0]);
                MbStr tmp = em_fresh_tmp(em, "_mb_tk");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, " = *(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(*(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ")));\n");
                return tmp;
            }
            if (e->rt_method == MB_RT_MEM_FORGET || e->rt_method == MB_RT_MEM_DROP) {
                MbStr v = emit_expr(em, e->args[0]);
                if (v.len > 0u) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, v);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_HINT_SPIN_LOOP) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "(void)0;\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_INT_TO_LE_METH) {
                return emit_expr(em, e->args[0]);
            }
            if (e->rt_method == MB_RT_NONZERO_NEW_UNCHECKED) {
                const MbItem *nst = em->prog->structs[e->resolved_struct_idx];
                MbStr v = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_nz");
                em_indent(em);
                mb_strbuf_push_str(em->out, nst->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, v);
                mb_strbuf_push_cstr(em->out, " };\n");
                return out;
            }
            if (e->rt_method == MB_RT_NONZERO_NEW) {
                const MbItem *nst = em->prog->structs[e->resolved_struct_idx];
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr v = emit_expr(em, e->args[0]);
                MbStr vt = em_fresh_tmp(em, "_mb_nzv");
                MbStr out = em_fresh_tmp(em, "_mb_nzo");
                em_indent(em);
                push_c_decl(em->out, nst->fields[0].ty, vt);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; memset(&");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, vt);
                mb_strbuf_push_cstr(em->out, " != 0) { ");
                mb_strbuf_push_str(em->out, nst->name);
                mb_strbuf_push_cstr(em->out, " _nz = { ");
                mb_strbuf_push_str(em->out, vt);
                mb_strbuf_push_cstr(em->out, " }; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_nz); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_FLOAT_FROM_BITS) {
                MbStr v = emit_expr(em, e->args[0]);
                bool is_f64 = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                               e->resolved_ty->prim == MB_PRIM_F64);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, is_f64 ? "mb_f64_from_bits(" : "mb_f32_from_bits(");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_NONNULL_SLICE_FROM_RAW_PARTS) {
                const MbItem *st = em->prog->structs[e->resolved_struct_idx];
                MbStr v0 = emit_expr(em, e->args[0]);
                MbStr v1 = emit_expr(em, e->args[1]);
                MbStr out = em_fresh_tmp(em, "_mb_nns");
                em_indent(em);
                mb_strbuf_push_str(em->out, st->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { { (");
                mb_strbuf_push_str(em->out, v0);
                mb_strbuf_push_cstr(em->out, ").ptr, ");
                mb_strbuf_push_str(em->out, v1);
                mb_strbuf_push_cstr(em->out, " } };\n");
                return out;
            }
            if (e->rt_method == MB_RT_DUR_FROM_NANOS || e->rt_method == MB_RT_DUR_FROM_SECS) {
                MbStr v = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_DUR_FROM_NANOS ? "MbDuration__from_nanos(" : "MbDuration__from_secs(");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_DUR_NEW) {
                MbStr v0 = emit_expr(em, e->args[0]);
                MbStr v1 = emit_expr(em, e->args[1]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "MbDuration__new(");
                mb_strbuf_push_str(&sb, v0);
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_str(&sb, v1);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_ORD_MIN || e->rt_method == MB_RT_ORD_MAX) {
                MbStr va = emit_expr(em, e->args[0]);
                MbStr vb = emit_expr(em, e->args[1]);
                MbStr ta = em_fresh_tmp(em, "_mb_oa");
                MbStr tb = em_fresh_tmp(em, "_mb_ob");
                const char *op = (e->rt_method == MB_RT_ORD_MIN) ? " <= " : " >= ";
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, ta);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, va);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, vb);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                if (e->resolved_ty->kind == MB_TY_NAMED && !e->resolved_ty->is_enum_ty &&
                    e->resolved_ty->resolved_sym_idx >= 0 &&
                    em->prog->structs[e->resolved_ty->resolved_sym_idx]->field_count == 1u) {
                    const MbItem *ost = em->prog->structs[e->resolved_ty->resolved_sym_idx];
                    mb_strbuf_push_str(&sb, ta);
                    mb_strbuf_push_char(&sb, '.');
                    mb_strbuf_push_str(&sb, ost->fields[0].name);
                    mb_strbuf_push_cstr(&sb, op);
                    mb_strbuf_push_str(&sb, tb);
                    mb_strbuf_push_char(&sb, '.');
                    mb_strbuf_push_str(&sb, ost->fields[0].name);
                } else {
                    mb_strbuf_push_str(&sb, ta);
                    mb_strbuf_push_cstr(&sb, op);
                    mb_strbuf_push_str(&sb, tb);
                }
                mb_strbuf_push_cstr(&sb, " ? ");
                mb_strbuf_push_str(&sb, ta);
                mb_strbuf_push_cstr(&sb, " : ");
                mb_strbuf_push_str(&sb, tb);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_LAYOUT_ARRAY) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr nv = emit_expr(em, e->args[0]);
                MbStr n_tmp = em_fresh_tmp(em, "_mb_lan");
                MbStr es_tmp = em_fresh_tmp(em, "_mb_lae");
                MbStr out = em_fresh_tmp(em, "_mb_lar");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, n_tmp);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, nv);
                mb_strbuf_push_cstr(em->out, "); size_t ");
                mb_strbuf_push_str(em->out, es_tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                if (e->rt_extra_ty != NULL && mb_type_is_unit(e->rt_extra_ty)) {
                    mb_strbuf_push_cstr(em->out, "0u");
                } else if (e->rt_extra_ty != NULL && e->rt_extra_ty->kind == MB_TY_ARRAY) {
                    mb_strbuf_push_cstr(em->out, "(sizeof(");
                    push_c_val_type(em->out, e->rt_extra_ty->inner);
                    mb_strbuf_push_cstr(em->out, ") * ");
                    mb_strbuf_push_u64(em->out, e->rt_extra_ty->array_len);
                    mb_strbuf_push_cstr(em->out, "u)");
                } else {
                    mb_strbuf_push_cstr(em->out, "sizeof(");
                    push_c_val_type(em->out, e->rt_extra_ty);
                    mb_strbuf_push_char(em->out, ')');
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, es_tmp);
                mb_strbuf_push_cstr(em->out, " > 0u && ");
                mb_strbuf_push_str(em->out, n_tmp);
                mb_strbuf_push_cstr(em->out, " > ((SIZE_MAX / 2u) / ");
                mb_strbuf_push_str(em->out, es_tmp);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err((uint8_t)0u); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Ok(MbLayout__from_size_align_unchecked(");
                mb_strbuf_push_str(em->out, n_tmp);
                mb_strbuf_push_cstr(em->out, " * ");
                mb_strbuf_push_str(em->out, es_tmp);
                mb_strbuf_push_cstr(em->out, ", 8u)); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_LAYOUT_NEW) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "MbLayout__from_size_align_unchecked(sizeof(");
                if (e->rt_extra_ty != NULL && e->rt_extra_ty->kind == MB_TY_ARRAY) {
                    push_c_val_type(&sb, e->rt_extra_ty->inner);
                    mb_strbuf_push_cstr(&sb, ") * ");
                    mb_strbuf_push_u64(&sb, e->rt_extra_ty->array_len);
                    mb_strbuf_push_cstr(&sb, "u, 8u)");
                } else {
                    push_c_val_type(&sb, e->rt_extra_ty);
                    mb_strbuf_push_cstr(&sb, "), 8u)");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_LAYOUT_FROM_SIZE_ALIGN) {
                MbStr sz = emit_expr(em, e->args[0]);
                MbStr al = emit_expr(em, e->args[1]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "MbLayout__from_size_align_unchecked(");
                mb_strbuf_push_str(&sb, sz);
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_str(&sb, al);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_ATOMIC_NEW) {
                MbStr v = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_str(&sb, e->resolved_ty->name);
                mb_strbuf_push_cstr(&sb, "__new(");
                mb_strbuf_push_str(&sb, v);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_ATOMIC_FROM_PTR) {
                MbStr pv = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(uintptr_t)(");
                mb_strbuf_push_str(&sb, pv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_CELL_NEW || e->rt_method == MB_RT_MAYBEUNINIT_NEW ||
                e->rt_method == MB_RT_MAYBEUNINIT_UNINIT || e->rt_method == MB_RT_NONNULL_DANGLING ||
                e->rt_method == MB_RT_ONCELOCK_NEW) {
                MbStr tmp = em_fresh_tmp(em, "_mb_cnew");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->struct_base != NULL) {
                    MbStr bv = emit_expr(em, e->struct_base);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memset(&");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                }
                if (e->rt_method == MB_RT_CELL_NEW || e->rt_method == MB_RT_MAYBEUNINIT_NEW) {
                    MbStr vv = emit_expr(em, e->args[0]);
                    em_indent(em);
                    if (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_ARRAY) {
                        mb_strbuf_push_cstr(em->out, "memcpy(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".value, ");
                        mb_strbuf_push_str(em->out, vv);
                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".value));\n");
                    } else {
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, ".value = ");
                        mb_strbuf_push_str(em->out, vv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                } else if (e->rt_method == MB_RT_NONNULL_DANGLING) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".ptr = (");
                    push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)8u;\n");
                }
                return tmp;
            }
            if (e->rt_method == MB_RT_NONNULL_NEW) {
                MbStr pv = emit_expr(em, e->args[0]);
                const MbItem *nn = em->prog->structs[e->resolved_struct_idx];
                MbStr tmp = em_fresh_tmp(em, "_mb_nn");
                if (e->resolved_enum_idx < 0) {
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".ptr = (");
                    push_c_type(em->out, nn->fields[0].ty);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, pv);
                    if (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_SLICE) {
                        mb_strbuf_push_cstr(em->out, ").ptr;\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, ");\n");
                    }
                    return tmp;
                }
                {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if ((");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, ") == NULL) { ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); } else { ");
                mb_strbuf_push_str(em->out, nn->name);
                mb_strbuf_push_cstr(em->out, " _p; _p.ptr = ");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_p); }\n");
                return tmp;
                }
            }
            if (e->rt_method == MB_RT_MEMCHR) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr needle = emit_expr(em, e->args[0]);
                MbStr hay = emit_expr(em, e->args[1]);
                MbStr hv = em_fresh_tmp(em, "_mb_mch");
                MbStr fp = em_fresh_tmp(em, "_mb_mcp");
                MbStr out = em_fresh_tmp(em, "_mb_mco");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbSliceConst_u8 ");
                mb_strbuf_push_str(em->out, hv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, hay);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "const uint8_t *");
                mb_strbuf_push_str(em->out, fp);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, hv);
                mb_strbuf_push_cstr(em->out, ".len > 0u) ? (const uint8_t *)memchr(");
                mb_strbuf_push_str(em->out, hv);
                mb_strbuf_push_cstr(em->out, ".ptr, (int)(unsigned char)(");
                mb_strbuf_push_str(em->out, needle);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, hv);
                mb_strbuf_push_cstr(em->out, ".len) : NULL;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, fp);
                mb_strbuf_push_cstr(em->out, " != NULL) ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some((size_t)(");
                mb_strbuf_push_str(em->out, fp);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, hv);
                mb_strbuf_push_cstr(em->out, ".ptr)) : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                return out;
            }
            if (e->rt_method == MB_RT_INT_TRY_FROM) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbPrimKind dst_pk = e->rt_extra_ty->prim;
                MbPrimKind src_pk = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_PRIM)
                                        ? e->args[0]->resolved_ty->prim
                                        : MB_PRIM_U64;
                MbStr v = emit_expr(em, e->args[0]);
                MbStr sv = em_fresh_tmp(em, "_mb_tfv");
                MbStr out = em_fresh_tmp(em, "_mb_tfo");
                uint64_t max_u = (dst_pk == MB_PRIM_U8) ? 255u :
                                 (dst_pk == MB_PRIM_U16) ? 65535u :
                                 (dst_pk == MB_PRIM_U32) ? UINT64_C(4294967295) :
                                 (dst_pk == MB_PRIM_I32) ? UINT64_C(2147483647) : UINT64_MAX;
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                if (src_pk == MB_PRIM_I128 && mb_prim_is_unsigned(dst_pk)) {
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".hi == 0 && ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".lo <= UINT64_C(");
                    mb_strbuf_push_u64(em->out, max_u);
                    mb_strbuf_push_char(em->out, ')');
                } else if (src_pk == MB_PRIM_U128) {
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".hi == 0u && ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".lo <= UINT64_C(");
                    mb_strbuf_push_u64(em->out, max_u);
                    mb_strbuf_push_char(em->out, ')');
                } else if (src_pk == MB_PRIM_I128) {
                    mb_strbuf_push_cstr(em->out, "true");
                } else if (mb_prim_is_signed(src_pk) && mb_prim_is_unsigned(dst_pk)) {
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, " >= 0 && (uint64_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, " <= UINT64_C(");
                    mb_strbuf_push_u64(em->out, max_u);
                    mb_strbuf_push_char(em->out, ')');
                } else {
                    mb_strbuf_push_cstr(em->out, "(uint64_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, " <= UINT64_C(");
                    mb_strbuf_push_u64(em->out, max_u);
                    mb_strbuf_push_char(em->out, ')');
                }
                mb_strbuf_push_cstr(em->out, ") ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Ok(");
                if (dst_pk == MB_PRIM_I128) {
                    if (src_pk == MB_PRIM_I128) {
                        mb_strbuf_push_str(em->out, sv);
                    } else if (src_pk == MB_PRIM_U128) {
                        mb_strbuf_push_cstr(em->out, "mb_i128_from_u128(");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_char(em->out, ')');
                    } else if (mb_prim_is_signed(src_pk)) {
                        mb_strbuf_push_cstr(em->out, "mb_i128_from_i64((int64_t)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_char(em->out, ')');
                    } else {
                        mb_strbuf_push_cstr(em->out, "mb_i128_from_u64((uint64_t)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_char(em->out, ')');
                    }
                } else if (dst_pk == MB_PRIM_U128) {
                    if (src_pk == MB_PRIM_U128) {
                        mb_strbuf_push_str(em->out, sv);
                    } else if (src_pk == MB_PRIM_I128) {
                        mb_strbuf_push_cstr(em->out, "mb_u128_from_i128(");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_char(em->out, ')');
                    } else {
                        mb_strbuf_push_cstr(em->out, "mb_u128_from_u64((uint64_t)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_char(em->out, ')');
                    }
                } else {
                    mb_strbuf_push_char(em->out, '(');
                    mb_strbuf_push_cstr(em->out, prim_c_name(dst_pk));
                    mb_strbuf_push_char(em->out, ')');
                    if (src_pk == MB_PRIM_I128 || src_pk == MB_PRIM_U128) {
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".lo");
                    } else {
                        mb_strbuf_push_str(em->out, sv);
                    }
                }
                mb_strbuf_push_cstr(em->out, ") : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Err((uint8_t)0u);\n");
                return out;
            }
            if (e->rt_method == MB_RT_INT_FROM || e->rt_method == MB_RT_INT_FROM_LE || e->rt_method == MB_RT_INT_TO_LE) {
                MbStr v = emit_expr(em, e->args[0]);
                const MbType *at = e->args[0]->resolved_ty;
                const MbType *rt = e->resolved_ty;
                if (e->rt_method == MB_RT_INT_FROM && rt != NULL && rt->kind == MB_TY_PRIM &&
                    (rt->prim == MB_PRIM_I128 || rt->prim == MB_PRIM_U128)) {
                    MbPrimKind spk = (at != NULL && at->kind == MB_TY_PRIM) ? at->prim : MB_PRIM_U64;
                    mb_strbuf_init(&sb);
                    if (rt->prim == MB_PRIM_I128) {
                        if (spk == MB_PRIM_I128) {
                            mb_strbuf_push_str(&sb, v);
                        } else if (spk == MB_PRIM_U128) {
                            mb_strbuf_push_cstr(&sb, "mb_i128_from_u128(");
                            mb_strbuf_push_str(&sb, v);
                            mb_strbuf_push_char(&sb, ')');
                        } else if (mb_prim_is_signed(spk)) {
                            mb_strbuf_push_cstr(&sb, "mb_i128_from_i64((int64_t)(");
                            mb_strbuf_push_str(&sb, v);
                            mb_strbuf_push_cstr(&sb, "))");
                        } else {
                            mb_strbuf_push_cstr(&sb, "mb_i128_from_u64((uint64_t)(");
                            mb_strbuf_push_str(&sb, v);
                            mb_strbuf_push_cstr(&sb, "))");
                        }
                    } else {
                        if (spk == MB_PRIM_U128) {
                            mb_strbuf_push_str(&sb, v);
                        } else if (spk == MB_PRIM_I128) {
                            mb_strbuf_push_cstr(&sb, "mb_u128_from_i128(");
                            mb_strbuf_push_str(&sb, v);
                            mb_strbuf_push_char(&sb, ')');
                        } else {
                            mb_strbuf_push_cstr(&sb, "mb_u128_from_u64((uint64_t)(");
                            mb_strbuf_push_str(&sb, v);
                            mb_strbuf_push_cstr(&sb, "))");
                        }
                    }
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(");
                mb_strbuf_push_str(&sb, v);
                if (at != NULL && at->kind == MB_TY_NAMED && !at->is_enum_ty && at->resolved_sym_idx >= 0) {
                    const MbItem *ast = em->prog->structs[at->resolved_sym_idx];
                    if (ast->field_count == 1u) {
                        mb_strbuf_push_char(&sb, '.');
                        mb_strbuf_push_str(&sb, ast->fields[0].name);
                    }
                }
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_FROM_LE_BYTES || e->rt_method == MB_RT_INT_FROM_NE_BYTES ||
                e->rt_method == MB_RT_INT_FROM_BE_BYTES) {
                MbStr v = emit_expr(em, e->args[0]);
                bool is_be = (e->rt_method == MB_RT_INT_FROM_BE_BYTES);
                MbPrimKind rpk = e->resolved_ty->prim;
                mb_strbuf_init(&sb);
                if (rpk == MB_PRIM_U8 || rpk == MB_PRIM_I8) {
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_cstr(&sb, prim_c_name(rpk));
                    mb_strbuf_push_cstr(&sb, ")((");
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_cstr(&sb, ")[0]))");
                } else {
                    if (is_be) {
                        mb_strbuf_push_cstr(&sb, (rpk == MB_PRIM_U16 || rpk == MB_PRIM_I16)
                                                     ? "mb_from_be_bytes_u16("
                                                     : ((rpk == MB_PRIM_U32 || rpk == MB_PRIM_I32)
                                                            ? "mb_from_be_bytes_u32("
                                                            : "mb_from_be_bytes_u64("));
                    } else {
                        mb_strbuf_push_cstr(&sb, (rpk == MB_PRIM_U16 || rpk == MB_PRIM_I16)
                                                     ? "mb_from_le_bytes_u16("
                                                     : ((rpk == MB_PRIM_U32 || rpk == MB_PRIM_I32)
                                                            ? "mb_from_le_bytes_u32("
                                                            : "mb_from_le_bytes_u64("));
                    }
                    mb_strbuf_push_str(&sb, v);
                    mb_strbuf_push_char(&sb, ')');
                    if (mb_prim_is_signed(rpk)) {
                        MbStr inner_call = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                        mb_strbuf_free(&sb);
                        mb_strbuf_init(&sb);
                        mb_strbuf_push_cstr(&sb, "((");
                        mb_strbuf_push_cstr(&sb, prim_c_name(rpk));
                        mb_strbuf_push_cstr(&sb, ")(");
                        mb_strbuf_push_str(&sb, inner_call);
                        mb_strbuf_push_cstr(&sb, "))");
                    }
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            /* Function pointer call */
            if (e->callee != NULL && e->callee->resolved_ty != NULL &&
                e->callee->resolved_ty->kind == MB_TY_FN_PTR) {
                MbStr fval = emit_expr(em, e->callee);
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                    }
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "(");
                mb_strbuf_push_str(&sb, fval);
                mb_strbuf_push_cstr(&sb, ")(");
                for (i = 0u; i < e->arg_count; i += 1u) {
                    if (i > 0u) { mb_strbuf_push_cstr(&sb, ", "); }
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

            /* Closure call */
            if (e->resolved_closure_call_id >= 0) {
                const MbItem *fn = em->prog->fns[e->resolved_fn_idx];
                bool is_sret = (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_ARRAY);
                MbStr sret_tmp = mb_str_empty();
                MbStr cval = emit_expr(em, e->callee);
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        if (arg_strs[i].len == 0u) { arg_strs[i] = mb_str_from_cstr("((uint8_t)0u)"); }
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                if (is_sret) {
                    sret_tmp = em_fresh_tmp(em, "_mb_csr");
                    em_indent(em);
                    push_c_decl(em->out, fn->ret_ty, sret_tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                if (is_sret) {
                    mb_strbuf_push_cstr(&sb, "&");
                    mb_strbuf_push_str(&sb, sret_tmp);
                    mb_strbuf_push_cstr(&sb, ", ");
                }
                mb_strbuf_push_cstr(&sb, "&(");
                mb_strbuf_push_str(&sb, cval);
                mb_strbuf_push_char(&sb, ')');
                for (i = 0u; i < e->arg_count; i += 1u) {
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, arg_strs[i]);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                if (is_sret) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return sret_tmp;
                }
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
                    if (mb_type_is_unit(vd->tuple_tys[i]) && arg_strs[i].len == 0u) {
                        mb_strbuf_push_cstr(&sb, "((uint8_t)0u)");
                    } else {
                        mb_strbuf_push_str(&sb, arg_strs[i]);
                    }
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            /* User function or associated function */
            {
                const MbItem *fn = em->prog->fns[e->resolved_fn_idx];
                bool is_sret = (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_ARRAY);
                MbStr sret_tmp = mb_str_empty();
                bool need_comma = false;
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        if (arg_strs[i].len == 0u) { arg_strs[i] = mb_str_from_cstr("((uint8_t)0u)"); }
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                if (is_sret) {
                    sret_tmp = em_fresh_tmp(em, "_mb_aret");
                    em_indent(em);
                    push_c_decl(em->out, fn->ret_ty, sret_tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                if (is_sret) {
                    mb_strbuf_push_cstr(&sb, "&(");
                    mb_strbuf_push_str(&sb, sret_tmp);
                    mb_strbuf_push_char(&sb, ')');
                    need_comma = true;
                }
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

                if (is_sret) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return sret_tmp;
                }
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
            MbStr recv;
            size_t i;

            if (e->rt_method == MB_RT_RANGE_CONTAINS) {
                const MbExpr *rng = e->lhs;
                MbStr av = emit_expr(em, e->args[0]);
                MbStr lo_v = (rng->lhs != NULL) ? emit_expr(em, rng->lhs) : mb_str_empty();
                MbStr hi_v = (rng->rhs != NULL) ? emit_expr(em, rng->rhs) : mb_str_empty();
                MbStr val = em_fresh_tmp(em, "_mb_rcv");
                em_indent(em);
                push_c_decl(em->out, rng->resolved_ty, val);
                mb_strbuf_push_cstr(em->out, " = *(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ");\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                if (lo_v.len > 0u) {
                    mb_strbuf_push_cstr(&sb, "(");
                    mb_strbuf_push_str(&sb, val);
                    mb_strbuf_push_cstr(&sb, " >= (");
                    mb_strbuf_push_str(&sb, lo_v);
                    mb_strbuf_push_cstr(&sb, "))");
                } else {
                    mb_strbuf_push_cstr(&sb, "true");
                }
                mb_strbuf_push_cstr(&sb, " && ");
                if (hi_v.len > 0u) {
                    mb_strbuf_push_cstr(&sb, "(");
                    mb_strbuf_push_str(&sb, val);
                    mb_strbuf_push_cstr(&sb, rng->range_inclusive ? " <= (" : " < (");
                    mb_strbuf_push_str(&sb, hi_v);
                    mb_strbuf_push_cstr(&sb, "))");
                } else {
                    mb_strbuf_push_cstr(&sb, "true");
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_RANGE_FOR_EACH) {
                const MbExpr *rng = e->lhs;
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr lo_v = emit_expr(em, rng->lhs);
                MbStr hi_v = emit_expr(em, rng->rhs);
                MbStr cur = em_fresh_tmp(em, "_mb_rfe");
                MbStr hi_t = em_fresh_tmp(em, "_mb_rfeh");
                em_indent(em);
                push_c_decl(em->out, rng->resolved_ty, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, hi_v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (");
                push_c_decl(em->out, rng->resolved_ty, cur);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, rng->range_inclusive ? " <= " : " < ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                if (e->resolved_fn_idx >= 0) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, cur);
                    mb_strbuf_push_cstr(em->out, ");");
                } else if (e->args[0]->resolved_ty != NULL &&
                           e->args[0]->resolved_ty->kind == MB_TY_FN_PTR) {
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_char(em->out, '(');
                    mb_strbuf_push_str(em->out, cur);
                    mb_strbuf_push_cstr(em->out, ");");
                } else {
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "); (void)(");
                    mb_strbuf_push_str(em->out, cur);
                    mb_strbuf_push_cstr(em->out, ");");
                }
                mb_strbuf_push_cstr(em->out, " }\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_RANGE_FIND) {
                const MbExpr *rng = e->lhs;
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr lo_v = emit_expr(em, rng->lhs);
                MbStr hi_v = emit_expr(em, rng->rhs);
                MbStr cur = em_fresh_tmp(em, "_mb_rf");
                MbStr hi_t = em_fresh_tmp(em, "_mb_rfh");
                MbStr out = em_fresh_tmp(em, "_mb_rfo");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                push_c_decl(em->out, rng->resolved_ty, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, hi_v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (");
                push_c_decl(em->out, rng->resolved_ty, cur);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, rng->range_inclusive ? " <= " : " < ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), &");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, cur);
                mb_strbuf_push_cstr(em->out, "); break; } }\n");
                return out;
            }
            recv = emit_expr(em, e->lhs);

            if (e->is_slice_len) {
                mb_strbuf_init(&sb);
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(&sb, "((size_t)");
                    mb_strbuf_push_u64(&sb, e->resolved_array_len);
                    mb_strbuf_push_cstr(&sb, "u)");
                } else {
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? ")->len)" : ").len)");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }

            /* Raw pointer & slice pointer built-in methods */
            if (e->rt_method == MB_RT_SLICE_AS_PTR || e->rt_method == MB_RT_SLICE_AS_MUT_PTR) {
                bool is_ref_arr = (e->is_array_index && e->lhs->resolved_ty != NULL &&
                                   e->lhs->resolved_ty->kind == MB_TY_REF);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? ")(&(*(" : ")(&(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? "))[0u]))" : ")[0u]))");
                } else {
                    mb_strbuf_push_cstr(&sb, ")((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, ").ptr))");
                }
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

            /* Dynamic dispatch on `&dyn Trait` */
            if (e->resolved_dyn_trait_idx >= 0 && e->resolved_dyn_method_idx >= 0) {
                const MbDynTraitRec *dt = &em->prog->dyn_traits[e->resolved_dyn_trait_idx];
                const MbItem *tm = dt->trait_item->methods[e->resolved_dyn_method_idx];
                MbStr dtmp = em_fresh_tmp(em, "_mb_dc");
                MbStr *arg_strs = NULL;
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, dtmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                    }
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_str(&sb, dtmp);
                mb_strbuf_push_cstr(&sb, ".vtable->");
                mb_strbuf_push_str(&sb, tm->name);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, dtmp);
                mb_strbuf_push_cstr(&sb, ".data");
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

            if (e->rt_method == MB_RT_PTR_CAST || e->rt_method == MB_RT_PTR_CAST_MUT ||
                e->rt_method == MB_RT_PTR_CAST_CONST) {
                const MbType *lt = e->lhs->resolved_ty;
                bool is_fat = (lt != NULL && lt->kind == MB_TY_RAW_PTR && lt->inner != NULL &&
                               (lt->inner->kind == MB_TY_SLICE || lt->inner->kind == MB_TY_DYN_TRAIT));
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(uintptr_t)(");
                mb_strbuf_push_str(&sb, recv);
                if (is_fat) {
                    mb_strbuf_push_cstr(&sb, (lt->inner->kind == MB_TY_DYN_TRAIT) ? ").data)" : ").ptr)");
                } else {
                    mb_strbuf_push_cstr(&sb, "))");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_OFFSET_FROM || e->rt_method == MB_RT_PTR_OFFSET_FROM_UNSIGNED) {
                MbStr origin = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_PTR_OFFSET_FROM_UNSIGNED
                                             ? "((size_t)((("
                                             : "((ptrdiff_t)(((");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ") - (");
                mb_strbuf_push_str(&sb, origin);
                mb_strbuf_push_cstr(&sb, "))))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_BYTE_OFFSET_FROM ||
                e->rt_method == MB_RT_PTR_BYTE_OFFSET_FROM_UNSIGNED) {
                MbStr origin = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_PTR_BYTE_OFFSET_FROM_UNSIGNED
                                             ? "((size_t)(((const uint8_t *)("
                                             : "((ptrdiff_t)(((const uint8_t *)(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ")) - ((const uint8_t *)(");
                mb_strbuf_push_str(&sb, origin);
                mb_strbuf_push_cstr(&sb, ")))))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_BYTE_ADD || e->rt_method == MB_RT_PTR_BYTE_SUB) {
                MbStr off = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(((const uint8_t *)(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, "))");
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_PTR_BYTE_ADD ? " + (" : " - (");
                mb_strbuf_push_str(&sb, off);
                mb_strbuf_push_cstr(&sb, ")))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_PTR_ADDR) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((size_t)(uintptr_t)(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_SLICE_IS_EMPTY) {
                bool is_ref_sl = (e->lhs != NULL && e->lhs->resolved_ty != NULL &&
                                  e->lhs->resolved_ty->kind == MB_TY_REF &&
                                  e->lhs->resolved_ty->inner != NULL &&
                                  e->lhs->resolved_ty->inner->kind == MB_TY_SLICE);
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, is_ref_sl ? ")->len == 0u)" : ").len == 0u)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_SLICE_ITER) {
                MbStr tmp = em_fresh_tmp(em, "_mb_it");
                if (e->is_array_index) {
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".ptr = (");
                    push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".len = ((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    return tmp;
                }
                {
                MbStr sl = em_fresh_tmp(em, "_mb_isl");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".ptr = (");
                push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr);\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                return tmp;
                }
            }
            if (e->rt_method == MB_RT_CHAR_FROM_U32) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr av = emit_expr(em, e->args[0]);
                MbStr cp = em_fresh_tmp(em, "_mb_cp");
                MbStr out = em_fresh_tmp(em, "_mb_cho");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = (uint32_t)(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " <= 0x10FFFFu && !(");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " >= 0xD800u && ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " <= 0xDFFFu)) ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ") : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                return out;
            }
            if (e->rt_method == MB_RT_INTO_FROM) {
                const MbItem *ffn = em->prog->fns[e->resolved_fn_idx];
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, ffn);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_FROM) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                push_c_type(&sb, e->resolved_ty);
                mb_strbuf_push_cstr(&sb, ")(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_SLICE_SPLIT_FIRST || e->rt_method == MB_RT_SLICE_SPLIT_LAST) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *tst = em->prog->structs[e->resolved_struct_idx];
                MbStr slv = em_fresh_tmp(em, "_mb_sf");
                MbStr out = em_fresh_tmp(em, "_mb_sfo");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, slv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, slv);
                mb_strbuf_push_cstr(em->out, ".len > 0u) { ");
                mb_strbuf_push_str(em->out, tst->name);
                if (e->rt_method == MB_RT_SLICE_SPLIT_FIRST) {
                    mb_strbuf_push_cstr(em->out, " _pr; _pr._0 = &");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr[0u]; _pr._1.ptr = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr + 1u; _pr._1.len = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u; ");
                } else {
                    mb_strbuf_push_cstr(em->out, " _pr; _pr._0 = &");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u]; _pr._1.ptr = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr; _pr._1.len = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u; ");
                }
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_pr); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_FROM_FN) {
                if (e->receiver_is_ptr && e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF &&
                    !(e->lhs->resolved_ty->inner != NULL && e->lhs->resolved_ty->inner->kind == MB_TY_PRIM &&
                      e->lhs->resolved_ty->inner->prim == MB_PRIM_STR) &&
                    !mb_type_eq(e->lhs->resolved_ty, e->resolved_ty)) {
                    return pat_deref_if_ref(em, recv, e->lhs->resolved_ty);
                }
                return recv;
            }
            if (e->rt_method == MB_RT_SLICE_CONTAINS) {
                MbStr sl = recv;
                MbStr needle = emit_expr(em, e->args[0]);
                MbStr nptr = em_fresh_tmp(em, "_mb_cn");
                MbStr found = em_fresh_tmp(em, "_mb_cf");
                MbStr idx = em_fresh_tmp(em, "_mb_ci");
                if (!e->is_array_index) {
                    sl = em_fresh_tmp(em, "_mb_cs");
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, nptr);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, needle);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, found);
                mb_strbuf_push_cstr(em->out, " = false;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "(size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                if (e->is_array_index) {
                    if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                        mb_strbuf_push_cstr(em->out, "(*(");
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_cstr(em->out, "))[");
                    } else {
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_char(em->out, '[');
                    }
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                }
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "] == *(");
                mb_strbuf_push_str(em->out, nptr);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, found);
                mb_strbuf_push_cstr(em->out, " = true; break; } }\n");
                return found;
            }
            if (e->rt_method == MB_RT_ARRAY_MAP) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                bool is_sret = (cfn->ret_ty != NULL && cfn->ret_ty->kind == MB_TY_ARRAY);
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_am");
                MbStr idx = em_fresh_tmp(em, "_mb_ami");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < (size_t)");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                if (is_sret) {
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "], &(");
                } else {
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                }
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), ");
                if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                    mb_strbuf_push_cstr(em->out, "(*(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, "))[");
                } else {
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_char(em->out, '[');
                }
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "]); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_FOLD) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr init_v = emit_expr(em, e->args[0]);
                MbStr fval = emit_expr(em, e->args[1]);
                MbStr it = em_fresh_tmp(em, "_mb_fi");
                MbStr acc = em_fresh_tmp(em, "_mb_fa");
                MbStr idx = em_fresh_tmp(em, "_mb_fk");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, acc);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, init_v);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                mb_strbuf_push_str(em->out, acc);
                mb_strbuf_push_cstr(em->out, " = ");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, acc);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "]); }\n");
                return acc;
            }
            if (e->rt_method == MB_RT_ITER_ALL_ASCII) {
                MbStr it = em_fresh_tmp(em, "_mb_asc");
                MbStr out = em_fresh_tmp(em, "_mb_aso");
                MbStr idx = em_fresh_tmp(em, "_mb_asi");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = true;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "] > 127u) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = false; break; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_SKIP) {
                MbStr nv = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_sk");
                MbStr sk = em_fresh_tmp(em, "_mb_skn");
                bool is_enum = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_NAMED &&
                                ((e->resolved_ty->name.len > 11u && memcmp(e->resolved_ty->name.ptr, "Enumerate__", 11u) == 0) ||
                                 (e->resolved_ty->name.len > 14u && memcmp(e->resolved_ty->name.ptr, "EnumerateMut__", 14u) == 0)));
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, sk);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, nv);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, sk);
                mb_strbuf_push_cstr(em->out, " >= ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len) { ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr += ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len; ");
                if (is_enum) {
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".base += ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                }
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len = 0u; } else { ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr += ");
                mb_strbuf_push_str(em->out, sk);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len -= ");
                mb_strbuf_push_str(em->out, sk);
                mb_strbuf_push_cstr(em->out, "; ");
                if (is_enum) {
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".base += ");
                    mb_strbuf_push_str(em->out, sk);
                    mb_strbuf_push_cstr(em->out, "; ");
                }
                mb_strbuf_push_cstr(em->out, "}\n");
                return it;
            }
            if (e->rt_method == MB_RT_ITER_TAKE) {
                MbStr nv = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_tk");
                MbStr lim = em_fresh_tmp(em, "_mb_tkl");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lim);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, nv);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, lim);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len) { ");
                if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_NAMED &&
                    e->resolved_ty->name.len > 9u && memcmp(e->resolved_ty->name.ptr, "RevIter__", 9u) == 0) {
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".ptr += (");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, lim);
                    mb_strbuf_push_cstr(em->out, "); ");
                }
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, lim);
                mb_strbuf_push_cstr(em->out, "; }\n");
                return it;
            }
            if (e->rt_method == MB_RT_ITER_REV) {
                MbStr src = em_fresh_tmp(em, "_mb_rvs");
                MbStr dst = em_fresh_tmp(em, "_mb_rvd");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, src);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, dst);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                mb_strbuf_push_str(em->out, src);
                mb_strbuf_push_cstr(em->out, ".ptr; ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, src);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                return dst;
            }
            if (e->rt_method == MB_RT_ITER_FILTER || e->rt_method == MB_RT_ITER_TAKE_WHILE) {
                const MbItem *dst_st = em->prog->structs[e->resolved_struct_idx];
                MbStr src = em_fresh_tmp(em, "_mb_fls");
                MbStr fv = emit_expr(em, e->args[0]);
                MbStr dst = em_fresh_tmp(em, "_mb_fld");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, src);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, dst);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (dst_st->field_count == 5u) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".a_ptr = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".a_ptr; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".a_len = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".a_len; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".b_ptr = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".b_ptr; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".b_len = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".b_len; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".pred = "); mb_strbuf_push_str(em->out, fv); mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".ptr = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".ptr; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".len = "); mb_strbuf_push_str(em->out, src); mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".pred = "); mb_strbuf_push_str(em->out, fv); mb_strbuf_push_cstr(em->out, ";\n");
                }
                return dst;
            }
            if (e->rt_method == MB_RT_SLICE_AS_CHUNKS) {
                const MbType *chunk_arr = e->rt_extra_ty;
                uint64_t n = (chunk_arr != NULL && chunk_arr->array_len > 0u) ? chunk_arr->array_len : 1u;
                bool want_mut = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_TUPLE &&
                                 e->resolved_ty->type_arg_count >= 1u &&
                                 e->resolved_ty->type_args[0] != NULL && e->resolved_ty->type_args[0]->is_mut);
                MbStr out_t = em_fresh_tmp(em, "_mb_ac");
                const MbType *leaf = chunk_arr;
                while (leaf != NULL && leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out_t);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->is_array_index) {
                    uint64_t alen = e->resolved_array_len;
                    uint64_t cnt = alen / n;
                    uint64_t rem = alen % n;
                    MbStr base_ptr = recv;
                    if (e->lhs->resolved_ty->kind == MB_TY_REF &&
                        e->lhs->resolved_ty->inner != NULL &&
                        e->lhs->resolved_ty->inner->kind == MB_TY_ARRAY) {
                        MbStrBuf pb;
                        mb_strbuf_init(&pb);
                        mb_strbuf_push_cstr(&pb, "(*(");
                        mb_strbuf_push_str(&pb, recv);
                        mb_strbuf_push_cstr(&pb, "))");
                        base_ptr = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&pb));
                        mb_strbuf_free(&pb);
                    }
                    em_indent(em);
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, want_mut ? "._0.ptr = (" : "._0.ptr = (const ");
                    push_c_val_type(em->out, leaf);
                    mb_strbuf_push_cstr(em->out, " (*)");
                    for (const MbType *a = chunk_arr; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, a->array_len > 0u ? a->array_len : 1u);
                        mb_strbuf_push_char(em->out, ']');
                    }
                    mb_strbuf_push_cstr(em->out, want_mut ? ")(void *)(" : ")(const void *)(");
                    mb_strbuf_push_str(em->out, base_ptr);
                    mb_strbuf_push_cstr(em->out, "); ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._0.len = ");
                    mb_strbuf_push_u64(em->out, cnt);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._1.ptr = (");
                    mb_strbuf_push_str(em->out, base_ptr);
                    mb_strbuf_push_cstr(em->out, ") + ");
                    mb_strbuf_push_u64(em->out, cnt * n);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._1.len = ");
                    mb_strbuf_push_u64(em->out, rem);
                    mb_strbuf_push_cstr(em->out, "u;\n");
                } else {
                    MbStr slv = em_fresh_tmp(em, "_mb_acs");
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, slv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, want_mut ? "._0.ptr = (" : "._0.ptr = (const ");
                    push_c_val_type(em->out, leaf);
                    mb_strbuf_push_cstr(em->out, " (*)");
                    for (const MbType *a = chunk_arr; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, a->array_len > 0u ? a->array_len : 1u);
                        mb_strbuf_push_char(em->out, ']');
                    }
                    mb_strbuf_push_cstr(em->out, want_mut ? ")(void *)(" : ")(const void *)(");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._0.len = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".len / ");
                    mb_strbuf_push_u64(em->out, n);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._1.ptr = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".ptr + (");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._0.len * ");
                    mb_strbuf_push_u64(em->out, n);
                    mb_strbuf_push_cstr(em->out, "u); ");
                    mb_strbuf_push_str(em->out, out_t);
                    mb_strbuf_push_cstr(em->out, "._1.len = ");
                    mb_strbuf_push_str(em->out, slv);
                    mb_strbuf_push_cstr(em->out, ".len % ");
                    mb_strbuf_push_u64(em->out, n);
                    mb_strbuf_push_cstr(em->out, "u;\n");
                }
                return out_t;
            }
            if (e->rt_method == MB_RT_ITER_ZIP) {
                const MbItem *dst_st = em->prog->structs[e->resolved_struct_idx];
                MbStr av = em_fresh_tmp(em, "_mb_za");
                MbStr dst = em_fresh_tmp(em, "_mb_zd");
                if (e->arg_count == 0u) {
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, av);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, dst_st->name);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, " = { ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".a_ptr, ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".a_len, ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".b_ptr, ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".b_len };\n");
                    return dst;
                }
                {
                MbStr bv_expr = emit_expr(em, e->args[0]);
                MbStr bv = bv_expr;
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, av);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (!e->is_array_index) {
                    bv = em_fresh_tmp(em, "_mb_zb");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, bv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv_expr);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, dst);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                if (dst_st->field_count == 5u && dst_st->name.len > 17u &&
                    memcmp(dst_st->name.ptr, "ZipChunksMutImm__", 17u) == 0) {
                    bool bv_is_ref_arr = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_REF &&
                                          e->args[0]->resolved_ty->inner != NULL &&
                                          e->args[0]->resolved_ty->inner->kind == MB_TY_ARRAY);
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".a_ptr = (");
                    push_c_type(em->out, dst_st->fields[0].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    if (e->is_array_index) {
                        if (bv_is_ref_arr) { mb_strbuf_push_cstr(em->out, "(*("); }
                        mb_strbuf_push_str(em->out, bv);
                        if (bv_is_ref_arr) { mb_strbuf_push_cstr(em->out, "))"); }
                        mb_strbuf_push_cstr(em->out, "); ");
                        mb_strbuf_push_str(em->out, dst);
                        mb_strbuf_push_cstr(em->out, ".a_len = (size_t)");
                        mb_strbuf_push_u64(em->out, e->resolved_array_len);
                        mb_strbuf_push_cstr(em->out, "u; ");
                    } else {
                        mb_strbuf_push_str(em->out, bv);
                        mb_strbuf_push_cstr(em->out, ".ptr); ");
                        mb_strbuf_push_str(em->out, dst);
                        mb_strbuf_push_cstr(em->out, ".a_len = ");
                        mb_strbuf_push_str(em->out, bv);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                    }
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_ptr = (");
                    push_c_type(em->out, dst_st->fields[2].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_len = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_cs = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                    return dst;
                }
                if (dst_st->field_count == 6u && e->is_array_index) {
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".a_ptr = "); mb_strbuf_push_str(em->out, av); mb_strbuf_push_cstr(em->out, ".a_ptr; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".a_len = "); mb_strbuf_push_str(em->out, av); mb_strbuf_push_cstr(em->out, ".a_len; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".b_ptr = "); mb_strbuf_push_str(em->out, av); mb_strbuf_push_cstr(em->out, ".b_ptr; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".b_len = "); mb_strbuf_push_str(em->out, av); mb_strbuf_push_cstr(em->out, ".b_len; ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".c_ptr = ("); push_c_type(em->out, dst_st->fields[4].ty); mb_strbuf_push_cstr(em->out, ")(uintptr_t)("); mb_strbuf_push_str(em->out, bv); mb_strbuf_push_cstr(em->out, "); ");
                    mb_strbuf_push_str(em->out, dst); mb_strbuf_push_cstr(em->out, ".c_len = (size_t)"); mb_strbuf_push_u64(em->out, e->resolved_array_len); mb_strbuf_push_cstr(em->out, "u;\n");
                    return dst;
                }
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ".a_ptr = (");
                push_c_type(em->out, dst_st->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ".ptr); ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ".a_len = ");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ".len; ");
                if (dst_st->field_count == 6u) {
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".a_cs = ");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".chunk_size; ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_ptr = (");
                    push_c_type(em->out, dst_st->fields[3].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_len = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_cs = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                } else if (dst_st->field_count == 5u) {
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_ptr = (");
                    push_c_type(em->out, dst_st->fields[2].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_len = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_cs = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                } else if (e->is_array_index) {
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_ptr = (");
                    push_c_type(em->out, dst_st->fields[2].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, "); ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_len = (size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u;\n");
                } else {
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_ptr = (");
                    push_c_type(em->out, dst_st->fields[2].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                    mb_strbuf_push_str(em->out, dst);
                    mb_strbuf_push_cstr(em->out, ".b_len = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".len;\n");
                }
                return dst;
                }
            }
            if (e->rt_method == MB_RT_ITER_COUNT) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *src_st = em->prog->structs[e->lhs->resolved_ty->resolved_sym_idx];
                MbStr it = em_fresh_tmp(em, "_mb_cnti");
                MbStr cnt = em_fresh_tmp(em, "_mb_cnt");
                MbStr idx = em_fresh_tmp(em, "_mb_cnk");
                bool is_tw = (src_st->name.len > 15u && memcmp(src_st->name.ptr, "TakeWhileIter__", 15u) == 0);
                bool is_rtw = (src_st->name.len > 18u && memcmp(src_st->name.ptr, "RevTakeWhileIter__", 18u) == 0);
                bool is_ztw = (src_st->name.len > 18u && memcmp(src_st->name.ptr, "ZipTakeWhileIter__", 18u) == 0);
                bool is_rztw = (src_st->name.len > 21u && memcmp(src_st->name.ptr, "RevZipTakeWhileIter__", 21u) == 0);
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                if (is_ztw || is_rztw) {
                    const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                    MbStr lim = em_fresh_tmp(em, "_mb_zlim");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "size_t ");
                    mb_strbuf_push_str(em->out, lim);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_len < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_len) ? ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_len : ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_len;\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, lim);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, tup_st->name);
                    mb_strbuf_push_cstr(em->out, " _zp; _zp._0 = &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_ptr[");
                    if (is_rztw) {
                        mb_strbuf_push_str(em->out, it);
                        mb_strbuf_push_cstr(em->out, ".a_len - 1u - ");
                    }
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]; _zp._1 = &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_ptr[");
                    if (is_rztw) {
                        mb_strbuf_push_str(em->out, it);
                        mb_strbuf_push_cstr(em->out, ".b_len - 1u - ");
                    }
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]; if (!");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".pred), &_zp)) { break; } ");
                    mb_strbuf_push_str(em->out, cnt);
                    mb_strbuf_push_cstr(em->out, " += 1u; }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { const ");
                    push_c_val_type(em->out, src_st->fields[0].ty->inner);
                    mb_strbuf_push_cstr(em->out, " *_ep = &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    if (is_rtw) {
                        mb_strbuf_push_str(em->out, it);
                        mb_strbuf_push_cstr(em->out, ".len - 1u - ");
                    }
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]; if (");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".pred), &_ep)) { ");
                    mb_strbuf_push_str(em->out, cnt);
                    mb_strbuf_push_cstr(em->out, (is_tw || is_rtw) ? " += 1u; } else { break; } }\n" : " += 1u; } }\n");
                }
                return cnt;
            }
            if (e->rt_method == MB_RT_ITER_NTH) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr nv = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_nthi");
                MbStr want = em_fresh_tmp(em, "_mb_nthw");
                MbStr seen = em_fresh_tmp(em, "_mb_nths");
                MbStr idx = em_fresh_tmp(em, "_mb_nthk");
                MbStr out = em_fresh_tmp(em, "_mb_ntho");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, want);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, nv);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, seen);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                mb_strbuf_push_str(em->out, tup_st->name);
                mb_strbuf_push_cstr(em->out, " _ep; _ep._0 = ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "; _ep._1 = &");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "]; if (");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".pred), &_ep)) { if (");
                mb_strbuf_push_str(em->out, seen);
                mb_strbuf_push_cstr(em->out, " == ");
                mb_strbuf_push_str(em->out, want);
                mb_strbuf_push_cstr(em->out, ") { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_ep); break; } ");
                mb_strbuf_push_str(em->out, seen);
                mb_strbuf_push_cstr(em->out, " += 1u; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_COPIED) {
                const MbItem *cit = em->prog->structs[e->resolved_struct_idx];
                MbStr iv = em_fresh_tmp(em, "_mb_cis");
                MbStr out = em_fresh_tmp(em, "_mb_cio");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, iv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = (");
                push_c_type(em->out, cit->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ".ptr); ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_SUM) {
                MbStr it = em_fresh_tmp(em, "_mb_sit");
                MbStr acc = em_fresh_tmp(em, "_mb_sum");
                MbStr idx = em_fresh_tmp(em, "_mb_si");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, acc);
                mb_strbuf_push_cstr(em->out, " = 0;\n");
                if (e->resolved_fn_idx >= 0) {
                    const MbItem *mfn = em->prog->fns[e->resolved_fn_idx];
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".iter.len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, acc);
                    mb_strbuf_push_cstr(em->out, " += ");
                    push_fn_c_name(em->out, mfn);
                    mb_strbuf_push_cstr(em->out, "(&");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".func, &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".iter.ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]); }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, acc);
                    mb_strbuf_push_cstr(em->out, " += ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]; }\n");
                }
                return acc;
            }
            if (e->rt_method == MB_RT_ITER_ALL || e->rt_method == MB_RT_ITER_ANY) {
                bool is_any = (e->rt_method == MB_RT_ITER_ANY);
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_ait");
                MbStr out = em_fresh_tmp(em, "_mb_all");
                MbStr idx = em_fresh_tmp(em, "_mb_ai");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, is_any ? " = false;\n" : " = true;\n");
                if (e->resolved_struct_idx >= 0) {
                    const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                    MbStr nlen = em_fresh_tmp(em, "_mb_aln");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "size_t ");
                    mb_strbuf_push_str(em->out, nlen);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_len < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_len) ? ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_len : ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_len;\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, nlen);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, tup_st->name);
                    mb_strbuf_push_cstr(em->out, " _zp; _zp._0 = &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".a_ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "]; _zp._1 = &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".b_ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, is_any ? "]; if (" : "]; if (!");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), _zp)) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, is_any ? " = true; break; } }\n" : " = false; break; } }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, is_any ? " += 1u) { if (" : " += 1u) { if (!");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), &");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "])) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, is_any ? " = true; break; } }\n" : " = false; break; } }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_ITER_POSITION || e->rt_method == MB_RT_ITER_RPOSITION) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_pit");
                MbStr out = em_fresh_tmp(em, "_mb_pos");
                MbStr idx = em_fresh_tmp(em, "_mb_pi");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                if (e->rt_method == MB_RT_ITER_RPOSITION) {
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " > 0u; ) { ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " -= 1u; if (");
                } else {
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, it);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                }
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                if (cfn->param_count > 0u && cfn->params[0].ty != NULL &&
                    cfn->params[0].ty->kind == MB_TY_REF) {
                    mb_strbuf_push_cstr(em->out, "), &");
                } else {
                    mb_strbuf_push_cstr(em->out, "), ");
                }
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "])) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "); break; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_EQ) {
                const MbItem *nfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *opt_en = em->prog->enums[e->resolved_enum_idx];
                MbStr rhs = emit_expr(em, e->args[0]);
                MbStr la = em_fresh_tmp(em, "_mb_ia");
                MbStr lb = em_fresh_tmp(em, "_mb_ib");
                MbStr out = em_fresh_tmp(em, "_mb_ieq");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, la);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, lb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rhs);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = true;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (;;) { ");
                mb_strbuf_push_str(em->out, opt_en->name);
                mb_strbuf_push_cstr(em->out, " _a = ");
                push_fn_c_name(em->out, nfn);
                mb_strbuf_push_cstr(em->out, "(&");
                mb_strbuf_push_str(em->out, la);
                mb_strbuf_push_cstr(em->out, "), _b = ");
                push_fn_c_name(em->out, nfn);
                mb_strbuf_push_cstr(em->out, "(&");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, "); if (_a.tag != _b.tag) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = false; break; } if (_a.tag == (uint32_t)");
                mb_strbuf_push_str(em->out, opt_en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_None) { break; } if (_a.data.Some._0 != _b.data.Some._0) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = false; break; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_FIND) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr it = em_fresh_tmp(em, "_mb_fit");
                MbStr out = em_fresh_tmp(em, "_mb_fnd");
                MbStr idx = em_fresh_tmp(em, "_mb_fi");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, it);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                if (cfn->param_count > 0u && cfn->params[0].ty != NULL &&
                    cfn->params[0].ty->kind == MB_TY_REF) {
                    mb_strbuf_push_cstr(em->out, "), &");
                } else {
                    mb_strbuf_push_cstr(em->out, "), ");
                }
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "])) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                if (en->variant_count >= 2u && en->variants[1].tuple_count >= 1u &&
                    en->variants[1].tuple_tys[0]->kind == MB_TY_REF) {
                    mb_strbuf_push_char(em->out, '&');
                }
                mb_strbuf_push_str(em->out, it);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, "]); break; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_GET_UNCHECKED) {
                MbStr iv = emit_expr(em, e->args[0]);
                bool is_ref_arr = (e->is_array_index && e->lhs->resolved_ty != NULL &&
                                   e->lhs->resolved_ty->kind == MB_TY_REF);
                mb_strbuf_init(&sb);
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? "(&(*(" : "(&(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? "))[(size_t)(" : ")[(size_t)(");
                    mb_strbuf_push_str(&sb, iv);
                    mb_strbuf_push_cstr(&sb, ")])");
                } else {
                    mb_strbuf_push_cstr(&sb, "(&((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, ").ptr[(size_t)(");
                    mb_strbuf_push_str(&sb, iv);
                    mb_strbuf_push_cstr(&sb, ")]))");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_SLICE_GET_UNCHECKED_RANGE) {
                const MbExpr *rng = e->args[0];
                MbStr lo_v = (rng->lhs != NULL) ? emit_expr(em, rng->lhs) : mb_str_from_cstr("((size_t)0u)");
                MbStr hi_v = (rng->rhs != NULL) ? emit_expr(em, rng->rhs) : mb_str_empty();
                MbStr sl = em_fresh_tmp(em, "_mb_gu");
                MbStr lo_t = em_fresh_tmp(em, "_mb_glo");
                MbStr hi_t = em_fresh_tmp(em, "_mb_ghi");
                MbStr out = em_fresh_tmp(em, "_mb_guo");
                bool is_ref_arr = (e->is_array_index && e->lhs->resolved_ty != NULL &&
                                   e->lhs->resolved_ty->kind == MB_TY_REF);
                if (!e->is_array_index) {
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                if (hi_v.len > 0u) {
                    mb_strbuf_push_cstr(em->out, "(size_t)(");
                    mb_strbuf_push_str(em->out, hi_v);
                    mb_strbuf_push_char(em->out, ')');
                    if (rng->range_inclusive) { mb_strbuf_push_cstr(em->out, " + 1u"); }
                } else if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "))");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, is_ref_arr ? "(*(" : "(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, is_ref_arr ? ")) + " : ") + ");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                }
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_FILL) {
                MbStr fv = emit_expr(em, e->args[0]);
                MbStr val = em_fresh_tmp(em, "_mb_fv");
                MbStr idx = em_fresh_tmp(em, "_mb_fi");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, val);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, fv);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->is_array_index) {
                    bool is_ref_arr = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, ")); ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_cstr(em->out, is_ref_arr ? "(*(" : "(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, is_ref_arr ? "))[" : ")[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, val);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                } else {
                    MbStr sl = em_fresh_tmp(em, "_mb_fsl");
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, val);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                }
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_SLICE_STARTS_WITH || e->rt_method == MB_RT_SLICE_ENDS_WITH) {
                MbStr sv = em_fresh_tmp(em, "_mb_slw");
                MbStr pv = em_fresh_tmp(em, "_mb_slp");
                MbStr pat = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_slr");
                const MbType *el_ty = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_SLICE)
                                          ? e->lhs->resolved_ty->inner
                                          : NULL;
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, pv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, pat);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len >= ");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, ".len && (");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr");
                if (e->rt_method == MB_RT_SLICE_ENDS_WITH) {
                    mb_strbuf_push_cstr(em->out, " + (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len)");
                }
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, pv);
                mb_strbuf_push_cstr(em->out, ".len * sizeof(");
                if (el_ty != NULL) {
                    push_c_type(em->out, el_ty);
                } else {
                    mb_strbuf_push_cstr(em->out, "uint8_t");
                }
                mb_strbuf_push_cstr(em->out, ")) == 0));\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_CONTAINS) {
                MbStr sv = em_fresh_tmp(em, "_mb_sc");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_scr");
                MbStr idx = em_fresh_tmp(em, "_mb_sci");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = false;\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_scp");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = true; } else if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) { for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " <= ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if (memcmp(");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = true; break; } } }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if ((uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = true; break; } }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_STR_TRIM || e->rt_method == MB_RT_STR_TRIM_START ||
                e->rt_method == MB_RT_STR_TRIM_END) {
                MbStr sv = em_fresh_tmp(em, "_mb_tr");
                MbStr lo = em_fresh_tmp(em, "_mb_trl");
                MbStr hi = em_fresh_tmp(em, "_mb_trh");
                MbStr out = em_fresh_tmp(em, "_mb_tro");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, "; size_t ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " = 0u; size_t ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                if (e->rt_method == MB_RT_STR_TRIM || e->rt_method == MB_RT_STR_TRIM_START) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "while (");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " && ((uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, "] == ' ' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, "] == '\\t' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, "] == '\\n' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, "] == '\\r')) { ");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " += 1u; }\n");
                }
                if (e->rt_method == MB_RT_STR_TRIM || e->rt_method == MB_RT_STR_TRIM_END) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "while (");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " > ");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " && ((uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " - 1u] == ' ' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " - 1u] == '\\t' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " - 1u] == '\\n' || (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " - 1u] == '\\r')) { ");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " -= 1u; }\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " };\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_SPLIT_ONCE || e->rt_method == MB_RT_STR_RSPLIT_ONCE) {
                bool is_rsplit = (e->rt_method == MB_RT_STR_RSPLIT_ONCE);
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sv = em_fresh_tmp(em, "_mb_so");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_sor");
                MbStr idx = em_fresh_tmp(em, "_mb_soi");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; memset(&");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ")); ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_None;\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_sop");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) { for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " <= ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._0.ptr = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._0.len = ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._1.ptr = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " + ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._1.len = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, is_rsplit ? ".len; } } }\n" : ".len; break; } } }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if ((uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._0.ptr = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._0.len = ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._1.ptr = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " + 1u; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0._1.len = ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, is_rsplit ? " - 1u; } }\n" : " - 1u; break; } }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_STR_STARTS_WITH || e->rt_method == MB_RT_STR_ENDS_WITH) {
                MbStr sv = em_fresh_tmp(em, "_mb_sw");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_swr");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_sp");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len && (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr");
                    if (e->rt_method == MB_RT_STR_ENDS_WITH) {
                        mb_strbuf_push_cstr(em->out, " + (");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len - ");
                        mb_strbuf_push_str(em->out, pv);
                        mb_strbuf_push_cstr(em->out, ".len)");
                    }
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0));\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len > 0u && (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, e->rt_method == MB_RT_STR_STARTS_WITH ? ".ptr[0u]" : ".ptr[");
                    if (e->rt_method == MB_RT_STR_ENDS_WITH) {
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len - 1u]");
                    }
                    mb_strbuf_push_cstr(em->out, " == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, "));\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_STR_FIND || e->rt_method == MB_RT_STR_RFIND) {
                bool is_rev = (e->rt_method == MB_RT_STR_RFIND);
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sv = em_fresh_tmp(em, "_mb_sf");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_sfr");
                MbStr idx = em_fresh_tmp(em, "_mb_sfi");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_sfp");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, is_rev ? "__make_Some(" : "__make_Some(0u); } else if (");
                    if (is_rev) {
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len); } else if (");
                    }
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) { ");
                    if (is_rev) {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len - ");
                        mb_strbuf_push_str(em->out, pv);
                        mb_strbuf_push_cstr(em->out, ".len + 1u; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " > 0u; ) { ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " -= 1u; if (memcmp(");
                    } else {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " = 0u; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " + ");
                        mb_strbuf_push_str(em->out, pv);
                        mb_strbuf_push_cstr(em->out, ".len <= ");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " += 1u) { if (memcmp(");
                    }
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "); break; } } }\n");
                } else if (pt != NULL && pt->kind == MB_TY_ARRAY) {
                    MbStr ki = em_fresh_tmp(em, "_mb_sfk");
                    MbStr hit = em_fresh_tmp(em, "_mb_sfh");
                    em_indent(em);
                    if (is_rev) {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " > 0u; ) { ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " -= 1u; ");
                    } else {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " = 0u; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " < ");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    }
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, hit);
                    mb_strbuf_push_cstr(em->out, " = false; for (size_t ");
                    mb_strbuf_push_str(em->out, ki);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, ki);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_u64(em->out, pt->array_len);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, ki);
                    mb_strbuf_push_cstr(em->out, " += 1u) { if ((uint32_t)(unsigned char)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] == (uint32_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")[");
                    mb_strbuf_push_str(em->out, ki);
                    mb_strbuf_push_cstr(em->out, "]) { ");
                    mb_strbuf_push_str(em->out, hit);
                    mb_strbuf_push_cstr(em->out, " = true; break; } } if (");
                    mb_strbuf_push_str(em->out, hit);
                    mb_strbuf_push_cstr(em->out, ") { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "); break; } }\n");
                    return out;
                } else {
                    bool pat_is_fn = (pt != NULL && pt->kind == MB_TY_FN_PTR);
                    em_indent(em);
                    if (is_rev) {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, " > 0u; ) { ");
                        mb_strbuf_push_str(em->out, idx);
                        if (pat_is_fn) {
                            mb_strbuf_push_cstr(em->out, " -= 1u; if (");
                            mb_strbuf_push_str(em->out, pat);
                            mb_strbuf_push_cstr(em->out, "((uint32_t)(unsigned char)");
                            mb_strbuf_push_str(em->out, sv);
                            mb_strbuf_push_cstr(em->out, ".ptr[");
                            mb_strbuf_push_str(em->out, idx);
                            mb_strbuf_push_cstr(em->out, "])) { ");
                        } else {
                            mb_strbuf_push_cstr(em->out, " -= 1u; if ((uint32_t)(unsigned char)");
                            mb_strbuf_push_str(em->out, sv);
                            mb_strbuf_push_cstr(em->out, ".ptr[");
                            mb_strbuf_push_str(em->out, idx);
                            mb_strbuf_push_cstr(em->out, "] == (uint32_t)(");
                            mb_strbuf_push_str(em->out, pat);
                            mb_strbuf_push_cstr(em->out, ")) { ");
                        }
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some(");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, "); break; } }\n");
                        return out;
                    }
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                    mb_strbuf_push_str(em->out, idx);
                    if (pat_is_fn) {
                        mb_strbuf_push_cstr(em->out, " += 1u) { if (");
                        mb_strbuf_push_str(em->out, pat);
                        mb_strbuf_push_cstr(em->out, "((uint32_t)(unsigned char)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".ptr[");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, "])) { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some(");
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, "); break; } }\n");
                        return out;
                    }
                    mb_strbuf_push_cstr(em->out, " += 1u) { if ((uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "] == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    mb_strbuf_push_str(em->out, idx);
                    mb_strbuf_push_cstr(em->out, "); break; } }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_STR_STRIP_PREFIX) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sv = em_fresh_tmp(em, "_mb_sp");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_spr");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_spp");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len && (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0)) { MbStrSlice _t = { ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len, ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len }; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(_t); }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len > 0u && (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[0u] == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")) { MbStrSlice _t = { ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + 1u, ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u }; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(_t); }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_STR_STRIP_SUFFIX) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sv = em_fresh_tmp(em, "_mb_ss");
                MbStr pat = emit_expr(em, e->args[0]);
                const MbType *pt = e->args[0]->resolved_ty;
                bool pat_is_str = (pt != NULL && pt->kind == MB_TY_REF && pt->inner != NULL &&
                                   pt->inner->kind == MB_TY_PRIM && pt->inner->prim == MB_PRIM_STR);
                MbStr out = em_fresh_tmp(em, "_mb_ssr");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                if (pat_is_str) {
                    MbStr pv = em_fresh_tmp(em, "_mb_ssp");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len >= ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len && (");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len == 0u || memcmp(");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr + (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len), ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len) == 0)) { MbStrSlice _t = { ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, pv);
                    mb_strbuf_push_cstr(em->out, ".len }; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(_t); }\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len > 0u && (uint8_t)");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u] == (uint8_t)(");
                    mb_strbuf_push_str(em->out, pat);
                    mb_strbuf_push_cstr(em->out, ")) { MbStrSlice _t = { ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len - 1u }; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(_t); }\n");
                }
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_WINDOWS) {
                MbStr sl = em_fresh_tmp(em, "_mb_wsl");
                MbStr wv = emit_expr(em, e->args[0]);
                MbStr tmp = em_fresh_tmp(em, "_mb_win");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".ptr = (");
                push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr);\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".width = (size_t)(");
                mb_strbuf_push_str(em->out, wv);
                mb_strbuf_push_cstr(em->out, ");\n");
                return tmp;
            }
            if (e->rt_method == MB_RT_ARRAY_AS_SLICE) {
                MbStr out = em_fresh_tmp(em, "_mb_asl");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                    mb_strbuf_push_cstr(em->out, "(*(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, "))");
                } else {
                    mb_strbuf_push_str(em->out, recv);
                }
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = (size_t)");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u;\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_CHUNKS_EXACT || e->rt_method == MB_RT_SLICE_CHUNKS_EXACT_MUT ||
                e->rt_method == MB_RT_SLICE_CHUNKS) {
                MbStr sl = recv;
                MbStr cv = (e->arg_count > 0u) ? emit_expr(em, e->args[0]) : mb_str_empty();
                MbStr tmp = em_fresh_tmp(em, "_mb_chk");
                if (!e->is_array_index) {
                    sl = em_fresh_tmp(em, "_mb_csl");
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".ptr = (");
                push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(uintptr_t)(");
                if (e->is_array_index) {
                    if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                        mb_strbuf_push_cstr(em->out, "(*(");
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_cstr(em->out, "))");
                    } else {
                        mb_strbuf_push_str(em->out, sl);
                    }
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr");
                }
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".len = ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "(size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u;\n");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len;\n");
                }
                em_indent(em);
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ".chunk_size = ");
                if (e->arg_count > 0u) {
                    mb_strbuf_push_cstr(em->out, "(size_t)(");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ");\n");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                }
                return tmp;
            }
            if (e->rt_method == MB_RT_CHUNKS_REMAINDER) {
                const MbType *base_c = (e->lhs->resolved_ty->kind == MB_TY_REF) ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty;
                MbStr cv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr c = em_fresh_tmp(em, "_mb_cr");
                MbStr full = em_fresh_tmp(em, "_mb_crf");
                MbStr out = em_fresh_tmp(em, "_mb_cro");
                em_indent(em);
                push_c_decl(em->out, base_c, c);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, full);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".chunk_size > 0u) ? ((");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".len / ");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".chunk_size) * ");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".chunk_size) : 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, full);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, c);
                mb_strbuf_push_cstr(em->out, ".len - ");
                mb_strbuf_push_str(em->out, full);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_WIN_FILTER_COUNT) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = emit_expr(em, e->lhs->args[0]);
                MbStr w = em_fresh_tmp(em, "_mb_wf");
                MbStr cnt = em_fresh_tmp(em, "_mb_wfc");
                MbStr idx = em_fresh_tmp(em, "_mb_wfi");
                MbStr slt = em_fresh_tmp(em, "_mb_wfs");
                const MbType *sl_ty = cfn->params[0].ty->inner;
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, w);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".width > 0u && ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".len >= ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".width) { for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".width <= ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) { ");
                push_c_decl(em->out, sl_ty, slt);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, w);
                mb_strbuf_push_cstr(em->out, ".width }; if (");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), &");
                mb_strbuf_push_str(em->out, slt);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " += 1u; } } }\n");
                return cnt;
            }
            if (e->rt_method == MB_RT_BOOL_THEN_SOME) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr av = emit_expr(em, e->args[0]);
                MbStr bv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr out = em_fresh_tmp(em, "_mb_ts");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ") ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ") : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_CHAR_INDICES) {
                MbStr sv = em_fresh_tmp(em, "_mb_ci");
                MbStr out = em_fresh_tmp(em, "_mb_cio");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbCharIndices ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len, 0u };\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_SPLIT_AT) {
                MbStr sv = em_fresh_tmp(em, "_mb_sa");
                MbStr mid = emit_expr(em, e->args[0]);
                MbStr mv = em_fresh_tmp(em, "_mb_sam");
                MbStr out = em_fresh_tmp(em, "_mb_sao");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, mid);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len) { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len, ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0.ptr = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0.len = ");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1.ptr = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1.len = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len - ");
                mb_strbuf_push_str(em->out, mv);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHAR_INDICES_NEXT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *tst = em->prog->structs[e->resolved_struct_idx];
                MbStr iv = em_fresh_tmp(em, "_mb_cii");
                MbStr cp = em_fresh_tmp(em, "_mb_cic");
                MbStr out = em_fresh_tmp(em, "_mb_cin");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, " = 0u; uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (mb_char_indices_next(");
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "" : "&(");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "" : ")");
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, tst->name);
                mb_strbuf_push_cstr(em->out, " _p = { ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " }; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_p); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHARS_RFOLD) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr acc0 = emit_expr(em, e->args[0]);
                MbStr fval = emit_expr(em, e->args[1]);
                MbStr chs = em_fresh_tmp(em, "_mb_rf");
                MbStr acc = em_fresh_tmp(em, "_mb_rfa");
                MbStr cp = em_fresh_tmp(em, "_mb_rfc");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbChars ");
                mb_strbuf_push_str(em->out, chs);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, acc);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, acc0);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (mb_chars_next_back(&");
                mb_strbuf_push_str(em->out, chs);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, acc);
                mb_strbuf_push_cstr(em->out, " = ");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, acc);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, "); }\n");
                return acc;
            }
            if (e->rt_method == MB_RT_STR_IS_ASCII) {
                MbStr sv = em_fresh_tmp(em, "_mb_sa");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "mb_str_is_ascii(");
                mb_strbuf_push_str(&sb, sv);
                mb_strbuf_push_cstr(&sb, ".ptr, ");
                mb_strbuf_push_str(&sb, sv);
                mb_strbuf_push_cstr(&sb, ".len)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_STR_AS_BYTES) {
                MbStr sv = em_fresh_tmp(em, "_mb_sb");
                MbStr out = em_fresh_tmp(em, "_mb_sbo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbSliceConst_u8 ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { (const uint8_t *)");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len };\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_LINES) {
                MbStr sv = em_fresh_tmp(em, "_mb_sl");
                MbStr out = em_fresh_tmp(em, "_mb_slo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbLines ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = mb_str_lines(");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len);\n");
                return out;
            }
            if (e->rt_method == MB_RT_EQ_IGNORE_ASCII_CASE) {
                MbStr sv = em_fresh_tmp(em, "_mb_eqa");
                MbStr bv = em_fresh_tmp(em, "_mb_eqb");
                MbStr arg = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_eqr");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->args[0]->resolved_ty, bv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, arg);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = mb_bytes_eq_ignore_ascii_case((const uint8_t *)");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len, (const uint8_t *)");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ".len);\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_TRIM_START_MATCHES || e->rt_method == MB_RT_STR_TRIM_END_MATCHES) {
                MbStr sv = em_fresh_tmp(em, "_mb_tm");
                MbStr pat = emit_expr(em, e->args[0]);
                MbStr lo = em_fresh_tmp(em, "_mb_tml");
                MbStr hi = em_fresh_tmp(em, "_mb_tmh");
                MbStr out = em_fresh_tmp(em, "_mb_tmo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, "; size_t ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " = 0u; size_t ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                if (e->rt_method == MB_RT_STR_TRIM_START_MATCHES) {
                    bool pat_is_fn = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_FN_PTR);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "while (");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, hi);
                    if (pat_is_fn) {
                        mb_strbuf_push_cstr(em->out, " && ");
                        mb_strbuf_push_str(em->out, pat);
                        mb_strbuf_push_cstr(em->out, "((uint32_t)(unsigned char)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".ptr[");
                        mb_strbuf_push_str(em->out, lo);
                        mb_strbuf_push_cstr(em->out, "])) { ");
                    } else {
                        mb_strbuf_push_cstr(em->out, " && (uint8_t)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".ptr[");
                        mb_strbuf_push_str(em->out, lo);
                        mb_strbuf_push_cstr(em->out, "] == (uint8_t)(");
                        mb_strbuf_push_str(em->out, pat);
                        mb_strbuf_push_cstr(em->out, ")) { ");
                    }
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " += 1u; }\n");
                } else {
                    bool pat_is_fn = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_FN_PTR);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "while (");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " > ");
                    mb_strbuf_push_str(em->out, lo);
                    if (pat_is_fn) {
                        mb_strbuf_push_cstr(em->out, " && ");
                        mb_strbuf_push_str(em->out, pat);
                        mb_strbuf_push_cstr(em->out, "((uint32_t)(unsigned char)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".ptr[");
                        mb_strbuf_push_str(em->out, hi);
                        mb_strbuf_push_cstr(em->out, " - 1u])) { ");
                    } else {
                        mb_strbuf_push_cstr(em->out, " && (uint8_t)");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ".ptr[");
                        mb_strbuf_push_str(em->out, hi);
                        mb_strbuf_push_cstr(em->out, " - 1u] == (uint8_t)(");
                        mb_strbuf_push_str(em->out, pat);
                        mb_strbuf_push_cstr(em->out, ")) { ");
                    }
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " -= 1u; }\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " };\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_SPLIT || e->rt_method == MB_RT_STR_RSPLIT) {
                MbStr sv = em_fresh_tmp(em, "_mb_sp");
                MbStr pat = emit_expr(em, e->args[0]);
                MbStr out = em_fresh_tmp(em, "_mb_spo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSplitIter ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = mb_str_split_iter(");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len, (uint8_t)(");
                mb_strbuf_push_str(em->out, pat);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_cstr(em->out, e->rt_method == MB_RT_STR_RSPLIT ? "true);\n" : "false);\n");
                return out;
            }
            if (e->rt_method == MB_RT_STR_SPLIT_NEXT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sobj = em_fresh_tmp(em, "_mb_sso");
                MbStr sp = em_fresh_tmp(em, "_mb_ssp");
                MbStr sl = em_fresh_tmp(em, "_mb_ssl");
                MbStr out = em_fresh_tmp(em, "_mb_ssno");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSplitIter ");
                mb_strbuf_push_str(em->out, sobj);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "*(" : "");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")" : "");
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "const char *");
                mb_strbuf_push_str(em->out, sp);
                mb_strbuf_push_cstr(em->out, " = NULL; size_t ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (mb_str_split_iter_next(");
                if (e->receiver_is_ptr) {
                    mb_strbuf_push_str(em->out, recv);
                } else {
                    mb_strbuf_push_cstr(em->out, "&");
                    mb_strbuf_push_str(em->out, sobj);
                }
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, sp);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ")) { MbStrSlice _ls = { ");
                mb_strbuf_push_str(em->out, sp);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, " }; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_ls); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_LINES_NEXT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr lobj = em_fresh_tmp(em, "_mb_lo");
                MbStr lp = em_fresh_tmp(em, "_mb_lp");
                MbStr ll = em_fresh_tmp(em, "_mb_ll");
                MbStr out = em_fresh_tmp(em, "_mb_lno");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbLines ");
                mb_strbuf_push_str(em->out, lobj);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "*(" : "");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")" : "");
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "const char *");
                mb_strbuf_push_str(em->out, lp);
                mb_strbuf_push_cstr(em->out, " = NULL; size_t ");
                mb_strbuf_push_str(em->out, ll);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (mb_lines_next(");
                if (e->receiver_is_ptr) {
                    mb_strbuf_push_str(em->out, recv);
                } else {
                    mb_strbuf_push_cstr(em->out, "&");
                    mb_strbuf_push_str(em->out, lobj);
                }
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, lp);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, ll);
                mb_strbuf_push_cstr(em->out, ")) { MbStrSlice _ls = { ");
                mb_strbuf_push_str(em->out, lp);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, ll);
                mb_strbuf_push_cstr(em->out, " }; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_ls); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_MAP) {
                MbStr fval = (e->resolved_closure_call_id >= 0 || e->resolved_fn_idx < 0) ? emit_expr(em, e->args[0]) : mb_str_from_cstr("0u");
                MbStr out = em_fresh_tmp(em, "_mb_mi");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".iter = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".func = ");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_SPLIT) {
                const MbItem *sit = em->prog->structs[e->resolved_struct_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr sl = em_fresh_tmp(em, "_mb_sps");
                MbStr out = em_fresh_tmp(em, "_mb_spo");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = (");
                push_c_type(em->out, sit->fields[0].ty);
                mb_strbuf_push_cstr(em->out, ")(");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr);\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".pred = ");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_FROM_FN_ITER) {
                const MbItem *iter_fn = em->prog->fns[e->resolved_closure_call_id];
                const MbItem *map_fn = em->prog->fns[e->resolved_struct_idx];
                const MbItem *pred_fn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *in_opt_en = em->prog->enums[e->rt_extra_ty->resolved_sym_idx];
                const MbItem *out_opt_en = em->prog->enums[e->resolved_enum_idx];
                MbStr pval = emit_expr(em, e->args[0]);
                MbStr mobj = em_fresh_tmp(em, "_mb_mfo");
                MbStr out = em_fresh_tmp(em, "_mb_mfr");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, mobj);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, out_opt_en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (;;) { ");
                push_c_decl(em->out, e->rt_extra_ty, mb_str_from_cstr("_raw"));
                mb_strbuf_push_cstr(em->out, " = ");
                push_fn_c_name(em->out, iter_fn);
                mb_strbuf_push_cstr(em->out, "(&");
                mb_strbuf_push_str(em->out, mobj);
                mb_strbuf_push_cstr(em->out, ".iter); if (_raw.tag == (uint32_t)");
                mb_strbuf_push_str(em->out, in_opt_en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_None) { break; } ");
                push_c_decl(em->out, map_fn->ret_ty, mb_str_from_cstr("_mv"));
                mb_strbuf_push_cstr(em->out, " = ");
                push_fn_c_name(em->out, map_fn);
                mb_strbuf_push_cstr(em->out, "(&");
                mb_strbuf_push_str(em->out, mobj);
                mb_strbuf_push_cstr(em->out, ".func, _raw.data.Some._0); if (");
                push_fn_c_name(em->out, pred_fn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, pval);
                mb_strbuf_push_cstr(em->out, "), &_mv)) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, out_opt_en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_mv); break; } }\n");
                return out;
            }
            if (e->rt_method >= MB_RT_FLOAT_MIN && e->rt_method <= MB_RT_FLOAT_TO_BITS) {
                bool is32 = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_PRIM &&
                             e->lhs->resolved_ty->prim == MB_PRIM_F32);
                const char *fn_nm =
                    (e->rt_method == MB_RT_FLOAT_MIN) ? (is32 ? "mb_f32_min" : "mb_f64_min") :
                    (e->rt_method == MB_RT_FLOAT_MAX) ? (is32 ? "mb_f32_max" : "mb_f64_max") :
                    (e->rt_method == MB_RT_FLOAT_ABS) ? (is32 ? "mb_f32_abs" : "mb_f64_abs") :
                    (e->rt_method == MB_RT_FLOAT_FLOOR) ? "mb_f64_floor" :
                    (e->rt_method == MB_RT_FLOAT_ROUND) ? "mb_f64_round" :
                    (is32 ? "mb_f32_to_bits" : "mb_f64_to_bits");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, fn_nm);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, recv);
                if (e->arg_count == 1u) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, a0);
                }
                mb_strbuf_push_char(&sb, ')');
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_STR_CHARS) {
                MbStr sv = em_fresh_tmp(em, "_mb_sc");
                MbStr out = em_fresh_tmp(em, "_mb_sco");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbChars ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len };\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHARS_NEXT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr cp = em_fresh_tmp(em, "_mb_cn");
                MbStr out = em_fresh_tmp(em, "_mb_cno");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = mb_chars_next(");
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "" : "&(");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "" : ")");
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ") ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ") : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHARS_AS_STR) {
                MbStr out = em_fresh_tmp(em, "_mb_cas");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = { (");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->ptr, (" : ").ptr, (");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->len };\n" : ").len };\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHARS_ALL) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = (e->resolved_closure_call_id >= 0) ? emit_expr(em, e->args[0]) : mb_str_empty();
                MbStr ch = em_fresh_tmp(em, "_mb_ca");
                MbStr cp = em_fresh_tmp(em, "_mb_cp");
                MbStr out = em_fresh_tmp(em, "_mb_cao");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbChars ");
                mb_strbuf_push_str(em->out, ch);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "*(" : "");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")" : "");
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = true; uint32_t ");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (mb_chars_next(&");
                mb_strbuf_push_str(em->out, ch);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ")) { if (!");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_char(em->out, '(');
                if (e->resolved_closure_call_id >= 0) {
                    mb_strbuf_push_cstr(em->out, "&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                }
                mb_strbuf_push_str(em->out, cp);
                mb_strbuf_push_cstr(em->out, ")) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = false; break; } }\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHARS_CLONE) {
                MbStr out = em_fresh_tmp(em, "_mb_ccl");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbChars ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_CHAR_IS_ASCII_GRAPHIC || e->rt_method == MB_RT_CHAR_IS_ASCII_LOWER ||
                e->rt_method == MB_RT_CHAR_IS_ASCII_UPPER || e->rt_method == MB_RT_CHAR_IS_ASCII_PUNCT) {
                MbStr cv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr ct = em_fresh_tmp(em, "_mb_cg");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, ct);
                mb_strbuf_push_cstr(em->out, " = (uint32_t)(");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ");\n");
                mb_strbuf_init(&sb);
                if (e->rt_method == MB_RT_CHAR_IS_ASCII_GRAPHIC) {
                    mb_strbuf_push_cstr(&sb, "("); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= 0x21u && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= 0x7eu)");
                } else if (e->rt_method == MB_RT_CHAR_IS_ASCII_LOWER) {
                    mb_strbuf_push_cstr(&sb, "("); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= (uint32_t)'a' && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= (uint32_t)'z')");
                } else if (e->rt_method == MB_RT_CHAR_IS_ASCII_UPPER) {
                    mb_strbuf_push_cstr(&sb, "("); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= (uint32_t)'A' && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= (uint32_t)'Z')");
                } else {
                    mb_strbuf_push_cstr(&sb, "(("); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= 0x21u && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= 0x2fu) || (");
                    mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= 0x3au && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= 0x40u) || (");
                    mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= 0x5bu && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= 0x60u) || (");
                    mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " >= 0x7bu && "); mb_strbuf_push_str(&sb, ct); mb_strbuf_push_cstr(&sb, " <= 0x7eu))");
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_CHAR_TO_ASCII_LOWER || e->rt_method == MB_RT_CHAR_TO_ASCII_UPPER) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr ct = em_fresh_tmp(em, "_mb_ac");
                const char *cname = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                                     e->resolved_ty->prim == MB_PRIM_U8)
                                        ? "uint8_t"
                                        : "uint32_t";
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, ct);
                mb_strbuf_push_cstr(em->out, " = (uint32_t)(");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ");\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_cstr(&sb, cname);
                mb_strbuf_push_cstr(&sb, ")((");
                mb_strbuf_push_str(&sb, ct);
                if (e->rt_method == MB_RT_CHAR_TO_ASCII_LOWER) {
                    mb_strbuf_push_cstr(&sb, " >= (uint32_t)'A' && ");
                    mb_strbuf_push_str(&sb, ct);
                    mb_strbuf_push_cstr(&sb, " <= (uint32_t)'Z') ? (");
                    mb_strbuf_push_str(&sb, ct);
                    mb_strbuf_push_cstr(&sb, " + 32u) : ");
                } else {
                    mb_strbuf_push_cstr(&sb, " >= (uint32_t)'a' && ");
                    mb_strbuf_push_str(&sb, ct);
                    mb_strbuf_push_cstr(&sb, " <= (uint32_t)'z') ? (");
                    mb_strbuf_push_str(&sb, ct);
                    mb_strbuf_push_cstr(&sb, " - 32u) : ");
                }
                mb_strbuf_push_str(&sb, ct);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_CHAR_ESCAPE_DEBUG) {
                MbStr cv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "mb_char_escape_debug((uint32_t)(");
                mb_strbuf_push_str(&sb, cv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_CHAR_ENCODE_UTF8) {
                MbStr cv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr dv = emit_expr(em, e->args[0]);
                const MbType *dt = e->args[0]->resolved_ty;
                MbStr td = em_fresh_tmp(em, "_mb_eu8");
                em_indent(em);
                if (dt != NULL && dt->kind == MB_TY_REF && dt->inner != NULL && dt->inner->kind == MB_TY_ARRAY) {
                    mb_strbuf_push_cstr(em->out, "MbSlice_u8 ");
                    mb_strbuf_push_str(em->out, td);
                    mb_strbuf_push_cstr(em->out, " = { &(*");
                    mb_strbuf_push_str(em->out, dv);
                    mb_strbuf_push_cstr(em->out, ")[0], ");
                    mb_strbuf_push_u64(em->out, dt->inner->array_len);
                    mb_strbuf_push_cstr(em->out, "u };\n");
                } else {
                    push_c_decl(em->out, dt, td);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "mb_char_encode_utf8_str((uint32_t)(");
                mb_strbuf_push_str(&sb, cv);
                mb_strbuf_push_cstr(&sb, "), (uint8_t *)");
                mb_strbuf_push_str(&sb, td);
                mb_strbuf_push_cstr(&sb, ".ptr, ");
                mb_strbuf_push_str(&sb, td);
                mb_strbuf_push_cstr(&sb, ".len)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method >= MB_RT_CHAR_IS_ASCII && e->rt_method <= MB_RT_CHAR_LEN_UTF8) {
                const char *cfn = (e->rt_method == MB_RT_CHAR_IS_ASCII) ? "mb_char_is_ascii" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_ALPHA) ? "mb_char_is_ascii_alphabetic" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_ALNUM) ? "mb_char_is_ascii_alphanumeric" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_DIGIT) ? "mb_char_is_ascii_digit" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_HEX) ? "mb_char_is_ascii_hexdigit" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_CTRL) ? "mb_char_is_ascii_control" :
                                  (e->rt_method == MB_RT_CHAR_IS_ASCII_WS) ? "mb_char_is_ascii_whitespace" :
                                  "mb_char_len_utf8";
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, cfn);
                mb_strbuf_push_cstr(&sb, "((uint32_t)(");
                mb_strbuf_push_str(&sb, rv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_STR_GET_RANGE) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbExpr *rng = e->args[0];
                MbStr lo_v = (rng->lhs != NULL) ? emit_expr(em, rng->lhs) : mb_str_from_cstr("((size_t)0u)");
                MbStr hi_v = (rng->rhs != NULL) ? emit_expr(em, rng->rhs) : mb_str_empty();
                MbStr sv = em_fresh_tmp(em, "_mb_sg");
                MbStr lo_t = em_fresh_tmp(em, "_mb_sglo");
                MbStr hi_t = em_fresh_tmp(em, "_mb_sghi");
                MbStr out = em_fresh_tmp(em, "_mb_sgo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                if (hi_v.len > 0u) {
                    mb_strbuf_push_cstr(em->out, "(size_t)(");
                    mb_strbuf_push_str(em->out, hi_v);
                    mb_strbuf_push_char(em->out, ')');
                    if (rng->range_inclusive) { mb_strbuf_push_cstr(em->out, " + 1u"); }
                } else {
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " <= ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " && ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " <= ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".len) { MbStrSlice _t = { ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " }; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_t); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_GET_RANGE || e->rt_method == MB_RT_SLICE_GET_MUT_RANGE) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbExpr *rng = e->args[0];
                MbStr lo_v = (rng->lhs != NULL) ? emit_expr(em, rng->lhs) : mb_str_from_cstr("((size_t)0u)");
                MbStr hi_v = (rng->rhs != NULL) ? emit_expr(em, rng->rhs) : mb_str_empty();
                MbStr sl = em_fresh_tmp(em, "_mb_gr");
                MbStr lo_t = em_fresh_tmp(em, "_mb_glo");
                MbStr hi_t = em_fresh_tmp(em, "_mb_ghi");
                MbStr out = em_fresh_tmp(em, "_mb_gro");
                if (!e->is_array_index) {
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                if (hi_v.len > 0u) {
                    mb_strbuf_push_cstr(em->out, "(size_t)(");
                    mb_strbuf_push_str(em->out, hi_v);
                    mb_strbuf_push_char(em->out, ')');
                    if (rng->range_inclusive) { mb_strbuf_push_cstr(em->out, " + 1u"); }
                } else if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "))");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " <= ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " && ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " <= ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "))");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ") { ");
                push_c_type(em->out, en->variants[1].tuple_tys[0]);
                mb_strbuf_push_cstr(em->out, " _sub; _sub.ptr = ");
                if (e->is_array_index) {
                    if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                        mb_strbuf_push_cstr(em->out, "(*(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, "))");
                    } else {
                        mb_strbuf_push_str(em->out, recv);
                    }
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr");
                }
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, "; _sub.len = ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_sub); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_SPLIT_FIRST_CHUNK || e->rt_method == MB_RT_SLICE_SPLIT_LAST_CHUNK) {
                bool is_last = (e->rt_method == MB_RT_SLICE_SPLIT_LAST_CHUNK);
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                bool is_m = (tup_st->fields[0].ty != NULL && tup_st->fields[0].ty->is_mut);
                MbStr sl = em_fresh_tmp(em, "_mb_sfc");
                MbStr out = em_fresh_tmp(em, "_mb_sfco");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len >= (size_t)");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u) { ");
                mb_strbuf_push_str(em->out, tup_st->name);
                if (is_last) {
                    mb_strbuf_push_cstr(em->out, " _pr; _pr._0.ptr = ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr; _pr._0.len = ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len - (size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u; _pr._1 = (");
                    if (!is_m) { mb_strbuf_push_cstr(em->out, "const "); }
                    push_c_val_type(em->out, e->lhs->resolved_ty->inner);
                    mb_strbuf_push_cstr(em->out, " (*)[");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "])(");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr + _pr._0.len); ");
                } else {
                    mb_strbuf_push_cstr(em->out, " _pr; _pr._0 = (");
                    if (!is_m) { mb_strbuf_push_cstr(em->out, "const "); }
                    push_c_val_type(em->out, e->lhs->resolved_ty->inner);
                    mb_strbuf_push_cstr(em->out, " (*)[");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "])(");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr); _pr._1.ptr = ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr + (size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u; _pr._1.len = ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len - (size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u; ");
                }
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_pr); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_FIRST_CHUNK || e->rt_method == MB_RT_SLICE_LAST_CHUNK) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr sl = em_fresh_tmp(em, "_mb_fc");
                MbStr out = em_fresh_tmp(em, "_mb_fco");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len >= (size_t)");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some((");
                if (!e->lhs->resolved_ty->is_mut) { mb_strbuf_push_cstr(em->out, "const "); }
                push_c_val_type(em->out, e->lhs->resolved_ty->inner);
                mb_strbuf_push_cstr(em->out, " (*)[");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "])(");
                mb_strbuf_push_str(em->out, sl);
                if (e->rt_method == MB_RT_SLICE_LAST_CHUNK) {
                    mb_strbuf_push_cstr(em->out, ".ptr + (");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len - (size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u))); } else { ");
                } else {
                    mb_strbuf_push_cstr(em->out, ".ptr)); } else { ");
                }
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_TRY_INTO_ARR) {
                MbStr sl_t = em_fresh_tmp(em, "_mb_tia");
                MbStr out = em_fresh_tmp(em, "_mb_tiar");
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl_t);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "memset(&");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "));\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, sl_t);
                mb_strbuf_push_cstr(em->out, ".len == (size_t)");
                mb_strbuf_push_u64(em->out, e->resolved_array_len);
                mb_strbuf_push_cstr(em->out, "u) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_Ok; ");
                if (en->variants[0].tuple_count == 1u &&
                    en->variants[0].tuple_tys[0]->kind == MB_TY_REF &&
                    en->variants[0].tuple_tys[0]->inner != NULL &&
                    en->variants[0].tuple_tys[0]->inner->kind == MB_TY_ARRAY) {
                    const MbType *rty = en->variants[0].tuple_tys[0];
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0 = (");
                    if (!rty->is_mut) { mb_strbuf_push_cstr(em->out, "const "); }
                    push_c_val_type(em->out, rty->inner->inner);
                    mb_strbuf_push_cstr(em->out, " (*)[");
                    mb_strbuf_push_u64(em->out, rty->inner->array_len > 0u ? rty->inner->array_len : 1u);
                    mb_strbuf_push_cstr(em->out, "])(");
                    mb_strbuf_push_str(em->out, sl_t);
                    mb_strbuf_push_cstr(em->out, ".ptr); ");
                } else if (e->resolved_array_len > 0u) {
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0, ");
                    mb_strbuf_push_str(em->out, sl_t);
                    mb_strbuf_push_cstr(em->out, ".ptr, sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0)); ");
                }
                mb_strbuf_push_cstr(em->out, "} else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".tag = (uint32_t)");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__TAG_Err; }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_SPLIT_AT) {
                const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                MbStr mid_v = emit_expr(em, e->args[0]);
                MbStr sl = em_fresh_tmp(em, "_mb_sa");
                MbStr mid_t = em_fresh_tmp(em, "_mb_sam");
                MbStr out = em_fresh_tmp(em, "_mb_sao");
                bool is_ref_arr = (e->is_array_index && e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF);
                if (!e->is_array_index) {
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, mid_v);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, " > ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "(size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ") { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, ", ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "(size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, ", ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tup_st->name);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0.ptr = ");
                if (e->is_array_index) {
                    if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "(*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "))"); }
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr");
                }
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0.len = ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1.ptr = ");
                if (e->is_array_index) {
                    if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "(*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "))"); }
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr");
                }
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1.len = ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "(size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u");
                } else {
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len");
                }
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_SPLIT_AT_CHECKED) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                MbStr mid_v = emit_expr(em, e->args[0]);
                MbStr sl = em_fresh_tmp(em, "_mb_sp");
                MbStr mid_t = em_fresh_tmp(em, "_mb_sm");
                MbStr out = em_fresh_tmp(em, "_mb_spo");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, mid_v);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, " <= ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len) { ");
                mb_strbuf_push_str(em->out, tup_st->name);
                mb_strbuf_push_cstr(em->out, " _pr; _pr._0.ptr = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr; _pr._0.len = ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, "; _pr._1.ptr = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, "; _pr._1.len = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len - ");
                mb_strbuf_push_str(em->out, mid_t);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(_pr); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_FIRST || e->rt_method == MB_RT_SLICE_LAST ||
                e->rt_method == MB_RT_SLICE_GET || e->rt_method == MB_RT_SLICE_GET_MUT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr tmp = em_fresh_tmp(em, "_mb_sr");
                if (e->is_array_index) {
                    bool is_ref_arr = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF);
                    bool is_g = (e->rt_method == MB_RT_SLICE_GET || e->rt_method == MB_RT_SLICE_GET_MUT);
                    if (is_g) {
                        MbStr idx_v = emit_expr(em, e->args[0]);
                        MbStr ix = em_fresh_tmp(em, "_mb_agi");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "size_t ");
                        mb_strbuf_push_str(em->out, ix);
                        mb_strbuf_push_cstr(em->out, " = (size_t)(");
                        mb_strbuf_push_str(em->out, idx_v);
                        mb_strbuf_push_cstr(em->out, ");\n");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, tmp);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "if (");
                        mb_strbuf_push_str(em->out, ix);
                        mb_strbuf_push_cstr(em->out, " < (size_t)");
                        mb_strbuf_push_u64(em->out, e->resolved_array_len);
                        mb_strbuf_push_cstr(em->out, "u) { ");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some(&(");
                        if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "(*("); }
                        mb_strbuf_push_str(em->out, recv);
                        if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "))"); }
                        mb_strbuf_push_cstr(em->out, ")[");
                        mb_strbuf_push_str(em->out, ix);
                        mb_strbuf_push_cstr(em->out, "]); } else { ");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                        return tmp;
                    }
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    if (e->resolved_array_len > 0u) {
                        mb_strbuf_push_cstr(em->out, "__make_Some(&(");
                        if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "(*("); }
                        mb_strbuf_push_str(em->out, recv);
                        if (is_ref_arr) { mb_strbuf_push_cstr(em->out, "))"); }
                        mb_strbuf_push_cstr(em->out, ")[");
                        mb_strbuf_push_u64(em->out, (e->rt_method == MB_RT_SLICE_FIRST) ? 0u : (e->resolved_array_len - 1u));
                        mb_strbuf_push_cstr(em->out, "u]);\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, "__make_None();\n");
                    }
                    return tmp;
                }
                {
                MbStr sl = em_fresh_tmp(em, "_mb_sg");
                bool is_g = (e->rt_method == MB_RT_SLICE_GET || e->rt_method == MB_RT_SLICE_GET_MUT);
                MbStr idx_v = is_g ? emit_expr(em, e->args[0]) : mb_str_empty();
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                if (is_g) {
                    mb_strbuf_push_cstr(em->out, "if ((size_t)(");
                    mb_strbuf_push_str(em->out, idx_v);
                    mb_strbuf_push_cstr(em->out, ") < ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len) { ");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(&");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[(size_t)(");
                    mb_strbuf_push_str(em->out, idx_v);
                    mb_strbuf_push_cstr(em->out, ")]); } else { ");
                } else {
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".len > 0u) { ");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(&");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, (e->rt_method == MB_RT_SLICE_FIRST) ? ".ptr[0u]); } else { " : ".ptr[");
                    if (e->rt_method == MB_RT_SLICE_LAST) {
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_cstr(em->out, ".len - 1u]); } else { ");
                    }
                }
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                return tmp;
                }
            }
            if (e->rt_method == MB_RT_SLICE_COPY_WITHIN) {
                MbStr sl = em_fresh_tmp(em, "_mb_cw");
                MbStr lo = em_fresh_tmp(em, "_mb_cwlo");
                MbStr hi = em_fresh_tmp(em, "_mb_cwhi");
                MbStr dst = em_fresh_tmp(em, "_mb_cwd");
                MbStr cnt = em_fresh_tmp(em, "_mb_cwn");
                const MbExpr *re = e->args[0];
                MbStr dst_v = emit_expr(em, e->args[1]);
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (re->kind == MB_EXPR_RANGE) {
                    MbStr lv = (re->lhs != NULL) ? emit_expr(em, re->lhs) : mb_str_from_cstr("0u");
                    MbStr rv = (re->rhs != NULL) ? emit_expr(em, re->rhs) : mb_str_empty();
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "size_t ");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " = (size_t)(");
                    mb_strbuf_push_str(em->out, lv);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (rv.len > 0u) {
                        mb_strbuf_push_cstr(em->out, "(size_t)(");
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, re->range_inclusive ? ") + 1u" : ")");
                    } else {
                        mb_strbuf_push_str(em->out, sl);
                        mb_strbuf_push_cstr(em->out, ".len");
                    }
                    mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    MbStr rv = emit_expr(em, re);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "size_t ");
                    mb_strbuf_push_str(em->out, lo);
                    mb_strbuf_push_cstr(em->out, " = (size_t)((");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ").start), ");
                    mb_strbuf_push_str(em->out, hi);
                    mb_strbuf_push_cstr(em->out, " = (size_t)((");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ").end);\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, dst_v);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " || ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len) { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len, ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len || ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len - ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, ") { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len, ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " > 0u) { memmove(");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, dst);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, cnt);
                mb_strbuf_push_cstr(em->out, " * sizeof(*");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr)); }\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_SLICE_SORT_UNSTABLE) {
                const MbType *slt = e->lhs->resolved_ty;
                const MbType *elt = (slt != NULL && slt->kind == MB_TY_SLICE) ? slt->inner : NULL;
                MbStr sl = em_fresh_tmp(em, "_mb_srt");
                MbStr si = em_fresh_tmp(em, "_mb_si");
                MbStr sj = em_fresh_tmp(em, "_mb_sj");
                MbStr key = em_fresh_tmp(em, "_mb_sk");
                em_indent(em);
                push_c_decl(em->out, slt, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, si);
                mb_strbuf_push_cstr(em->out, " = 1u; ");
                mb_strbuf_push_str(em->out, si);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, si);
                mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, elt, key);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, si);
                mb_strbuf_push_cstr(em->out, "];\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, si);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, " > 0u && ");
                if (elt != NULL && elt->kind == MB_TY_TUPLE && elt->type_arg_count == 2u) {
                    mb_strbuf_push_cstr(em->out, "(");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, sj);
                    mb_strbuf_push_cstr(em->out, " - 1u]._0 > ");
                    mb_strbuf_push_str(em->out, key);
                    mb_strbuf_push_cstr(em->out, "._0 || (");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, sj);
                    mb_strbuf_push_cstr(em->out, " - 1u]._0 == ");
                    mb_strbuf_push_str(em->out, key);
                    mb_strbuf_push_cstr(em->out, "._0 && ");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, sj);
                    mb_strbuf_push_cstr(em->out, " - 1u]._1 > ");
                    mb_strbuf_push_str(em->out, key);
                    mb_strbuf_push_cstr(em->out, "._1))");
                } else {
                    mb_strbuf_push_cstr(em->out, "(");
                    mb_strbuf_push_str(em->out, sl);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, sj);
                    mb_strbuf_push_cstr(em->out, " - 1u] > ");
                    mb_strbuf_push_str(em->out, key);
                    mb_strbuf_push_cstr(em->out, ")");
                }
                mb_strbuf_push_cstr(em->out, ") { ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, " - 1u]; ");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, " -= 1u; }\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, sj);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, key);
                mb_strbuf_push_cstr(em->out, ";\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_SLICE_SWAP) {
                MbStr sl = em_fresh_tmp(em, "_mb_sw");
                MbStr av = emit_expr(em, e->args[0]);
                MbStr bv = emit_expr(em, e->args[1]);
                MbStr ia = em_fresh_tmp(em, "_mb_swa");
                MbStr ib = em_fresh_tmp(em, "_mb_swb");
                MbStr tmp = em_fresh_tmp(em, "_mb_swt");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, ia);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, ib);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, ia);
                mb_strbuf_push_cstr(em->out, " >= ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len) { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, ia);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len, ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, ib);
                mb_strbuf_push_cstr(em->out, " >= ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len) { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, ib);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len, ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "{ ");
                push_c_decl(em->out, e->lhs->resolved_ty->inner, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, ia);
                mb_strbuf_push_cstr(em->out, "]; ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, ia);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, ib);
                mb_strbuf_push_cstr(em->out, "]; ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[");
                mb_strbuf_push_str(em->out, ib);
                mb_strbuf_push_cstr(em->out, "] = ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "; }\n");
                return mb_str_empty();
            }
            if (e->rt_method == MB_RT_SLICE_COPY_FROM_SLICE) {
                MbStr src = emit_expr(em, e->args[0]);
                MbType *elem_ty = e->lhs->resolved_ty->inner;
                MbType src_slice_ty;
                MbStr s = em_fresh_tmp(em, "_mb_cs");
                memset(&src_slice_ty, 0, sizeof(src_slice_ty));
                src_slice_ty.kind = MB_TY_SLICE;
                src_slice_ty.inner = elem_ty;
                src_slice_ty.is_mut = false;
                src = emit_coerce(em, src, e->args[0]->resolved_ty, &src_slice_ty);
                em_indent(em);
                push_c_decl(em->out, &src_slice_ty, s);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, src);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_u64(em->out, e->lhs->resolved_ty->array_len);
                    mb_strbuf_push_cstr(em->out, "u != ");
                    mb_strbuf_push_str(em->out, s);
                    mb_strbuf_push_cstr(em->out, ".len) { mb_panic_cstr(\"copy_from_slice length mismatch\", ");
                    push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                    mb_strbuf_push_cstr(em->out, "u); }\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, s);
                    mb_strbuf_push_cstr(em->out, ".len > 0u) { memcpy(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, s);
                    mb_strbuf_push_cstr(em->out, ".ptr, ");
                    mb_strbuf_push_str(em->out, s);
                    mb_strbuf_push_cstr(em->out, ".len * sizeof((");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ")[0u])); }\n");
                    return mb_str_empty();
                }
                {
                MbStr d = em_fresh_tmp(em, "_mb_cd");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, d);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, d);
                mb_strbuf_push_cstr(em->out, ".len != ");
                mb_strbuf_push_str(em->out, s);
                mb_strbuf_push_cstr(em->out, ".len) { mb_panic_cstr(\"copy_from_slice length mismatch\", ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, d);
                mb_strbuf_push_cstr(em->out, ".len > 0u) { memcpy(");
                mb_strbuf_push_str(em->out, d);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, s);
                mb_strbuf_push_cstr(em->out, ".ptr, ");
                mb_strbuf_push_str(em->out, d);
                mb_strbuf_push_cstr(em->out, ".len * sizeof(*");
                mb_strbuf_push_str(em->out, d);
                mb_strbuf_push_cstr(em->out, ".ptr)); }\n");
                return mb_str_empty();
                }
            }
            if (e->rt_method == MB_RT_SLICE_PARTITION_POINT) {
                const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                MbStr fval = emit_expr(em, e->args[0]);
                MbStr sl = em_fresh_tmp(em, "_mb_pp");
                MbStr lo = em_fresh_tmp(em, "_mb_lo");
                MbStr hi = em_fresh_tmp(em, "_mb_hi");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " = 0u, ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, ") { size_t _m = ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " + (");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, ") / 2u; if (");
                push_fn_c_name(em->out, cfn);
                mb_strbuf_push_cstr(em->out, "(&(");
                mb_strbuf_push_str(em->out, fval);
                mb_strbuf_push_cstr(em->out, "), &");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr[_m])) { ");
                mb_strbuf_push_str(em->out, lo);
                mb_strbuf_push_cstr(em->out, " = _m + 1u; } else { ");
                mb_strbuf_push_str(em->out, hi);
                mb_strbuf_push_cstr(em->out, " = _m; } }\n");
                return lo;
            }
            if (e->rt_method == MB_RT_INT_IS_MULTIPLE_OF) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr av = emit_expr(em, e->args[0]);
                const MbType *base_pt = (e->lhs->resolved_ty->kind == MB_TY_REF)
                                            ? e->lhs->resolved_ty->inner
                                            : e->lhs->resolved_ty;
                MbStr la = em_fresh_tmp(em, "_mb_ma");
                MbStr lb = em_fresh_tmp(em, "_mb_mb");
                em_indent(em);
                push_c_decl(em->out, base_pt, la);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, base_pt, lb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, lb);
                mb_strbuf_push_cstr(&sb, " == 0) ? (");
                mb_strbuf_push_str(&sb, la);
                mb_strbuf_push_cstr(&sb, " == 0) : ((");
                mb_strbuf_push_str(&sb, la);
                mb_strbuf_push_cstr(&sb, " % ");
                mb_strbuf_push_str(&sb, lb);
                mb_strbuf_push_cstr(&sb, ") == 0))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_UTF8_ERR_VALID_UP_TO) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? ")->valid_up_to" : ").valid_up_to");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_UTF8_ERR_ERROR_LEN) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr tmp = em_fresh_tmp(em, "_mb_uel");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->error_len;\n" : ").error_len;\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, " > 0u) ? ");
                mb_strbuf_push_str(&sb, en->name);
                mb_strbuf_push_cstr(&sb, "__make_Some(");
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, ") : ");
                mb_strbuf_push_str(&sb, en->name);
                mb_strbuf_push_cstr(&sb, "__make_None())");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_LAYOUT_EXTEND) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                MbStr av = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr bv = emit_expr(em, e->args[0]);
                MbStr la = em_fresh_tmp(em, "_mb_lea");
                MbStr lb = em_fresh_tmp(em, "_mb_leb");
                MbStr off = em_fresh_tmp(em, "_mb_leo");
                MbStr out = em_fresh_tmp(em, "_mb_ler");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbLayout ");
                mb_strbuf_push_str(em->out, la);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, av);
                mb_strbuf_push_cstr(em->out, "; MbLayout ");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, la);
                mb_strbuf_push_cstr(em->out, ".size + (");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align > 0u ? (");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align - 1u) : 0u)) & ~(");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align > 0u ? (");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align - 1u) : 0u);\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "{ ");
                mb_strbuf_push_str(em->out, tup_st->name);
                mb_strbuf_push_cstr(em->out, " _p; _p._0 = MbLayout__from_size_align_unchecked(");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".size, (");
                mb_strbuf_push_str(em->out, la);
                mb_strbuf_push_cstr(em->out, ".align > ");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align) ? ");
                mb_strbuf_push_str(em->out, la);
                mb_strbuf_push_cstr(em->out, ".align : ");
                mb_strbuf_push_str(em->out, lb);
                mb_strbuf_push_cstr(em->out, ".align); _p._1 = ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Ok(_p); }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_NEXT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr out = em_fresh_tmp(em, "_mb_in");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if ((");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->len == 0u) { " : ").len == 0u) { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None(); } else { ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, e->for_bind_by_val ? "__make_Some(*((" : "__make_Some((");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? (e->for_bind_by_val ? ")->ptr)); (" : ")->ptr); (")
                                                                 : (e->for_bind_by_val ? ").ptr)); (" : ").ptr); ("));
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->ptr += 1; (" : ").ptr += 1; (");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->len -= 1u; }\n" : ").len -= 1u; }\n");
                return out;
            }
            if (e->rt_method == MB_RT_ITER_LEN) {
                mb_strbuf_init(&sb);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? ")->len" : ").len");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_ITER_SIZE_HINT) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr lv = em_fresh_tmp(em, "_mb_shl");
                MbStr out = em_fresh_tmp(em, "_mb_sho");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->len;\n" : ").len;\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0 = ");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1 = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some(");
                mb_strbuf_push_str(em->out, lv);
                mb_strbuf_push_cstr(em->out, ");\n");
                return out;
            }
            if (e->rt_method == MB_RT_SLICE_UTF8_CHUNKS) {
                MbStr sl = em_fresh_tmp(em, "_mb_uc");
                MbStr out = em_fresh_tmp(em, "_mb_uco");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty, sl);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbUtf8Chunks ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".ptr = (const uint8_t *)");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".ptr; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, sl);
                mb_strbuf_push_cstr(em->out, ".len;\n");
                return out;
            }
            if (e->rt_method == MB_RT_PRIM_CMP || e->rt_method == MB_RT_PRIM_PARTIAL_CMP) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr av = emit_expr(em, e->args[0]);
                MbStr bv = (e->args[0]->resolved_ty != NULL && e->args[0]->resolved_ty->kind == MB_TY_REF)
                               ? pat_deref_if_ref(em, av, e->args[0]->resolved_ty)
                               : av;
                const MbType *base_pt = (e->lhs->resolved_ty->kind == MB_TY_REF)
                                            ? e->lhs->resolved_ty->inner
                                            : e->lhs->resolved_ty;
                MbStr la = em_fresh_tmp(em, "_mb_ca");
                MbStr lb = em_fresh_tmp(em, "_mb_cb");
                em_indent(em);
                push_c_decl(em->out, base_pt, la);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, base_pt, lb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                if (e->rt_method == MB_RT_PRIM_PARTIAL_CMP) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    mb_strbuf_push_str(&sb, en->name);
                    mb_strbuf_push_cstr(&sb, "__make_Some(");
                }
                if (base_pt != NULL && base_pt->kind == MB_TY_PRIM &&
                    (base_pt->prim == MB_PRIM_I128 || base_pt->prim == MB_PRIM_U128)) {
                    const char *cfn = (base_pt->prim == MB_PRIM_I128) ? "mb_i128_cmp" : "mb_u128_cmp";
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_cstr(&sb, cfn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, la);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, lb);
                    mb_strbuf_push_cstr(&sb, ") < 0) ? MB_ORD_LESS : ((");
                    mb_strbuf_push_cstr(&sb, cfn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, la);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, lb);
                    mb_strbuf_push_cstr(&sb, ") > 0) ? MB_ORD_GREATER : MB_ORD_EQUAL))");
                } else {
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, la);
                    mb_strbuf_push_cstr(&sb, " < ");
                    mb_strbuf_push_str(&sb, lb);
                    mb_strbuf_push_cstr(&sb, ") ? MB_ORD_LESS : ((");
                    mb_strbuf_push_str(&sb, la);
                    mb_strbuf_push_cstr(&sb, " > ");
                    mb_strbuf_push_str(&sb, lb);
                    mb_strbuf_push_cstr(&sb, ") ? MB_ORD_GREATER : MB_ORD_EQUAL))");
                }
                if (e->rt_method == MB_RT_PRIM_PARTIAL_CMP) {
                    mb_strbuf_push_char(&sb, ')');
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_STR_CMP || e->rt_method == MB_RT_STR_PARTIAL_CMP) {
                MbStr av = emit_expr(em, e->args[0]);
                mb_strbuf_init(&sb);
                if (e->rt_method == MB_RT_STR_PARTIAL_CMP) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    mb_strbuf_push_str(&sb, en->name);
                    mb_strbuf_push_cstr(&sb, "__make_Some(");
                }
                mb_strbuf_push_cstr(&sb, "mb_str_slice_cmp(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ", ");
                mb_strbuf_push_str(&sb, av);
                mb_strbuf_push_char(&sb, ')');
                if (e->rt_method == MB_RT_STR_PARTIAL_CMP) {
                    mb_strbuf_push_char(&sb, ')');
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_SLICE_CMP) {
                MbStr av = emit_expr(em, e->args[0]);
                MbStr ra = pat_deref_if_ref(em, recv, e->lhs->resolved_ty);
                MbStr rb = pat_deref_if_ref(em, av, e->args[0]->resolved_ty);
                MbStr ta = em_fresh_tmp(em, "_mb_sca");
                MbStr tb = em_fresh_tmp(em, "_mb_scb");
                em_indent(em);
                push_c_decl(em->out, (e->lhs->resolved_ty->kind == MB_TY_REF) ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty, ta);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, ra);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, (e->args[0]->resolved_ty->kind == MB_TY_REF) ? e->args[0]->resolved_ty->inner : e->args[0]->resolved_ty, tb);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rb);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "mb_bytes_cmp((const uint8_t *)");
                mb_strbuf_push_str(&sb, ta);
                mb_strbuf_push_cstr(&sb, ".ptr, ");
                mb_strbuf_push_str(&sb, ta);
                mb_strbuf_push_cstr(&sb, ".len, (const uint8_t *)");
                mb_strbuf_push_str(&sb, tb);
                mb_strbuf_push_cstr(&sb, ".ptr, ");
                mb_strbuf_push_str(&sb, tb);
                mb_strbuf_push_cstr(&sb, ".len)");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_FLOAT_IS_NAN || e->rt_method == MB_RT_FLOAT_IS_INFINITE ||
                e->rt_method == MB_RT_FLOAT_IS_FINITE || e->rt_method == MB_RT_FLOAT_ABS ||
                e->rt_method == MB_RT_FLOAT_TO_BITS ||
                e->rt_method == MB_RT_FLOAT_IS_SIGN_NEG || e->rt_method == MB_RT_FLOAT_IS_SIGN_POS) {
                MbStr fv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                const MbType *bt = (e->lhs->resolved_ty->kind == MB_TY_REF) ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty;
                MbStr tf = em_fresh_tmp(em, "_mb_fv");
                em_indent(em);
                push_c_decl(em->out, bt, tf);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, fv);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                if (e->rt_method == MB_RT_FLOAT_IS_NAN) {
                    mb_strbuf_push_cstr(&sb, "("); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " != "); mb_strbuf_push_str(&sb, tf); mb_strbuf_push_cstr(&sb, ")");
                } else if (e->rt_method == MB_RT_FLOAT_IS_INFINITE) {
                    mb_strbuf_push_cstr(&sb, "(("); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " == "); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, ") && (("); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " - "); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, ") != 0.0))");
                } else if (e->rt_method == MB_RT_FLOAT_IS_FINITE) {
                    mb_strbuf_push_cstr(&sb, "(("); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " - "); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, ") == 0.0)");
                } else if (e->rt_method == MB_RT_FLOAT_IS_SIGN_NEG || e->rt_method == MB_RT_FLOAT_IS_SIGN_POS) {
                    bool is_neg = (e->rt_method == MB_RT_FLOAT_IS_SIGN_NEG);
                    mb_strbuf_push_cstr(&sb, (bt->prim == MB_PRIM_F32) ? "((mb_f32_to_bits(" : "((mb_f64_to_bits(");
                    mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, (bt->prim == MB_PRIM_F32) ? ") >> 31u)" : ") >> 63u)");
                    mb_strbuf_push_cstr(&sb, is_neg ? " != 0u)" : " == 0u)");
                } else if (e->rt_method == MB_RT_FLOAT_ABS) {
                    mb_strbuf_push_cstr(&sb, "("); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " < 0.0 ? -"); mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_cstr(&sb, " : "); mb_strbuf_push_str(&sb, tf); mb_strbuf_push_cstr(&sb, ")");
                } else {
                    mb_strbuf_push_cstr(&sb, (bt->prim == MB_PRIM_F32) ? "mb_f32_to_bits(" : "mb_f64_to_bits(");
                    mb_strbuf_push_str(&sb, tf);
                    mb_strbuf_push_char(&sb, ')');
                }
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_OVERFLOWING_ADD || e->rt_method == MB_RT_INT_OVERFLOWING_SUB ||
                e->rt_method == MB_RT_INT_OVERFLOWING_MUL) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr a0 = emit_expr(em, e->args[0]);
                const MbType *base_pt = (e->lhs->resolved_ty->kind == MB_TY_REF)
                                            ? e->lhs->resolved_ty->inner
                                            : e->lhs->resolved_ty;
                MbPrimKind pk = (base_pt != NULL && base_pt->kind == MB_TY_PRIM) ? base_pt->prim : MB_PRIM_U64;
                const char *op_s = (e->rt_method == MB_RT_INT_OVERFLOWING_ADD) ? "add" :
                                   (e->rt_method == MB_RT_INT_OVERFLOWING_SUB) ? "sub" : "mul";
                const char *pk_s = (pk == MB_PRIM_U8) ? "u8" : (pk == MB_PRIM_U16) ? "u16" :
                                   (pk == MB_PRIM_U32) ? "u32" : (pk == MB_PRIM_U64) ? "u64" :
                                   (pk == MB_PRIM_USIZE) ? "usize" : (pk == MB_PRIM_I8) ? "i8" :
                                   (pk == MB_PRIM_I16) ? "i16" : (pk == MB_PRIM_I32) ? "i32" :
                                   (pk == MB_PRIM_I64) ? "i64" : "isize";
                const char *ty_s = (pk == MB_PRIM_U8) ? "MbOverflowU8" : (pk == MB_PRIM_U16) ? "MbOverflowU16" :
                                   (pk == MB_PRIM_U32) ? "MbOverflowU32" : (pk == MB_PRIM_U64) ? "MbOverflowU64" :
                                   (pk == MB_PRIM_USIZE) ? "MbOverflowUsize" : (pk == MB_PRIM_I8) ? "MbOverflowI8" :
                                   (pk == MB_PRIM_I16) ? "MbOverflowI16" : (pk == MB_PRIM_I32) ? "MbOverflowI32" :
                                   (pk == MB_PRIM_I64) ? "MbOverflowI64" : "MbOverflowIsize";
                MbStr ov = em_fresh_tmp(em, "_mb_ov");
                MbStr out = em_fresh_tmp(em, "_mb_ovo");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, ty_s);
                mb_strbuf_push_char(em->out, ' ');
                mb_strbuf_push_str(em->out, ov);
                mb_strbuf_push_cstr(em->out, " = mb_overflowing_");
                mb_strbuf_push_cstr(em->out, op_s);
                mb_strbuf_push_char(em->out, '_');
                mb_strbuf_push_cstr(em->out, pk_s);
                mb_strbuf_push_char(em->out, '(');
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, a0);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._0 = ");
                mb_strbuf_push_str(em->out, ov);
                mb_strbuf_push_cstr(em->out, ".val; ");
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, "._1 = ");
                mb_strbuf_push_str(em->out, ov);
                mb_strbuf_push_cstr(em->out, ".overflow;\n");
                return out;
            }
            if (e->rt_method == MB_RT_INT_UNSIGNED_ABS) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbPrimKind upk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                     ? e->resolved_ty->prim
                                     : MB_PRIM_U32;
                MbStr tmp = em_fresh_tmp(em, "_mb_ua");
                em_indent(em);
                push_c_decl(em->out, e->lhs->resolved_ty->kind == MB_TY_REF ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, " < 0) ? ((");
                mb_strbuf_push_cstr(&sb, prim_c_name(upk));
                mb_strbuf_push_cstr(&sb, ")(0u - (uint64_t)(");
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, "))) : ((");
                mb_strbuf_push_cstr(&sb, prim_c_name(upk));
                mb_strbuf_push_cstr(&sb, ")(");
                mb_strbuf_push_str(&sb, tmp);
                mb_strbuf_push_cstr(&sb, ")))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_WRAPPING_SHL || e->rt_method == MB_RT_INT_WRAPPING_SHR) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr a0 = emit_expr(em, e->args[0]);
                MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                    ? e->resolved_ty->prim
                                    : MB_PRIM_U32;
                unsigned int mask = (pk == MB_PRIM_U8 || pk == MB_PRIM_I8) ? 7u :
                                    (pk == MB_PRIM_U16 || pk == MB_PRIM_I16) ? 15u :
                                    (pk == MB_PRIM_U32 || pk == MB_PRIM_I32) ? 31u : 63u;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                mb_strbuf_push_cstr(&sb, ")((uint64_t)(");
                mb_strbuf_push_str(&sb, rv);
                mb_strbuf_push_cstr(&sb, ") ");
                mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_INT_WRAPPING_SHL ? "<<" : ">>");
                mb_strbuf_push_cstr(&sb, " (((uint32_t)(");
                mb_strbuf_push_str(&sb, a0);
                mb_strbuf_push_cstr(&sb, ")) & ");
                mb_strbuf_push_u64(&sb, (uint64_t)mask);
                mb_strbuf_push_cstr(&sb, "u)))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_REVERSE_BITS) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                    ? e->resolved_ty->prim : MB_PRIM_U32;
                const char *fn = (pk == MB_PRIM_U8 || pk == MB_PRIM_I8) ? "mb_reverse_bits_u8" :
                                 (pk == MB_PRIM_U16 || pk == MB_PRIM_I16) ? "mb_reverse_bits_u16" :
                                 (pk == MB_PRIM_U32 || pk == MB_PRIM_I32) ? "mb_reverse_bits_u32" :
                                 "mb_reverse_bits_u64";
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                mb_strbuf_push_cstr(&sb, ")");
                mb_strbuf_push_cstr(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                mb_strbuf_push_str(&sb, rv);
                mb_strbuf_push_cstr(&sb, "))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_TO_LE_METH || e->rt_method == MB_RT_INT_SWAP_BYTES_METH) {
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbPrimKind pk = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM)
                                    ? e->resolved_ty->prim
                                    : MB_PRIM_U32;
                if (e->rt_method == MB_RT_INT_TO_LE_METH || pk == MB_PRIM_U8 || pk == MB_PRIM_I8) {
                    return rv;
                }
                if (pk == MB_PRIM_U128 || pk == MB_PRIM_I128) {
                    MbStr tmp = em_fresh_tmp(em, "_mb_bs");
                    MbStr out = em_fresh_tmp(em, "_mb_bso");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lo = mb_swap_bytes_u64(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".hi); ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".hi = mb_swap_bytes_u64(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ".lo);\n");
                    return out;
                }
                {
                    const char *fn = (pk == MB_PRIM_U16) ? "mb_swap_bytes_u16" :
                                     (pk == MB_PRIM_U32) ? "mb_swap_bytes_u32" :
                                     (pk == MB_PRIM_U64) ? "mb_swap_bytes_u64" :
                                     (pk == MB_PRIM_USIZE) ? "mb_swap_bytes_usize" :
                                     (pk == MB_PRIM_I16) ? "mb_swap_bytes_i16" :
                                     (pk == MB_PRIM_I32) ? "mb_swap_bytes_i32" :
                                     (pk == MB_PRIM_I64) ? "mb_swap_bytes_i64" :
                                     "mb_swap_bytes_isize";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
            }
            if (e->rt_method == MB_RT_INT_TO_BE_BYTES) {
                const MbType *rt = e->lhs->resolved_ty;
                const MbType *rt_b = (rt != NULL && rt->kind == MB_TY_REF) ? rt->inner : rt;
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, rt) : recv;
                uint64_t nb_len = e->resolved_ty->array_len;
                MbStr nv = em_fresh_tmp(em, "_mb_bev");
                MbStr nb = em_fresh_tmp(em, "_mb_beb");
                uint64_t bi;
                if (rt_b != NULL && rt_b->kind == MB_TY_PRIM &&
                    (rt_b->prim == MB_PRIM_U128 || rt_b->prim == MB_PRIM_I128)) {
                    em_indent(em);
                    push_c_decl(em->out, rt_b, nv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, nb);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    for (bi = 0u; bi < 8u; bi += 1u) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, nb);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, bi);
                        mb_strbuf_push_cstr(em->out, "u] = (uint8_t)(((");
                        mb_strbuf_push_str(em->out, nv);
                        mb_strbuf_push_cstr(em->out, ".hi) >> ");
                        mb_strbuf_push_u64(em->out, (7u - bi) * 8u);
                        mb_strbuf_push_cstr(em->out, "u) & 0xffu);\n");
                    }
                    for (bi = 0u; bi < 8u; bi += 1u) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, nb);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_u64(em->out, 8u + bi);
                        mb_strbuf_push_cstr(em->out, "u] = (uint8_t)(((");
                        mb_strbuf_push_str(em->out, nv);
                        mb_strbuf_push_cstr(em->out, ".lo) >> ");
                        mb_strbuf_push_u64(em->out, (7u - bi) * 8u);
                        mb_strbuf_push_cstr(em->out, "u) & 0xffu);\n");
                    }
                    return nb;
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint64_t ");
                mb_strbuf_push_str(em->out, nv);
                if (rt_b != NULL && rt_b->kind == MB_TY_PRIM && rt_b->prim == MB_PRIM_F32) {
                    mb_strbuf_push_cstr(em->out, " = (uint64_t)mb_f32_to_bits(");
                } else if (rt_b != NULL && rt_b->kind == MB_TY_PRIM && rt_b->prim == MB_PRIM_F64) {
                    mb_strbuf_push_cstr(em->out, " = mb_f64_to_bits(");
                } else {
                    mb_strbuf_push_cstr(em->out, " = (uint64_t)(");
                }
                mb_strbuf_push_str(em->out, rv);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, nb);
                mb_strbuf_push_cstr(em->out, ";\n");
                for (bi = 0u; bi < nb_len; bi += 1u) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, nb);
                    mb_strbuf_push_char(em->out, '[');
                    mb_strbuf_push_u64(em->out, bi);
                    mb_strbuf_push_cstr(em->out, "u] = (uint8_t)((");
                    mb_strbuf_push_str(em->out, nv);
                    mb_strbuf_push_cstr(em->out, " >> ");
                    mb_strbuf_push_u64(em->out, (nb_len - 1u - bi) * 8u);
                    mb_strbuf_push_cstr(em->out, "u) & 0xffu);\n");
                }
                return nb;
            }
            /* Integer primitive methods */
            if (e->rt_method >= MB_RT_INT_IS_POW2 && e->rt_method <= MB_RT_INT_CAST_UNSIGNED) {
                const MbType *rt = e->lhs->resolved_ty;
                MbPrimKind pk = (rt != NULL && rt->kind == MB_TY_REF) ? rt->inner->prim : rt->prim;
                MbStr rv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, rt) : recv;
                if (e->rt_method == MB_RT_INT_IS_POW2) {
                    const char *fn = (pk == MB_PRIM_U8) ? "mb_is_pow2_u8" :
                                     (pk == MB_PRIM_U16) ? "mb_is_pow2_u16" :
                                     (pk == MB_PRIM_U32) ? "mb_is_pow2_u32" :
                                     (pk == MB_PRIM_USIZE) ? "mb_is_pow2_usize" : "mb_is_pow2_u64";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_WRAPPING_NEG) {
                    const char *fn = (pk == MB_PRIM_U8) ? "mb_wrap_neg_u8" :
                                     (pk == MB_PRIM_U16) ? "mb_wrap_neg_u16" :
                                     (pk == MB_PRIM_U32) ? "mb_wrap_neg_u32" :
                                     (pk == MB_PRIM_USIZE) ? "mb_wrap_neg_usize" : "mb_wrap_neg_u64";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_CHECKED_ADD || e->rt_method == MB_RT_INT_CHECKED_SUB ||
                    e->rt_method == MB_RT_INT_CHECKED_MUL) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    MbStr la = em_fresh_tmp(em, "_mb_ca");
                    MbStr lb = em_fresh_tmp(em, "_mb_cb");
                    MbStr out = em_fresh_tmp(em, "_mb_co");
                    if (pk == MB_PRIM_I128 || pk == MB_PRIM_U128) {
                        const char *fn = (pk == MB_PRIM_I128)
                            ? ((e->rt_method == MB_RT_INT_CHECKED_ADD) ? "mb_i128_checked_add" :
                               (e->rt_method == MB_RT_INT_CHECKED_SUB) ? "mb_i128_checked_sub" : "mb_i128_checked_mul")
                            : ((e->rt_method == MB_RT_INT_CHECKED_ADD) ? "mb_u128_checked_add" :
                               (e->rt_method == MB_RT_INT_CHECKED_SUB) ? "mb_u128_checked_sub" : "mb_u128_checked_mul");
                        MbStr tmpv = em_fresh_tmp(em, "_mb_cv");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_char(em->out, ' ');
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, ", ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, a0);
                        mb_strbuf_push_cstr(em->out, ", ");
                        mb_strbuf_push_str(em->out, tmpv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        push_c_decl(em->out, e->resolved_ty, out);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "if (");
                        mb_strbuf_push_cstr(em->out, fn);
                        mb_strbuf_push_char(em->out, '(');
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, ", ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ", &");
                        mb_strbuf_push_str(em->out, tmpv);
                        mb_strbuf_push_cstr(em->out, ")) { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some(");
                        mb_strbuf_push_str(em->out, tmpv);
                        mb_strbuf_push_cstr(em->out, "); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                        return out;
                    }
                    const char *max_c = (pk == MB_PRIM_U32) ? "UINT32_MAX" :
                                        (pk == MB_PRIM_USIZE) ? "SIZE_MAX" :
                                        (pk == MB_PRIM_U16) ? "UINT16_MAX" :
                                        (pk == MB_PRIM_U8) ? "UINT8_MAX" : "UINT64_MAX";
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, la);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, lb);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, a0);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    if (e->rt_method == MB_RT_INT_CHECKED_ADD) {
                        if (mb_prim_is_signed(pk)) {
                            const char *smax = (pk == MB_PRIM_I8) ? "INT8_MAX" :
                                               (pk == MB_PRIM_I16) ? "INT16_MAX" :
                                               (pk == MB_PRIM_I32) ? "INT32_MAX" :
                                               (pk == MB_PRIM_ISIZE) ? "PTRDIFF_MAX" : "INT64_MAX";
                            const char *smin = (pk == MB_PRIM_I8) ? "INT8_MIN" :
                                               (pk == MB_PRIM_I16) ? "INT16_MIN" :
                                               (pk == MB_PRIM_I32) ? "INT32_MIN" :
                                               (pk == MB_PRIM_ISIZE) ? "PTRDIFF_MIN" : "INT64_MIN";
                            mb_strbuf_push_cstr(em->out, "if ((");
                            mb_strbuf_push_str(em->out, lb);
                            mb_strbuf_push_cstr(em->out, " > 0 && ");
                            mb_strbuf_push_str(em->out, la);
                            mb_strbuf_push_cstr(em->out, " > ");
                            mb_strbuf_push_cstr(em->out, smax);
                            mb_strbuf_push_cstr(em->out, " - ");
                            mb_strbuf_push_str(em->out, lb);
                            mb_strbuf_push_cstr(em->out, ") || (");
                            mb_strbuf_push_str(em->out, lb);
                            mb_strbuf_push_cstr(em->out, " < 0 && ");
                            mb_strbuf_push_str(em->out, la);
                            mb_strbuf_push_cstr(em->out, " < ");
                            mb_strbuf_push_cstr(em->out, smin);
                            mb_strbuf_push_cstr(em->out, " - ");
                            mb_strbuf_push_str(em->out, lb);
                            mb_strbuf_push_cstr(em->out, ")) { ");
                        } else {
                            mb_strbuf_push_cstr(em->out, "if (");
                            mb_strbuf_push_str(em->out, la);
                            mb_strbuf_push_cstr(em->out, " > (");
                            mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                            mb_strbuf_push_cstr(em->out, ")(");
                            mb_strbuf_push_cstr(em->out, max_c);
                            mb_strbuf_push_cstr(em->out, " - ");
                            mb_strbuf_push_str(em->out, lb);
                            mb_strbuf_push_cstr(em->out, ")) { ");
                        }
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some((");
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_cstr(em->out, ")(");
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " + ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ")); }\n");
                    } else if (e->rt_method == MB_RT_INT_CHECKED_SUB) {
                        mb_strbuf_push_cstr(em->out, "if (");
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " < ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ") { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some((");
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_cstr(em->out, ")(");
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " - ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ")); }\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, "if (");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, " != 0u && ");
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " > (");
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_cstr(em->out, ")(");
                        mb_strbuf_push_cstr(em->out, max_c);
                        mb_strbuf_push_cstr(em->out, " / ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ")) { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some((");
                        mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                        mb_strbuf_push_cstr(em->out, ")(");
                        mb_strbuf_push_str(em->out, la);
                        mb_strbuf_push_cstr(em->out, " * ");
                        mb_strbuf_push_str(em->out, lb);
                        mb_strbuf_push_cstr(em->out, ")); }\n");
                    }
                    return out;
                }
                if (e->rt_method == MB_RT_INT_WRAPPING_ADD || e->rt_method == MB_RT_INT_WRAPPING_SUB ||
                    e->rt_method == MB_RT_INT_WRAPPING_MUL) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    const char *op = (e->rt_method == MB_RT_INT_WRAPPING_ADD) ? " + " :
                                     (e->rt_method == MB_RT_INT_WRAPPING_SUB) ? " - " : " * ";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                    mb_strbuf_push_cstr(&sb, ")((uint64_t)(");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ")");
                    mb_strbuf_push_cstr(&sb, op);
                    mb_strbuf_push_cstr(&sb, "(uint64_t)(");
                    mb_strbuf_push_str(&sb, a0);
                    mb_strbuf_push_cstr(&sb, ")))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_SATURATING_ADD || e->rt_method == MB_RT_INT_SATURATING_SUB ||
                    e->rt_method == MB_RT_INT_SATURATING_MUL) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    if (pk == MB_PRIM_U8 || pk == MB_PRIM_U16) {
                        uint64_t mx = (pk == MB_PRIM_U8) ? 255u : 65535u;
                        mb_strbuf_init(&sb);
                        if (e->rt_method == MB_RT_INT_SATURATING_SUB) {
                            mb_strbuf_push_cstr(&sb, "((");
                            mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                            mb_strbuf_push_cstr(&sb, ")mb_sat_sub_u32((uint32_t)(");
                            mb_strbuf_push_str(&sb, rv);
                            mb_strbuf_push_cstr(&sb, "), (uint32_t)(");
                            mb_strbuf_push_str(&sb, a0);
                            mb_strbuf_push_cstr(&sb, ")))");
                        } else {
                            MbStr stmp = em_fresh_tmp(em, "_mb_sat");
                            em_indent(em);
                            mb_strbuf_push_cstr(em->out, "uint32_t ");
                            mb_strbuf_push_str(em->out, stmp);
                            mb_strbuf_push_cstr(em->out, e->rt_method == MB_RT_INT_SATURATING_ADD
                                                             ? " = (uint32_t)(" : " = (uint32_t)(");
                            mb_strbuf_push_str(em->out, rv);
                            mb_strbuf_push_cstr(em->out, e->rt_method == MB_RT_INT_SATURATING_ADD
                                                             ? ") + (uint32_t)(" : ") * (uint32_t)(");
                            mb_strbuf_push_str(em->out, a0);
                            mb_strbuf_push_cstr(em->out, ");\n");
                            mb_strbuf_push_cstr(&sb, "((");
                            mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                            mb_strbuf_push_cstr(&sb, ")(");
                            mb_strbuf_push_str(&sb, stmp);
                            mb_strbuf_push_cstr(&sb, " > ");
                            mb_strbuf_push_u64(&sb, mx);
                            mb_strbuf_push_cstr(&sb, "u ? ");
                            mb_strbuf_push_u64(&sb, mx);
                            mb_strbuf_push_cstr(&sb, "u : ");
                            mb_strbuf_push_str(&sb, stmp);
                            mb_strbuf_push_cstr(&sb, "))");
                        }
                        res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                        mb_strbuf_free(&sb);
                        return res;
                    }
                    {
                    const char *fn = "mb_sat_add_u64";
                    if (e->rt_method == MB_RT_INT_SATURATING_ADD) {
                        fn = (pk == MB_PRIM_U32) ? "mb_sat_add_u32" :
                             (pk == MB_PRIM_USIZE) ? "mb_sat_add_usize" :
                             (pk == MB_PRIM_I64) ? "mb_sat_add_i64" : "mb_sat_add_u64";
                    } else if (e->rt_method == MB_RT_INT_SATURATING_SUB) {
                        fn = (pk == MB_PRIM_U32) ? "mb_sat_sub_u32" :
                             (pk == MB_PRIM_USIZE) ? "mb_sat_sub_usize" :
                             (pk == MB_PRIM_I64) ? "mb_sat_sub_i64" : "mb_sat_sub_u64";
                    } else {
                        fn = (pk == MB_PRIM_U32) ? "mb_sat_mul_u32" :
                             (pk == MB_PRIM_USIZE) ? "mb_sat_mul_usize" : "mb_sat_mul_u64";
                    }
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, a0);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                    }
                }
                if (e->rt_method == MB_RT_INT_DIV_CEIL || e->rt_method == MB_RT_INT_NEXT_MULTIPLE_OF) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    MbStr q = em_fresh_tmp(em, "_mb_dcq");
                    MbStr d = em_fresh_tmp(em, "_mb_dcd");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, d);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, a0);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, q);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, q);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    if (e->rt_method == MB_RT_INT_NEXT_MULTIPLE_OF) {
                        mb_strbuf_push_cstr(em->out, ")(((");
                        mb_strbuf_push_str(em->out, q);
                        mb_strbuf_push_cstr(em->out, " / ");
                        mb_strbuf_push_str(em->out, d);
                        mb_strbuf_push_cstr(em->out, ") + ((");
                        mb_strbuf_push_str(em->out, q);
                        mb_strbuf_push_cstr(em->out, " % ");
                        mb_strbuf_push_str(em->out, d);
                        mb_strbuf_push_cstr(em->out, ") != 0 ? 1 : 0)) * ");
                        mb_strbuf_push_str(em->out, d);
                        mb_strbuf_push_cstr(em->out, ");\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, ")((");
                        mb_strbuf_push_str(em->out, q);
                        mb_strbuf_push_cstr(em->out, " / ");
                        mb_strbuf_push_str(em->out, d);
                        mb_strbuf_push_cstr(em->out, ") + ((");
                        mb_strbuf_push_str(em->out, q);
                        mb_strbuf_push_cstr(em->out, " % ");
                        mb_strbuf_push_str(em->out, d);
                        mb_strbuf_push_cstr(em->out, ") != 0 ? 1 : 0));\n");
                    }
                    return q;
                }
                if (e->rt_method == MB_RT_INT_ROTATE_LEFT || e->rt_method == MB_RT_INT_ROTATE_RIGHT) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    const char *fn = (e->rt_method == MB_RT_INT_ROTATE_LEFT)
                                         ? ((pk == MB_PRIM_U32) ? "mb_rotl_u32" : "mb_rotl_u64")
                                         : ((pk == MB_PRIM_U32) ? "mb_rotr_u32" : "mb_rotr_u64");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, a0);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_TO_NE_BYTES) {
                    MbStr nv = em_fresh_tmp(em, "_mb_nv");
                    MbStr nb = em_fresh_tmp(em, "_mb_nb");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, nv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, nb);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, nb);
                    mb_strbuf_push_cstr(em->out, ", &");
                    mb_strbuf_push_str(em->out, nv);
                    mb_strbuf_push_cstr(em->out, ", sizeof(");
                    mb_strbuf_push_str(em->out, nb);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    return nb;
                }
                if (e->rt_method == MB_RT_INT_LEADING_ZEROS || e->rt_method == MB_RT_INT_TRAILING_ZEROS ||
                    e->rt_method == MB_RT_INT_COUNT_ONES) {
                    bool is_32 = (pk == MB_PRIM_U32 || pk == MB_PRIM_I32);
                    const char *fn = (e->rt_method == MB_RT_INT_LEADING_ZEROS)
                                         ? (is_32 ? "mb_clz_u32" : "mb_clz_u64")
                                         : (e->rt_method == MB_RT_INT_TRAILING_ZEROS)
                                               ? (is_32 ? "mb_ctz_u32" : "mb_ctz_u64")
                                               : "mb_popcnt_u64";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_cstr(&sb, is_32 && e->rt_method != MB_RT_INT_COUNT_ONES ? "((uint32_t)(" : "((uint64_t)(");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, "))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_MIN || e->rt_method == MB_RT_INT_MAX) {
                    MbStr a0 = emit_expr(em, e->args[0]);
                    MbStr ta = em_fresh_tmp(em, "_mb_ma");
                    MbStr tb = em_fresh_tmp(em, "_mb_mb");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, ta);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, tb);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, a0);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, ta);
                    mb_strbuf_push_cstr(&sb, e->rt_method == MB_RT_INT_MIN ? " < " : " > ");
                    mb_strbuf_push_str(&sb, tb);
                    mb_strbuf_push_cstr(&sb, " ? ");
                    mb_strbuf_push_str(&sb, ta);
                    mb_strbuf_push_cstr(&sb, " : ");
                    mb_strbuf_push_str(&sb, tb);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_INT_CAST_SIGNED || e->rt_method == MB_RT_INT_CAST_UNSIGNED) {
                    if (pk == MB_PRIM_U128 || pk == MB_PRIM_I128) {
                        return rv;
                    }
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    push_c_type(&sb, e->resolved_ty);
                    mb_strbuf_push_cstr(&sb, ")(");
                    mb_strbuf_push_str(&sb, rv);
                    mb_strbuf_push_cstr(&sb, "))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
            }

            if (e->rt_method == MB_RT_INT_NEXT_POW2) {
                MbPrimKind pk = e->resolved_ty->prim;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "((");
                mb_strbuf_push_cstr(&sb, prim_c_name(pk));
                mb_strbuf_push_cstr(&sb, ")mb_next_pow2_u64((uint64_t)(");
                mb_strbuf_push_str(&sb, recv);
                mb_strbuf_push_cstr(&sb, ")))");
                res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return res;
            }
            if (e->rt_method == MB_RT_INT_CHECKED_NEXT_POW2) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                const MbType *rt = e->lhs->resolved_ty;
                MbPrimKind pk = (rt->kind == MB_TY_REF && rt->inner != NULL) ? rt->inner->prim : rt->prim;
                MbStr vv = em_fresh_tmp(em, "_mb_cnp");
                MbStr out = em_fresh_tmp(em, "_mb_cnpo");
                const char *lim = (pk == MB_PRIM_U8) ? "UINT64_C(128)" :
                                  (pk == MB_PRIM_U16) ? "UINT64_C(32768)" :
                                  (pk == MB_PRIM_U32) ? "UINT64_C(2147483648)" :
                                  "UINT64_C(9223372036854775808)";
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint64_t ");
                mb_strbuf_push_str(em->out, vv);
                mb_strbuf_push_cstr(em->out, " = (uint64_t)(");
                mb_strbuf_push_str(em->out, recv);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, " = (");
                mb_strbuf_push_str(em->out, vv);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_cstr(em->out, lim);
                mb_strbuf_push_cstr(em->out, ") ? ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None() : ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_Some((");
                mb_strbuf_push_cstr(em->out, prim_c_name(pk));
                mb_strbuf_push_cstr(em->out, ")mb_next_pow2_u64(");
                mb_strbuf_push_str(em->out, vv);
                mb_strbuf_push_cstr(em->out, "));\n");
                return out;
            }
            if (e->rt_method == MB_RT_BOOL_THEN || e->rt_method == MB_RT_BOOL_THEN_SOME) {
                const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                MbStr bv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                MbStr cond_t = em_fresh_tmp(em, "_mb_bt");
                MbStr out = em_fresh_tmp(em, "_mb_bto");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, cond_t);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, bv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, cond_t);
                mb_strbuf_push_cstr(em->out, ") {\n");
                em->indent += 1u;
                if (e->rt_method == MB_RT_BOOL_THEN) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr fv = emit_expr(em, e->args[0]);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fv);
                    mb_strbuf_push_cstr(em->out, ")));\n");
                } else {
                    MbStr av = emit_expr(em, e->args[0]);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ");\n");
                }
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "} else {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_str(em->out, out);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, en->name);
                mb_strbuf_push_cstr(em->out, "__make_None();\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return out;
            }
            /* Option / Result built-in methods */
            if ((e->rt_method >= MB_RT_OPT_IS_SOME && e->rt_method <= MB_RT_RES_MAP_ERR) ||
                e->rt_method == MB_RT_RES_MAP || e->rt_method == MB_RT_RES_MAP_SOME ||
                e->rt_method == MB_RT_OPT_UNWRAP_OR_DEFAULT ||
                e->rt_method == MB_RT_OPT_OR_ELSE || e->rt_method == MB_RT_OPT_MAP_OR ||
                e->rt_method == MB_RT_OPT_MAP_OR_ELSE ||
                e->rt_method == MB_RT_OPT_FILTER || e->rt_method == MB_RT_OPT_OK_OR ||
                e->rt_method == MB_RT_OPT_AND_THEN || e->rt_method == MB_RT_OPT_ZIP ||
                e->rt_method == MB_RT_RES_UNWRAP_OR_ELSE) {
                MbStr ov = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                const MbType *base_o = (e->lhs->resolved_ty->kind == MB_TY_REF) ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty;
                const MbItem *src_en = em->prog->enums[base_o->resolved_sym_idx];
                if (e->rt_method == MB_RT_OPT_IS_SOME || e->rt_method == MB_RT_OPT_IS_NONE ||
                    e->rt_method == MB_RT_RES_IS_OK || e->rt_method == MB_RT_RES_IS_ERR) {
                    const char *tname = (e->rt_method == MB_RT_OPT_IS_SOME) ? "__TAG_Some" :
                                        (e->rt_method == MB_RT_OPT_IS_NONE) ? "__TAG_None" :
                                        (e->rt_method == MB_RT_RES_IS_OK) ? "__TAG_Ok" : "__TAG_Err";
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, ov);
                    mb_strbuf_push_cstr(&sb, ").tag == (uint32_t)");
                    mb_strbuf_push_str(&sb, src_en->name);
                    mb_strbuf_push_cstr(&sb, tname);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_OPT_UNWRAP || e->rt_method == MB_RT_RES_UNWRAP) {
                    MbStr t = em_fresh_tmp(em, "_mb_uw");
                    bool is_opt = (e->rt_method == MB_RT_OPT_UNWRAP);
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag != (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, is_opt ? "__TAG_Some) { mb_panic_cstr(\"unwrap on None\", " : "__TAG_Ok) { mb_panic_cstr(\"unwrap on Err\", ");
                    push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                    mb_strbuf_push_cstr(em->out, "u); }\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, t);
                    mb_strbuf_push_cstr(&sb, is_opt ? ".data.Some._0)" : ".data.Ok._0)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_OPT_UNWRAP_OR_DEFAULT) {
                    MbStr t = em_fresh_tmp(em, "_mb_uod");
                    MbStr out = em_fresh_tmp(em, "_mb_uodo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0; } else { memset(&");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ")); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_RES_UNWRAP_OR_ELSE) {
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_ruoe");
                    MbStr ftmp = em_fresh_tmp(em, "_mb_ruoef");
                    MbStr out = em_fresh_tmp(em, "_mb_ruoer");
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, ftmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Ok) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0; } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&");
                    mb_strbuf_push_str(em->out, ftmp);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Err._0); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_UNWRAP_OR || e->rt_method == MB_RT_RES_UNWRAP_OR) {
                    bool is_opt = (e->rt_method == MB_RT_OPT_UNWRAP_OR);
                    MbStr d = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_uo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, t);
                    mb_strbuf_push_cstr(&sb, ".tag == (uint32_t)");
                    mb_strbuf_push_str(&sb, src_en->name);
                    mb_strbuf_push_cstr(&sb, is_opt ? "__TAG_Some ? " : "__TAG_Ok ? ");
                    mb_strbuf_push_str(&sb, t);
                    mb_strbuf_push_cstr(&sb, is_opt ? ".data.Some._0 : (" : ".data.Ok._0 : (");
                    mb_strbuf_push_str(&sb, d);
                    mb_strbuf_push_cstr(&sb, "))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_RES_MAP_SOME) {
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    const MbItem *opt_en = em->prog->enums[e->resolved_struct_idx];
                    MbStr t = em_fresh_tmp(em, "_mb_rms");
                    MbStr out = em_fresh_tmp(em, "_mb_rmso");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Ok) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Ok(");
                    mb_strbuf_push_str(em->out, opt_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0)); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Err(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Err._0); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_RES_MAP) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_rm");
                    MbStr out = em_fresh_tmp(em, "_mb_rmo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Ok) { ");
                    if (mb_type_is_unit(cfn->ret_ty)) {
                        push_fn_c_name(em->out, cfn);
                        mb_strbuf_push_cstr(em->out, "(&(");
                        mb_strbuf_push_str(em->out, fval);
                        mb_strbuf_push_cstr(em->out, "), ");
                        mb_strbuf_push_str(em->out, t);
                        mb_strbuf_push_cstr(em->out, ".data.Ok._0); ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, dst_en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Ok((uint8_t)0u); } else { ");
                    } else {
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, dst_en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Ok(");
                        push_fn_c_name(em->out, cfn);
                        mb_strbuf_push_cstr(em->out, "(&(");
                        mb_strbuf_push_str(em->out, fval);
                        mb_strbuf_push_cstr(em->out, "), ");
                        mb_strbuf_push_str(em->out, t);
                        mb_strbuf_push_cstr(em->out, ".data.Ok._0)); } else { ");
                    }
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Err(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Err._0); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_RES_MAP_ERR) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_rm");
                    MbStr out = em_fresh_tmp(em, "_mb_rmo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Ok) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Ok(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Err(");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Err._0)); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_COPIED || e->rt_method == MB_RT_RES_OK) {
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr t = em_fresh_tmp(em, "_mb_oc");
                    MbStr out = em_fresh_tmp(em, "_mb_or");
                    bool is_cp = (e->rt_method == MB_RT_OPT_COPIED);
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, is_cp ? "__TAG_Some) { " : "__TAG_Ok) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, is_cp ? "__make_Some(*" : "__make_Some(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, is_cp ? ".data.Some._0); } else { " : ".data.Ok._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_OR_ELSE) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_oe");
                    MbStr out = em_fresh_tmp(em, "_mb_oeo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, "; } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, ")); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_MAP_OR) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr dval = emit_expr(em, e->args[0]);
                    MbStr fval = emit_expr(em, e->args[1]);
                    MbStr t = em_fresh_tmp(em, "_mb_mo");
                    MbStr out = em_fresh_tmp(em, "_mb_moo");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dval);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_MAP_OR_ELSE) {
                    const MbItem *dfn = em->prog->fns[e->resolved_alt_fn_idx];
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr dval = emit_expr(em, e->args[0]);
                    MbStr fval = emit_expr(em, e->args[1]);
                    MbStr t = em_fresh_tmp(em, "_mb_moe");
                    MbStr out = em_fresh_tmp(em, "_mb_moer");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, dfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, dval);
                    mb_strbuf_push_cstr(em->out, ")); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_IS_SOME_AND || e->rt_method == MB_RT_OPT_IS_NONE_OR || e->rt_method == MB_RT_OPT_MAP) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr fval = (e->resolved_closure_call_id >= 0) ? emit_expr(em, e->args[0]) : mb_str_empty();
                    MbStr t = em_fresh_tmp(em, "_mb_om");
                    MbStr out = em_fresh_tmp(em, "_mb_omr");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->rt_method == MB_RT_OPT_MAP) {
                        const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                        mb_strbuf_push_str(em->out, dst_en->name);
                        mb_strbuf_push_cstr(em->out, "__make_Some(");
                        push_fn_c_name(em->out, cfn);
                        if (e->resolved_closure_call_id >= 0) {
                            mb_strbuf_push_cstr(em->out, "(&(");
                            mb_strbuf_push_str(em->out, fval);
                            mb_strbuf_push_cstr(em->out, "), ");
                        } else {
                            mb_strbuf_push_char(em->out, '(');
                        }
                        mb_strbuf_push_str(em->out, t);
                        mb_strbuf_push_cstr(em->out, ".data.Some._0)); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, dst_en->name);
                        mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                    } else {
                        push_fn_c_name(em->out, cfn);
                        if (e->resolved_closure_call_id >= 0) {
                            mb_strbuf_push_cstr(em->out, "(&(");
                            mb_strbuf_push_str(em->out, fval);
                            mb_strbuf_push_cstr(em->out, "), ");
                        } else {
                            mb_strbuf_push_char(em->out, '(');
                        }
                        mb_strbuf_push_str(em->out, t);
                        mb_strbuf_push_cstr(em->out, ".data.Some._0); } else { ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, (e->rt_method == MB_RT_OPT_IS_NONE_OR) ? " = true; }\n" : " = false; }\n");
                    }
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_ZIP) {
                    const MbItem *other_en = em->prog->enums[e->args[0]->resolved_ty->resolved_sym_idx];
                    const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr other_v = emit_expr(em, e->args[0]);
                    MbStr a = em_fresh_tmp(em, "_mb_za");
                    MbStr b = em_fresh_tmp(em, "_mb_zb");
                    MbStr out = em_fresh_tmp(em, "_mb_zr");
                    em_indent(em);
                    push_c_decl(em->out, base_o, a);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, b);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, other_v);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some && ");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, other_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, tup_st->name);
                    mb_strbuf_push_cstr(em->out, " _pr; _pr._0 = ");
                    mb_strbuf_push_str(em->out, a);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0; _pr._1 = ");
                    mb_strbuf_push_str(em->out, b);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(_pr); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_AND_THEN) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_at");
                    MbStr out = em_fresh_tmp(em, "_mb_atr");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_None(); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_FILTER) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_of");
                    MbStr out = em_fresh_tmp(em, "_mb_ofr");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_None();\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some && ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&(");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, "), &(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0))) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, "; }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_OPT_OK_OR) {
                    const MbItem *dst_en = em->prog->enums[e->resolved_enum_idx];
                    MbStr ev = emit_expr(em, e->args[0]);
                    MbStr t = em_fresh_tmp(em, "_mb_oo");
                    MbStr out = em_fresh_tmp(em, "_mb_oor");
                    em_indent(em);
                    push_c_decl(em->out, base_o, t);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, ov);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".tag == (uint32_t)");
                    mb_strbuf_push_str(em->out, src_en->name);
                    mb_strbuf_push_cstr(em->out, "__TAG_Some) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Ok(");
                    mb_strbuf_push_str(em->out, t);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0); } else { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, dst_en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Err(");
                    mb_strbuf_push_str(em->out, ev);
                    mb_strbuf_push_cstr(em->out, "); }\n");
                    return out;
                }
            }

            /* Core struct methods: Layout / Duration / Formatter / Cell / NonNull / MaybeUninit / Atomic / ThreadLocal / Simd */
            if ((e->rt_method >= MB_RT_FMT_WRITE_STR && e->rt_method <= MB_RT_TL_WITH) ||
                e->rt_method == MB_RT_FMT_ARGS_AS_STR || e->rt_method == MB_RT_FMT_ARGS_ESTIMATED_CAPACITY ||
                e->rt_method == MB_RT_SIMD_TO_ARRAY || e->rt_method == MB_RT_SIMD_AS_ARRAY ||
                e->rt_method == MB_RT_SIMD_TO_NE_BYTES || e->rt_method == MB_RT_SIMD_ROTATE_LEFT ||
                e->rt_method == MB_RT_SIMD_ROTATE_RIGHT || e->rt_method == MB_RT_SIMD_INTERLEAVE ||
                e->rt_method == MB_RT_SIMD_SWIZZLE_DYN || e->rt_method == MB_RT_SIMD_EQ ||
                e->rt_method == MB_RT_SIMD_NE || e->rt_method == MB_RT_SIMD_TO_BITMASK ||
                e->rt_method == MB_RT_SIMD_CAST || e->rt_method == MB_RT_SIMD_REDUCE_SUM ||
                e->rt_method == MB_RT_NONNULL_AS_REF ||
                e->rt_method == MB_RT_NONNULL_CAST || e->rt_method == MB_RT_NONNULL_ADD ||
                e->rt_method == MB_RT_NONNULL_SUB || e->rt_method == MB_RT_NONNULL_OFFSET ||
                e->rt_method == MB_RT_NONNULL_BYTE_ADD || e->rt_method == MB_RT_NONNULL_BYTE_SUB ||
                e->rt_method == MB_RT_ONCELOCK_GET || e->rt_method == MB_RT_ONCELOCK_SET ||
                e->rt_method == MB_RT_ONCELOCK_GET_OR_INIT ||
                e->rt_method == MB_RT_DUR_SAT_SUB ||
                e->rt_method == MB_RT_ORD_THEN_WITH ||
                e->rt_method == MB_RT_FMT_DEBUG_BUILDER ||
                e->rt_method == MB_RT_FMT_DEBUG_FINISH) {
                const MbType *base_t = (e->lhs->resolved_ty->kind == MB_TY_REF) ? e->lhs->resolved_ty->inner : e->lhs->resolved_ty;
                const char *acc = e->receiver_is_ptr ? ")->" : ").";
                if (e->rt_method == MB_RT_DUR_SAT_SUB) {
                    MbStr vv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                    MbStr av = emit_expr(em, e->args[0]);
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "MbDuration__saturating_sub(");
                    mb_strbuf_push_str(&sb, vv);
                    mb_strbuf_push_cstr(&sb, ", ");
                    mb_strbuf_push_str(&sb, av);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_ORD_THEN_WITH) {
                    MbStr vv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                    MbStr fval = emit_expr(em, e->args[0]);
                    MbStr out = em_fresh_tmp(em, "_mb_otw");
                    MbStr ftmp = em_fresh_tmp(em, "_mb_otwf");
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbOrdering ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, ftmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, fval);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " == MB_ORD_EQUAL) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, cfn);
                    mb_strbuf_push_cstr(em->out, "(&");
                    mb_strbuf_push_str(em->out, ftmp);
                    mb_strbuf_push_cstr(em->out, "); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_LAYOUT_SIZE || e->rt_method == MB_RT_LAYOUT_ALIGN ||
                    e->rt_method == MB_RT_LAYOUT_PAD || e->rt_method == MB_RT_DUR_AS_NANOS) {
                    const char *fn = (e->rt_method == MB_RT_LAYOUT_SIZE) ? "MbLayout__size" :
                                     (e->rt_method == MB_RT_LAYOUT_ALIGN) ? "MbLayout__align" :
                                     (e->rt_method == MB_RT_LAYOUT_PAD) ? "MbLayout__pad_to_align" : "MbDuration__as_nanos";
                    MbStr vv = e->receiver_is_ptr ? pat_deref_if_ref(em, recv, e->lhs->resolved_ty) : recv;
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, fn);
                    mb_strbuf_push_char(&sb, '(');
                    mb_strbuf_push_str(&sb, vv);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_FMT_DEBUG_BUILDER) {
                    size_t ai;
                    for (ai = 0u; ai < e->arg_count; ai += 1u) {
                        MbStr av = emit_expr(em, e->args[ai]);
                        if (av.len > 0u) {
                            em_indent(em);
                            mb_strbuf_push_cstr(em->out, "(void)(");
                            mb_strbuf_push_str(em->out, av);
                            mb_strbuf_push_cstr(em->out, ");\n");
                        }
                    }
                    return recv;
                }
                if (e->rt_method == MB_RT_FMT_DEBUG_FINISH) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    size_t ai;
                    for (ai = 0u; ai < e->arg_count; ai += 1u) {
                        MbStr av = emit_expr(em, e->args[ai]);
                        if (av.len > 0u) {
                            em_indent(em);
                            mb_strbuf_push_cstr(em->out, "(void)(");
                            mb_strbuf_push_str(em->out, av);
                            mb_strbuf_push_cstr(em->out, ");\n");
                        }
                    }
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_str(&sb, en->name);
                    mb_strbuf_push_cstr(&sb, "__make_Ok((uint8_t)0u)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_FMT_WRITE_STR) {
                    MbStr sv = emit_expr(em, e->args[0]);
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    bool is_dyn_w = (e->lhs->resolved_ty != NULL &&
                                     (e->lhs->resolved_ty->kind == MB_TY_DYN_TRAIT ||
                                      (e->lhs->resolved_ty->kind == MB_TY_REF &&
                                       e->lhs->resolved_ty->inner != NULL &&
                                       e->lhs->resolved_ty->inner->kind == MB_TY_DYN_TRAIT)));
                    em_indent(em);
                    if (is_dyn_w) {
                        mb_strbuf_push_cstr(em->out, "(void)(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, "); (void)(");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ");\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, "(void)mb_fmt_write_cstr(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, ", (");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ").ptr, (");
                        mb_strbuf_push_str(em->out, sv);
                        mb_strbuf_push_cstr(em->out, ").len);\n");
                    }
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_str(&sb, en->name);
                    mb_strbuf_push_cstr(&sb, "__make_Ok((uint8_t)0u)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_UNSAFE_CELL_GET) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(&(((");
                    push_c_type(&sb, base_t);
                    mb_strbuf_push_cstr(&sb, " *)(uintptr_t)(");
                    mb_strbuf_push_cstr(&sb, e->receiver_is_ptr ? "" : "&");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, "))->value))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_CELL_GET || e->rt_method == MB_RT_MAYBEUNINIT_ASSUME_INIT) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, acc);
                    mb_strbuf_push_cstr(&sb, "value)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_CELL_SET) {
                    MbStr vv = emit_expr(em, e->args[0]);
                    em_indent(em);
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_cstr(em->out, "(((");
                        push_c_type(em->out, base_t);
                        mb_strbuf_push_cstr(em->out, " *)(uintptr_t)(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, "))->value) = ");
                    } else {
                        mb_strbuf_push_char(em->out, '(');
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, ").value = ");
                    }
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
                if (e->rt_method == MB_RT_CELL_REPLACE) {
                    MbStr vv = emit_expr(em, e->args[0]);
                    MbStr old = em_fresh_tmp(em, "_mb_cr");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, old);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, acc);
                    mb_strbuf_push_cstr(em->out, "value;\n");
                    em_indent(em);
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_cstr(em->out, "(((");
                        push_c_type(em->out, base_t);
                        mb_strbuf_push_cstr(em->out, " *)(uintptr_t)(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, "))->value) = ");
                    } else {
                        mb_strbuf_push_char(em->out, '(');
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, ").value = ");
                    }
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return old;
                }
                if (e->rt_method == MB_RT_NONNULL_AS_PTR || e->rt_method == MB_RT_NONNULL_AS_REF) {
                    const MbType *rt = e->resolved_ty;
                    bool rt_is_slice = (rt != NULL &&
                                        (rt->kind == MB_TY_SLICE ||
                                         ((rt->kind == MB_TY_REF || rt->kind == MB_TY_RAW_PTR) &&
                                          rt->inner != NULL && rt->inner->kind == MB_TY_SLICE)));
                    if (rt_is_slice) {
                        MbStr out = em_fresh_tmp(em, "_mb_nnsr");
                        em_indent(em);
                        push_c_decl(em->out, rt, out);
                        mb_strbuf_push_cstr(em->out, "; ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, ".ptr = ((");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, acc);
                        mb_strbuf_push_cstr(em->out, "ptr).ptr; ");
                        mb_strbuf_push_str(em->out, out);
                        mb_strbuf_push_cstr(em->out, ".len = ((");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, acc);
                        mb_strbuf_push_cstr(em->out, "ptr).len;\n");
                        return out;
                    }
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((");
                    push_c_type(&sb, e->resolved_ty);
                    mb_strbuf_push_cstr(&sb, ")((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, acc);
                    mb_strbuf_push_cstr(&sb, "ptr))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_NONNULL_CAST) {
                    const MbItem *dst_st = em->prog->structs[e->resolved_struct_idx];
                    const MbItem *src_st = (base_t != NULL && base_t->kind == MB_TY_NAMED &&
                                            !base_t->is_enum_ty && base_t->resolved_sym_idx >= 0)
                                               ? em->prog->structs[base_t->resolved_sym_idx]
                                               : NULL;
                    bool src_is_slice = (src_st != NULL && src_st->field_count >= 1u &&
                                         src_st->fields[0].ty != NULL &&
                                         src_st->fields[0].ty->kind == MB_TY_RAW_PTR &&
                                         src_st->fields[0].ty->inner != NULL &&
                                         src_st->fields[0].ty->inner->kind == MB_TY_SLICE);
                    MbStr out = em_fresh_tmp(em, "_mb_nnc");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, dst_st->name);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = { (");
                    push_c_type(em->out, dst_st->fields[0].ty);
                    mb_strbuf_push_cstr(em->out, ")(uintptr_t)((");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, acc);
                    mb_strbuf_push_cstr(em->out, src_is_slice ? "ptr.ptr) };\n" : "ptr) };\n");
                    return out;
                }
                if (e->rt_method == MB_RT_NONNULL_ADD || e->rt_method == MB_RT_NONNULL_SUB ||
                    e->rt_method == MB_RT_NONNULL_OFFSET || e->rt_method == MB_RT_NONNULL_BYTE_ADD ||
                    e->rt_method == MB_RT_NONNULL_BYTE_SUB) {
                    const MbItem *dst_st = em->prog->structs[e->resolved_struct_idx];
                    MbStr av = emit_expr(em, e->args[0]);
                    MbStr out = em_fresh_tmp(em, "_mb_nnp");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, dst_st->name);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, out);
                    if (e->rt_method == MB_RT_NONNULL_BYTE_ADD || e->rt_method == MB_RT_NONNULL_BYTE_SUB) {
                        mb_strbuf_push_cstr(em->out, " = { (");
                        push_c_type(em->out, dst_st->fields[0].ty);
                        mb_strbuf_push_cstr(em->out, ")((uint8_t *)((");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, acc);
                        mb_strbuf_push_cstr(em->out,
                            e->rt_method == MB_RT_NONNULL_BYTE_ADD ? "ptr) + (" : "ptr) - (");
                        mb_strbuf_push_str(em->out, av);
                        mb_strbuf_push_cstr(em->out, ")) };\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, " = { ((");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, acc);
                        mb_strbuf_push_cstr(em->out,
                            e->rt_method == MB_RT_NONNULL_SUB ? "ptr) - (" : "ptr) + (");
                        mb_strbuf_push_str(em->out, av);
                        mb_strbuf_push_cstr(em->out, ") };\n");
                    }
                    return out;
                }
                if (e->rt_method == MB_RT_ONCELOCK_GET) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    MbStr out = em_fresh_tmp(em, "_mb_olg");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, " = ((");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, acc);
                    mb_strbuf_push_cstr(em->out, "init) ? ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Some(&((");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, acc);
                    mb_strbuf_push_cstr(em->out, "value)) : ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_None();\n");
                    return out;
                }
                if (e->rt_method == MB_RT_ONCELOCK_SET) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    const MbItem *ost = em->prog->structs[base_t->resolved_sym_idx];
                    MbStr vv = emit_expr(em, e->args[0]);
                    MbStr lp = em_fresh_tmp(em, "_mb_olp");
                    MbStr out = em_fresh_tmp(em, "_mb_ols");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, ost->name);
                    mb_strbuf_push_cstr(em->out, " *");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, ost->name);
                    mb_strbuf_push_cstr(em->out, " *)(uintptr_t)(");
                    if (!e->receiver_is_ptr) { mb_strbuf_push_char(em->out, '&'); }
                    mb_strbuf_push_cstr(em->out, "(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->init) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Err(");
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, "); } else { ");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->value = ");
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->init = true; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, en->name);
                    mb_strbuf_push_cstr(em->out, "__make_Ok((uint8_t)0u); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_ONCELOCK_GET_OR_INIT) {
                    const MbItem *ost = em->prog->structs[base_t->resolved_sym_idx];
                    MbStr fv = emit_expr(em, e->args[0]);
                    MbStr lp = em_fresh_tmp(em, "_mb_olp");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, ost->name);
                    mb_strbuf_push_cstr(em->out, " *");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, " = (");
                    mb_strbuf_push_str(em->out, ost->name);
                    mb_strbuf_push_cstr(em->out, " *)(uintptr_t)(");
                    if (!e->receiver_is_ptr) { mb_strbuf_push_char(em->out, '&'); }
                    mb_strbuf_push_cstr(em->out, "(");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (!");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->init) { ");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->value = ");
                    if (e->resolved_fn_idx >= 0) {
                        push_fn_c_name(em->out, em->prog->fns[e->resolved_fn_idx]);
                        mb_strbuf_push_cstr(em->out, "(&(");
                        mb_strbuf_push_str(em->out, fv);
                        mb_strbuf_push_cstr(em->out, "))");
                    } else {
                        mb_strbuf_push_str(em->out, fv);
                        mb_strbuf_push_cstr(em->out, "()");
                    }
                    mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, lp);
                    mb_strbuf_push_cstr(em->out, "->init = true; }\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(&(");
                    mb_strbuf_push_str(&sb, lp);
                    mb_strbuf_push_cstr(&sb, "->value))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_SIMD_CAST) {
                    const MbItem *dst_st = em->prog->structs[e->resolved_struct_idx];
                    MbStr src = em_fresh_tmp(em, "_mb_scs");
                    MbStr out = em_fresh_tmp(em, "_mb_scd");
                    uint64_t lanes = e->resolved_array_len;
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, src);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t _mb_sk = 0u; _mb_sk < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; _mb_sk += 1u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes[_mb_sk] = (");
                    push_c_val_type(em->out, dst_st->fields[0].ty->inner);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, src);
                    mb_strbuf_push_cstr(em->out, ".lanes[_mb_sk]); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_SIMD_REDUCE_SUM) {
                    MbStr src = em_fresh_tmp(em, "_mb_srs");
                    MbStr out = em_fresh_tmp(em, "_mb_srd");
                    uint64_t lanes = e->resolved_array_len;
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, src);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, " = 0;\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t _mb_sk = 0u; _mb_sk < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; _mb_sk += 1u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = (");
                    push_c_val_type(em->out, e->resolved_ty);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " + ");
                    mb_strbuf_push_str(em->out, src);
                    mb_strbuf_push_cstr(em->out, ".lanes[_mb_sk]); }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_SIMD_TO_BITMASK) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "MbSimdMask__to_bitmask(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_SIMD_EQ || e->rt_method == MB_RT_SIMD_NE) {
                    MbStr av = em_fresh_tmp(em, "_mb_sca");
                    MbStr bv = em_fresh_tmp(em, "_mb_scb");
                    MbStr out = em_fresh_tmp(em, "_mb_scm");
                    MbStr rhs = emit_expr(em, e->args[0]);
                    uint64_t lanes = e->resolved_array_len;
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, av);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->args[0]->resolved_ty, bv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rhs);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbSimdMask ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, " = { UINT64_C(0) };\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t _mb_sk = 0u; _mb_sk < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; _mb_sk += 1u) { if (");
                    mb_strbuf_push_str(em->out, av);
                    mb_strbuf_push_cstr(em->out, ".lanes[_mb_sk] ");
                    mb_strbuf_push_cstr(em->out, (e->rt_method == MB_RT_SIMD_EQ) ? "==" : "!=");
                    mb_strbuf_push_cstr(em->out, " ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ".lanes[_mb_sk]) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".bits |= (UINT64_C(1) << _mb_sk); } }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_SIMD_SWIZZLE_DYN) {
                    MbStr iv = emit_expr(em, e->args[0]);
                    MbStr sv = em_fresh_tmp(em, "_mb_sws");
                    MbStr ix = em_fresh_tmp(em, "_mb_swi");
                    MbStr out = em_fresh_tmp(em, "_mb_swo");
                    MbStr k = em_fresh_tmp(em, "_mb_swk");
                    em_indent(em);
                    push_c_decl(em->out, base_t, sv);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? "*(" : "");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ");\n" : ";\n");
                    em_indent(em);
                    push_c_decl(em->out, base_t, ix);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, iv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, base_t, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, k);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, k);
                    mb_strbuf_push_cstr(em->out, " < ((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, ")); ");
                    mb_strbuf_push_str(em->out, k);
                    mb_strbuf_push_cstr(em->out, " += 1u) { size_t _idx = (size_t)");
                    mb_strbuf_push_str(em->out, ix);
                    mb_strbuf_push_cstr(em->out, ".lanes[");
                    mb_strbuf_push_str(em->out, k);
                    mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes[");
                    mb_strbuf_push_str(em->out, k);
                    mb_strbuf_push_cstr(em->out, "] = (_idx < ((size_t)UINT64_C(");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "))) ? ");
                    mb_strbuf_push_str(em->out, sv);
                    mb_strbuf_push_cstr(em->out, ".lanes[_idx] : 0; }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_MAYBEUNINIT_WRITE) {
                    MbStr vv = emit_expr(em, e->args[0]);
                    em_indent(em);
                    mb_strbuf_push_char(em->out, '(');
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, acc);
                    mb_strbuf_push_cstr(em->out, "value = ");
                    mb_strbuf_push_str(em->out, vv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(&((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, acc);
                    mb_strbuf_push_cstr(&sb, "value))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_MAYBEUNINIT_AS_PTR || e->rt_method == MB_RT_MAYBEUNINIT_AS_MUT_PTR) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(&((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, acc);
                    mb_strbuf_push_cstr(&sb, "value))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_STRING_AS_STR) {
                    MbStr tmp = em_fresh_tmp(em, "_mb_ss");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = { (");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->ptr, (" : ").ptr, (");
                    mb_strbuf_push_str(em->out, recv);
                    mb_strbuf_push_cstr(em->out, e->receiver_is_ptr ? ")->len };\n" : ").len };\n");
                    return tmp;
                }
                if (e->rt_method == MB_RT_FMT_ARGS_AS_STR) {
                    const MbItem *en = em->prog->enums[e->resolved_enum_idx];
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((void)(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, "), ");
                    mb_strbuf_push_str(&sb, en->name);
                    mb_strbuf_push_cstr(&sb, "__make_None())");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_FMT_ARGS_ESTIMATED_CAPACITY) {
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "((void)(");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, "), (size_t)0u)");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_SIMD_TO_ARRAY) {
                    MbStr stmp = em_fresh_tmp(em, "_mb_sta");
                    em_indent(em);
                    push_c_decl(em->out, base_t, stmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_str(&sb, stmp);
                    mb_strbuf_push_cstr(&sb, ".lanes");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_SIMD_AS_ARRAY) {
                    MbStr stmp = em_fresh_tmp(em, "_mb_saa");
                    em_indent(em);
                    push_c_decl(em->out, base_t, stmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "(&(");
                    mb_strbuf_push_str(&sb, stmp);
                    mb_strbuf_push_cstr(&sb, ".lanes))");
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    return res;
                }
                if (e->rt_method == MB_RT_SIMD_TO_NE_BYTES) {
                    MbStr stmp = em_fresh_tmp(em, "_mb_stb");
                    MbStr out = em_fresh_tmp(em, "_mb_stbo");
                    em_indent(em);
                    push_c_decl(em->out, base_t, stmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, e->resolved_ty, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes, ");
                    mb_strbuf_push_str(em->out, stmp);
                    mb_strbuf_push_cstr(em->out, ".lanes, sizeof(");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes));\n");
                    return out;
                }
                if (e->rt_method == MB_RT_SIMD_INTERLEAVE) {
                    const MbItem *tup_st = em->prog->structs[e->resolved_struct_idx];
                    size_t lanes = e->resolved_array_len;
                    size_t half = lanes / 2u;
                    MbStr at = em_fresh_tmp(em, "_mb_sia");
                    MbStr bt = em_fresh_tmp(em, "_mb_sib");
                    MbStr bv = emit_expr(em, e->args[0]);
                    MbStr out = em_fresh_tmp(em, "_mb_sio");
                    MbStr si = em_fresh_tmp(em, "_mb_sik");
                    em_indent(em);
                    push_c_decl(em->out, base_t, at);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, base_t, bt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tup_st->name);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_u64(em->out, half);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, out); mb_strbuf_push_cstr(em->out, "._0.lanes[2u * "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "] = "); mb_strbuf_push_str(em->out, at); mb_strbuf_push_cstr(em->out, ".lanes["); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, out); mb_strbuf_push_cstr(em->out, "._0.lanes[2u * "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, " + 1u] = "); mb_strbuf_push_str(em->out, bt); mb_strbuf_push_cstr(em->out, ".lanes["); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, out); mb_strbuf_push_cstr(em->out, "._1.lanes[2u * "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "] = "); mb_strbuf_push_str(em->out, at); mb_strbuf_push_cstr(em->out, ".lanes["); mb_strbuf_push_u64(em->out, half); mb_strbuf_push_cstr(em->out, "u + "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, out); mb_strbuf_push_cstr(em->out, "._1.lanes[2u * "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, " + 1u] = "); mb_strbuf_push_str(em->out, bt); mb_strbuf_push_cstr(em->out, ".lanes["); mb_strbuf_push_u64(em->out, half); mb_strbuf_push_cstr(em->out, "u + "); mb_strbuf_push_str(em->out, si); mb_strbuf_push_cstr(em->out, "]; }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_SIMD_ROTATE_LEFT || e->rt_method == MB_RT_SIMD_ROTATE_RIGHT) {
                    const MbItem *sst = em->prog->structs[base_t->resolved_sym_idx];
                    size_t lanes = sst->fields[0].ty->array_len;
                    size_t k = (lanes > 0u) ? (e->resolved_array_len % lanes) : 0u;
                    size_t eff_left = (e->rt_method == MB_RT_SIMD_ROTATE_LEFT) ? k : ((lanes - k) % lanes);
                    MbStr stmp = em_fresh_tmp(em, "_mb_srl");
                    MbStr out = em_fresh_tmp(em, "_mb_srlo");
                    MbStr si = em_fresh_tmp(em, "_mb_sri");
                    em_indent(em);
                    push_c_decl(em->out, base_t, stmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    if (e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "*("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    push_c_decl(em->out, base_t, out);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (size_t ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " = 0u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u; ");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " += 1u) { ");
                    mb_strbuf_push_str(em->out, out);
                    mb_strbuf_push_cstr(em->out, ".lanes[");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, "] = ");
                    mb_strbuf_push_str(em->out, stmp);
                    mb_strbuf_push_cstr(em->out, ".lanes[(");
                    mb_strbuf_push_str(em->out, si);
                    mb_strbuf_push_cstr(em->out, " + ");
                    mb_strbuf_push_u64(em->out, eff_left);
                    mb_strbuf_push_cstr(em->out, "u) % ");
                    mb_strbuf_push_u64(em->out, lanes);
                    mb_strbuf_push_cstr(em->out, "u]; }\n");
                    return out;
                }
                if (e->rt_method == MB_RT_ATOMIC_LOAD || e->rt_method == MB_RT_ATOMIC_STORE ||
                    e->rt_method == MB_RT_ATOMIC_FETCH_ADD || e->rt_method == MB_RT_ATOMIC_FETCH_SUB ||
                    e->rt_method == MB_RT_ATOMIC_SWAP || e->rt_method == MB_RT_ATOMIC_FETCH_AND ||
                    e->rt_method == MB_RT_ATOMIC_FETCH_OR || e->rt_method == MB_RT_ATOMIC_FETCH_XOR) {
                    bool is_ext = (e->rt_method == MB_RT_ATOMIC_FETCH_AND ||
                                   e->rt_method == MB_RT_ATOMIC_FETCH_OR ||
                                   e->rt_method == MB_RT_ATOMIC_FETCH_XOR);
                    const char *sfx = (e->rt_method == MB_RT_ATOMIC_LOAD) ? "__load" :
                                      (e->rt_method == MB_RT_ATOMIC_STORE) ? "__store" :
                                      (e->rt_method == MB_RT_ATOMIC_FETCH_ADD) ? "__fetch_add" :
                                      (e->rt_method == MB_RT_ATOMIC_FETCH_SUB) ? "__fetch_sub" :
                                      (e->rt_method == MB_RT_ATOMIC_SWAP) ? "__swap" :
                                      (e->rt_method == MB_RT_ATOMIC_FETCH_AND) ? "__fetch_and" :
                                      (e->rt_method == MB_RT_ATOMIC_FETCH_OR) ? "__fetch_or" : "__fetch_xor";
                    MbStr a0 = (e->rt_method != MB_RT_ATOMIC_LOAD) ? emit_expr(em, e->args[0]) : mb_str_empty();
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_str(&sb, base_t->name);
                    mb_strbuf_push_cstr(&sb, sfx);
                    mb_strbuf_push_char(&sb, '(');
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_cstr(&sb, "(");
                        mb_strbuf_push_str(&sb, base_t->name);
                        mb_strbuf_push_cstr(&sb, " *)(uintptr_t)(");
                        mb_strbuf_push_str(&sb, recv);
                        mb_strbuf_push_char(&sb, ')');
                    } else {
                        mb_strbuf_push_cstr(&sb, "&(");
                        mb_strbuf_push_str(&sb, recv);
                        mb_strbuf_push_char(&sb, ')');
                    }
                    if (e->rt_method != MB_RT_ATOMIC_LOAD) {
                        mb_strbuf_push_cstr(&sb, ", ");
                        mb_strbuf_push_str(&sb, a0);
                    }
                    if (is_ext) {
                        mb_strbuf_push_cstr(&sb, ", MB_ORD_SEQCST");
                    }
                    mb_strbuf_push_char(&sb, ')');
                    res = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    if (e->rt_method == MB_RT_ATOMIC_STORE) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, res);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        return mb_str_empty();
                    }
                    return res;
                }
                if (e->rt_method == MB_RT_ATOMIC_CAS || e->rt_method == MB_RT_ATOMIC_CAS_WEAK) {
                    const char *sfx = (e->rt_method == MB_RT_ATOMIC_CAS)
                                          ? "__compare_exchange" : "__compare_exchange_weak";
                    MbStr a0 = emit_expr(em, e->args[0]);
                    MbStr a1 = emit_expr(em, e->args[1]);
                    MbStr tmp_cas = em_fresh_tmp(em, "cas");
                    MbStr tmp_res = em_fresh_tmp(em, "casr");
                    const char *cas_ty = mb_str_eq_cstr(base_t->name, "MbAtomicU8") ? "MbAtomicCasU8" :
                                         mb_str_eq_cstr(base_t->name, "MbAtomicU32") ? "MbAtomicCasU32" :
                                         mb_str_eq_cstr(base_t->name, "MbAtomicU64") ? "MbAtomicCasU64" :
                                         mb_str_eq_cstr(base_t->name, "MbAtomicUsize") ? "MbAtomicCasUsize" : "MbAtomicCasBool";
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, cas_ty);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, tmp_cas);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, base_t->name);
                    mb_strbuf_push_cstr(em->out, sfx);
                    mb_strbuf_push_char(em->out, '(');
                    if (e->receiver_is_ptr) {
                        mb_strbuf_push_cstr(em->out, "(");
                        mb_strbuf_push_str(em->out, base_t->name);
                        mb_strbuf_push_cstr(em->out, " *)(uintptr_t)(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_char(em->out, ')');
                    } else {
                        mb_strbuf_push_cstr(em->out, "&(");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_char(em->out, ')');
                    }
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, a0);
                    mb_strbuf_push_cstr(em->out, ", ");
                    mb_strbuf_push_str(em->out, a1);
                    mb_strbuf_push_cstr(em->out, ", MB_ORD_SEQCST, MB_ORD_SEQCST);\n");
                    em_indent(em);
                    push_c_type(em->out, e->resolved_ty);
                    mb_strbuf_push_char(em->out, ' ');
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, "; memset(&");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, "));\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, tmp_cas);
                    mb_strbuf_push_cstr(em->out, ".ok) { ");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, ".tag = 0u; ");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, ".data.Ok._0 = ");
                    mb_strbuf_push_str(em->out, tmp_cas);
                    mb_strbuf_push_cstr(em->out, ".value; } else { ");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, ".tag = 1u; ");
                    mb_strbuf_push_str(em->out, tmp_res);
                    mb_strbuf_push_cstr(em->out, ".data.Err._0 = ");
                    mb_strbuf_push_str(em->out, tmp_cas);
                    mb_strbuf_push_cstr(em->out, ".value; }\n");
                    return tmp_res;
                }
                if (e->rt_method == MB_RT_TL_WITH) {
                    const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
                    MbStr fval = emit_expr(em, e->args[0]);
                    mb_strbuf_init(&sb);
                    push_fn_c_name(&sb, cfn);
                    mb_strbuf_push_cstr(&sb, "(&(");
                    mb_strbuf_push_str(&sb, fval);
                    mb_strbuf_push_cstr(&sb, "), &((");
                    mb_strbuf_push_str(&sb, recv);
                    mb_strbuf_push_cstr(&sb, acc);
                    mb_strbuf_push_cstr(&sb, "value))");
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
                bool is_sret = (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_ARRAY);
                MbStr sret_tmp = mb_str_empty();
                MbStr *arg_strs = NULL;
                if (e->arg_count > 0u) {
                    arg_strs = (MbStr *)mb_arena_alloc_array(em->arena, e->arg_count, sizeof(MbStr), 8u);
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        arg_strs[i] = emit_expr(em, e->args[i]);
                        if (arg_strs[i].len == 0u) { arg_strs[i] = mb_str_from_cstr("((uint8_t)0u)"); }
                        arg_strs[i] = emit_coerce(em, arg_strs[i], e->args[i]->resolved_ty, fn->params[i].ty);
                    }
                }
                if (is_sret) {
                    sret_tmp = em_fresh_tmp(em, "_mb_aret");
                    em_indent(em);
                    push_c_decl(em->out, fn->ret_ty, sret_tmp);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                mb_strbuf_init(&sb);
                push_fn_c_name(&sb, fn);
                mb_strbuf_push_char(&sb, '(');
                if (is_sret) {
                    mb_strbuf_push_cstr(&sb, "&(");
                    mb_strbuf_push_str(&sb, sret_tmp);
                    mb_strbuf_push_cstr(&sb, "), ");
                }
                if (e->auto_deref_fn_idx_plus1 > 0u) {
                    const MbItem *dfn = em->prog->fns[e->auto_deref_fn_idx_plus1 - 1u];
                    MbStr dtmp = em_fresh_tmp(em, "_mb_drf");
                    if (e->lhs->kind != MB_EXPR_IDENT && e->lhs->kind != MB_EXPR_FIELD &&
                        e->lhs->kind != MB_EXPR_INDEX && e->lhs->kind != MB_EXPR_TUPLE_INDEX) {
                        MbStr rtmp = em_fresh_tmp(em, "_mb_drc");
                        em_indent(em);
                        push_c_decl(em->out, e->lhs->resolved_ty, rtmp);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, recv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                        recv = rtmp;
                    }
                    em_indent(em);
                    push_c_decl(em->out, dfn->ret_ty, dtmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    push_fn_c_name(em->out, dfn);
                    mb_strbuf_push_cstr(em->out, "(");
                    if (!e->receiver_is_ptr) { mb_strbuf_push_cstr(em->out, "&("); }
                    mb_strbuf_push_str(em->out, recv);
                    if (!e->receiver_is_ptr) { mb_strbuf_push_char(em->out, ')'); }
                    mb_strbuf_push_cstr(em->out, ");\n");
                    recv = dtmp;
                    /* recv is now a pointer (&Target) from Deref::deref */
                    if (e->is_method_self_ref) {
                        mb_strbuf_push_str(&sb, recv);
                    } else {
                        mb_strbuf_push_cstr(&sb, "(*(");
                        mb_strbuf_push_str(&sb, recv);
                        mb_strbuf_push_cstr(&sb, "))");
                    }
                } else if (fn->impl_target_ty != NULL && fn->impl_target_ty->is_dst_struct) {
                    mb_strbuf_push_str(&sb, recv);
                } else if (e->is_method_self_ref) {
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
                    bool lhs_is_str_slice = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF &&
                                             e->lhs->resolved_ty->inner != NULL &&
                                             e->lhs->resolved_ty->inner->kind == MB_TY_PRIM &&
                                             e->lhs->resolved_ty->inner->prim == MB_PRIM_STR);
                    if (e->receiver_is_ptr && !lhs_is_str_slice) {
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
                if (is_sret) {
                    em_indent(em);
                    mb_strbuf_push_str(em->out, res);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return sret_tmp;
                }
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
            if (e->is_slice_range_index) {
                bool rhs_is_range_expr = (e->rhs->kind == MB_EXPR_RANGE);
                MbStr lo_v = mb_str_empty();
                MbStr hi_v = mb_str_empty();
                MbStr sl_tmp = em_fresh_tmp(em, "_mb_sli");
                MbStr lo_t = em_fresh_tmp(em, "_mb_slo");
                MbStr hi_t = em_fresh_tmp(em, "_mb_shi");
                MbStr out_s = em_fresh_tmp(em, "_mb_sub");
                bool sl_is_ptr_struct = (!e->is_array_index && e->lhs->resolved_ty != NULL &&
                                         e->lhs->resolved_ty->kind == MB_TY_REF &&
                                         e->lhs->resolved_ty->inner != NULL &&
                                         e->lhs->resolved_ty->inner->kind == MB_TY_NAMED);
                if (rhs_is_range_expr) {
                    lo_v = (e->rhs->lhs != NULL) ? emit_expr(em, e->rhs->lhs) : mb_str_from_cstr("((size_t)0u)");
                    hi_v = (e->rhs->rhs != NULL) ? emit_expr(em, e->rhs->rhs) : mb_str_empty();
                } else {
                    MbStr rv = emit_expr(em, e->rhs);
                    MbStr rt = em_fresh_tmp(em, "_mb_rng");
                    MbStrBuf lsb, hsb;
                    em_indent(em);
                    push_c_decl(em->out, e->rhs->resolved_ty, rt);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    mb_strbuf_init(&lsb);
                    mb_strbuf_push_str(&lsb, rt);
                    mb_strbuf_push_cstr(&lsb, ".start");
                    mb_strbuf_init(&hsb);
                    mb_strbuf_push_str(&hsb, rt);
                    mb_strbuf_push_cstr(&hsb, ".end");
                    if (e->rhs->resolved_ty != NULL && e->rhs->resolved_ty->kind == MB_TY_NAMED &&
                        !e->rhs->resolved_ty->is_enum_ty && e->rhs->resolved_ty->resolved_sym_idx >= 0) {
                        const MbItem *rst = em->prog->structs[e->rhs->resolved_ty->resolved_sym_idx];
                        if (rst->field_count >= 2u && rst->fields[0].ty != NULL &&
                            rst->fields[0].ty->kind == MB_TY_NAMED && !rst->fields[0].ty->is_enum_ty &&
                            rst->fields[0].ty->resolved_sym_idx >= 0) {
                            const MbItem *ist = em->prog->structs[rst->fields[0].ty->resolved_sym_idx];
                            if (ist->field_count == 1u) {
                                mb_strbuf_push_char(&lsb, '.');
                                mb_strbuf_push_str(&lsb, ist->fields[0].name);
                                mb_strbuf_push_char(&hsb, '.');
                                mb_strbuf_push_str(&hsb, ist->fields[0].name);
                            }
                        }
                    }
                    lo_v = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&lsb));
                    mb_strbuf_free(&lsb);
                    hi_v = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&hsb));
                    mb_strbuf_free(&hsb);
                }
                if (!e->is_array_index) {
                    em_indent(em);
                    push_c_decl(em->out, e->lhs->resolved_ty, sl_tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, base);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " = (size_t)(");
                mb_strbuf_push_str(em->out, lo_v);
                mb_strbuf_push_cstr(em->out, "), ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " = ");
                if (hi_v.len > 0u) {
                    mb_strbuf_push_cstr(em->out, "(size_t)(");
                    mb_strbuf_push_str(em->out, hi_v);
                    mb_strbuf_push_char(em->out, ')');
                    if (rhs_is_range_expr && e->rhs->range_inclusive) { mb_strbuf_push_cstr(em->out, " + 1u"); }
                } else if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u)");
                } else {
                    mb_strbuf_push_str(em->out, sl_tmp);
                    mb_strbuf_push_cstr(em->out, sl_is_ptr_struct ? "->len" : ".len");
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, " > ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " || ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " > ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u)");
                } else {
                    mb_strbuf_push_str(em->out, sl_tmp);
                    mb_strbuf_push_cstr(em->out, sl_is_ptr_struct ? "->len" : ".len");
                }
                mb_strbuf_push_cstr(em->out, ") { mb_bounds_fail(");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, ", ");
                if (e->is_array_index) {
                    mb_strbuf_push_cstr(em->out, "((size_t)");
                    mb_strbuf_push_u64(em->out, e->resolved_array_len);
                    mb_strbuf_push_cstr(em->out, "u)");
                } else {
                    mb_strbuf_push_str(em->out, sl_tmp);
                    mb_strbuf_push_cstr(em->out, sl_is_ptr_struct ? "->len" : ".len");
                }
                mb_strbuf_push_cstr(em->out, ", ");
                push_c_string_lit(em->out, mb_str_from_cstr(em->filename != NULL ? em->filename : "<input>"));
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_u64(em->out, (uint64_t)e->span.line);
                mb_strbuf_push_cstr(em->out, "u); }\n");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, out_s);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out_s);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                if (e->is_array_index) {
                    if (e->lhs->resolved_ty->kind == MB_TY_REF) {
                        mb_strbuf_push_cstr(em->out, "(*(");
                        mb_strbuf_push_str(em->out, base);
                        mb_strbuf_push_cstr(em->out, "))");
                    } else {
                        mb_strbuf_push_str(em->out, base);
                    }
                } else {
                    mb_strbuf_push_str(em->out, sl_tmp);
                    mb_strbuf_push_cstr(em->out, sl_is_ptr_struct ? "->ptr" : ".ptr");
                }
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, out_s);
                mb_strbuf_push_cstr(em->out, ".len = ");
                mb_strbuf_push_str(em->out, hi_t);
                mb_strbuf_push_cstr(em->out, " - ");
                mb_strbuf_push_str(em->out, lo_t);
                mb_strbuf_push_cstr(em->out, ";\n");
                return out_s;
            }
            {
                MbStr idx = emit_expr(em, e->rhs);
                mb_strbuf_init(&sb);
                if (e->is_array_index) {
                    bool is_ref_arr = (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF &&
                                       e->lhs->resolved_ty->inner != NULL && e->lhs->resolved_ty->inner->kind == MB_TY_ARRAY);
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? "((*(" : "((");
                    mb_strbuf_push_str(&sb, base);
                    mb_strbuf_push_cstr(&sb, is_ref_arr ? "))[mb_bounds_check((size_t)(" : ")[mb_bounds_check((size_t)(");
                    mb_strbuf_push_str(&sb, idx);
                    mb_strbuf_push_cstr(&sb, "), ((size_t)UINT64_C(");
                    mb_strbuf_push_u64(&sb, e->resolved_array_len);
                    mb_strbuf_push_cstr(&sb, ")), ");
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
                if (e->struct_base != NULL) {
                    MbStr bv = emit_expr(em, e->struct_base);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memset(&");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                }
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
                    if (fty != NULL && fty->kind == MB_TY_ARRAY) {
                        mb_strbuf_push_cstr(em->out, "memcpy(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_char(em->out, '.');
                        mb_strbuf_push_str(em->out, e->fields[i].name);
                        mb_strbuf_push_cstr(em->out, ", ");
                        mb_strbuf_push_str(em->out, fv);
                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_char(em->out, '.');
                        mb_strbuf_push_str(em->out, e->fields[i].name);
                        mb_strbuf_push_cstr(em->out, "));\n");
                    } else {
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_char(em->out, '.');
                        mb_strbuf_push_str(em->out, e->fields[i].name);
                        mb_strbuf_push_cstr(em->out, " = ");
                        if (mb_type_is_unit(fty) && fv.len == 0u) {
                            mb_strbuf_push_cstr(em->out, "((uint8_t)0u)");
                        } else {
                            mb_strbuf_push_str(em->out, fv);
                        }
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                }
                return tmp;
            }
        }

        case MB_EXPR_ARRAY_LIT: {
            if (!e->is_array_repeat && e->elem_count == 0u) {
                return mb_str_from_cstr("NULL");
            }
            {
                MbStr tmp = em_fresh_tmp(em, "_mb_arr");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->is_array_repeat) {
                    MbStr iv = emit_expr(em, e->lhs);
                    MbStr idx = em_fresh_tmp(em, "_mb_i");
                    bool elem_is_arr = (e->resolved_ty != NULL && e->resolved_ty->inner != NULL &&
                                        e->resolved_ty->inner->kind == MB_TY_ARRAY);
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
                    if (elem_is_arr) {
                        mb_strbuf_push_cstr(em->out, "memcpy(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, "], ");
                        mb_strbuf_push_str(em->out, iv);
                        mb_strbuf_push_cstr(em->out, ", sizeof(");
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_cstr(em->out, "[0u])); }\n");
                    } else {
                        mb_strbuf_push_str(em->out, tmp);
                        mb_strbuf_push_char(em->out, '[');
                        mb_strbuf_push_str(em->out, idx);
                        mb_strbuf_push_cstr(em->out, "] = ");
                        mb_strbuf_push_str(em->out, iv);
                        mb_strbuf_push_cstr(em->out, "; }\n");
                    }
                } else {
                    size_t k;
                    bool elem_is_arr = (e->resolved_ty != NULL && e->resolved_ty->inner != NULL &&
                                        e->resolved_ty->inner->kind == MB_TY_ARRAY);
                    for (k = 0u; k < e->elem_count; k += 1u) {
                        MbStr ev = emit_expr(em, e->elems[k]);
                        em_indent(em);
                        if (elem_is_arr) {
                            mb_strbuf_push_cstr(em->out, "memcpy(");
                            mb_strbuf_push_str(em->out, tmp);
                            mb_strbuf_push_char(em->out, '[');
                            mb_strbuf_push_u64(em->out, (uint64_t)k);
                            mb_strbuf_push_cstr(em->out, "u], ");
                            mb_strbuf_push_str(em->out, ev);
                            mb_strbuf_push_cstr(em->out, ", sizeof(");
                            mb_strbuf_push_str(em->out, tmp);
                            mb_strbuf_push_cstr(em->out, "[0u]));\n");
                        } else {
                            mb_strbuf_push_str(em->out, tmp);
                            mb_strbuf_push_char(em->out, '[');
                            mb_strbuf_push_u64(em->out, (uint64_t)k);
                            mb_strbuf_push_cstr(em->out, "u] = ");
                            mb_strbuf_push_str(em->out, ev);
                            mb_strbuf_push_cstr(em->out, ";\n");
                        }
                    }
                }
                return tmp;
            }
        }

        case MB_EXPR_BLOCK: {
            bool is_never = (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
                             e->resolved_ty->prim == MB_PRIM_NEVER);
            bool has_res = !mb_type_is_unit(e->resolved_ty) && !is_never;
            MbStr tmp = mb_str_empty();
            if (has_res) {
                tmp = em_fresh_tmp(em, "_mb_blk");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->struct_base != NULL) {
                    MbStr bv = emit_expr(em, e->struct_base);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memset(&");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                }
            }
            {
                MbLabelFrame *lf = (e->label.len > 0u) ? em_push_label(em, e->label, false, tmp, e->resolved_ty) : NULL;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "{\n");
                em->indent += 1u;
                emit_block_body(em, e, tmp, e->resolved_ty);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                if (lf != NULL) {
                    if (lf->used_brk) {
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "_mb_brk_");
                        mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                        mb_strbuf_push_cstr(em->out, ":;\n");
                    }
                    em->label_depth -= 1u;
                }
            }
            return tmp;
        }

        case MB_EXPR_IF: {
            bool has_res = !mb_type_is_unit(e->resolved_ty) && e->else_branch != NULL;
            MbStr tmp = mb_str_empty();
            if (has_res) {
                tmp = em_fresh_tmp(em, "_mb_if");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (e->struct_base != NULL) {
                    MbStr bv = emit_expr(em, e->struct_base);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memset(&");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                    mb_strbuf_push_str(em->out, tmp);
                    mb_strbuf_push_cstr(em->out, "));\n");
                }
            }
            if (e->let_pat != NULL) {
                MbStr sv = emit_expr(em, e->let_scrut);
                MbStr svar = em_fresh_tmp(em, "_mb_il");
                MbStr taken = em_fresh_tmp(em, "_mb_ilt");
                MbStrBuf csb;
                em_indent(em);
                push_c_decl(em->out, e->let_scrut->resolved_ty, svar);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "bool ");
                mb_strbuf_push_str(em->out, taken);
                mb_strbuf_push_cstr(em->out, " = false;\n");
                mb_strbuf_init(&csb);
                push_pat_cond(em, &csb, e->let_pat, svar);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if ((bool)(");
                mb_strbuf_push_str(em->out, mb_strbuf_as_str(&csb));
                mb_strbuf_push_cstr(em->out, ")) {\n");
                mb_strbuf_free(&csb);
                em->indent += 1u;
                emit_bind_pat(em, e->let_pat, svar);
                if (e->let_guard != NULL) {
                    MbStr gv = emit_expr(em, e->let_guard);
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if ((bool)(");
                    mb_strbuf_push_str(em->out, gv);
                    mb_strbuf_push_cstr(em->out, ")) {\n");
                    em->indent += 1u;
                }
                em_indent(em);
                mb_strbuf_push_str(em->out, taken);
                mb_strbuf_push_cstr(em->out, " = true;\n");
                emit_block_body(em, e->then_branch, tmp, e->resolved_ty);
                if (e->let_guard != NULL) {
                    em->indent -= 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                }
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                if (e->else_branch != NULL) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (!");
                    mb_strbuf_push_str(em->out, taken);
                    mb_strbuf_push_cstr(em->out, ") {\n");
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
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "(void)");
                    mb_strbuf_push_str(em->out, taken);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
                return tmp;
            }
            {
                MbStr cv = emit_expr(em, e->cond);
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
        }

        case MB_EXPR_WHILE: {
            MbLabelFrame *lf = (e->label.len > 0u) ? em_push_label(em, e->label, true, mb_str_empty(), NULL) : NULL;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "for (;;) {\n");
            em->indent += 1u;
            if (e->let_pat != NULL) {
                MbStr sv = emit_expr(em, e->let_scrut);
                MbStr svar = em_fresh_tmp(em, "_mb_wl");
                MbStrBuf csb;
                em_indent(em);
                push_c_decl(em->out, e->let_scrut->resolved_ty, svar);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ";\n");
                mb_strbuf_init(&csb);
                push_pat_cond(em, &csb, e->let_pat, svar);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (!(");
                mb_strbuf_push_str(em->out, mb_strbuf_as_str(&csb));
                mb_strbuf_push_cstr(em->out, ")) { break; }\n");
                mb_strbuf_free(&csb);
                emit_bind_pat(em, e->let_pat, svar);
            } else {
                MbStr cv = emit_expr(em, e->cond);
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (!(");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ")) { break; }\n");
            }
            emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
            if (lf != NULL && lf->used_cnt) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "_mb_cnt_");
                mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                mb_strbuf_push_cstr(em->out, ":;\n");
            }
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            if (lf != NULL) {
                if (lf->used_brk) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "_mb_brk_");
                    mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                    mb_strbuf_push_cstr(em->out, ":;\n");
                }
                em->label_depth -= 1u;
            }
            return mb_str_empty();
        }

        case MB_EXPR_FOR: {
            const MbPat *bind_pat = (e->for_pat->kind == MB_PAT_REF) ? e->for_pat->inner : e->for_pat;
            if (e->resolved_fn_idx >= 0 && e->resolved_enum_idx >= 0) {
                const MbItem *nfn = em->prog->fns[e->resolved_fn_idx];
                const MbItem *oen = em->prog->enums[e->resolved_enum_idx];
                MbStr iv = emit_expr(em, e->cond);
                MbStr it_var = em_fresh_tmp(em, "_mb_cit");
                MbStr nxt_var = em_fresh_tmp(em, "_mb_cn");
                MbStr el_var = em_fresh_tmp(em, "_mb_ce");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, it_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (;;) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, nfn->ret_ty, nxt_var);
                mb_strbuf_push_cstr(em->out, " = ");
                push_fn_c_name(em->out, nfn);
                mb_strbuf_push_cstr(em->out, "(&");
                mb_strbuf_push_str(em->out, it_var);
                mb_strbuf_push_cstr(em->out, ");\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, nxt_var);
                mb_strbuf_push_cstr(em->out, ".tag != (uint32_t)");
                mb_strbuf_push_str(em->out, oen->name);
                mb_strbuf_push_cstr(em->out, "__TAG_Some) { break; }\n");
                if (!mb_type_is_unit(e->for_elem_ty)) {
                    em_indent(em);
                    push_c_decl(em->out, e->for_elem_ty, el_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, nxt_var);
                    mb_strbuf_push_cstr(em->out, ".data.Some._0;\n");
                    emit_bind_pat(em, bind_pat, el_var);
                }
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }
            if (e->for_is_range) {
                bool is_step = (e->cond->kind == MB_EXPR_METHOD_CALL && e->cond->rt_method == MB_RT_RANGE_STEP_BY);
                const MbExpr *rng_e = is_step ? e->cond->lhs : e->cond;
                MbStr sv = emit_expr(em, rng_e->lhs);
                MbStr ev = emit_expr(em, rng_e->rhs);
                MbStr step_v = is_step ? emit_expr(em, e->cond->args[0]) : mb_str_empty();
                MbStr s_var = em_fresh_tmp(em, "_mb_rs");
                MbStr e_var = em_fresh_tmp(em, "_mb_re");
                MbStr st_var = em_fresh_tmp(em, "_mb_rst");
                MbStr cur_var = em_fresh_tmp(em, "_mb_rc");
                MbPrimKind pk = (e->for_elem_ty != NULL && e->for_elem_ty->kind == MB_TY_PRIM)
                                    ? e->for_elem_ty->prim
                                    : MB_PRIM_I64;
                MbStr one_lit;
                MbStr inc_expr;

                if (is_step) {
                    em_indent(em);
                    push_c_decl(em->out, e->for_elem_ty, st_var);
                    mb_strbuf_push_cstr(em->out, " = (");
                    push_c_type(em->out, e->for_elem_ty);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, step_v);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    inc_expr = emit_checked_binop(em, MB_BIN_ADD, cur_var, st_var, e->for_elem_ty, e->span);
                } else {
                    mb_strbuf_init(&sb);
                    push_int_lit_typed(&sb, 1u, pk);
                    one_lit = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    inc_expr = emit_checked_binop(em, MB_BIN_ADD, cur_var, one_lit, e->for_elem_ty, e->span);
                }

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

                if (rng_e->range_inclusive) {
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

            if (e->for_is_rev_range) {
                const MbExpr *rng = e->cond->lhs;
                MbStr sv = emit_expr(em, rng->lhs);
                MbStr ev = emit_expr(em, rng->rhs);
                MbStr s_var = em_fresh_tmp(em, "_mb_rrs");
                MbStr cur_var = em_fresh_tmp(em, "_mb_rrc");
                MbPrimKind pk = (e->for_elem_ty != NULL && e->for_elem_ty->kind == MB_TY_PRIM)
                                    ? e->for_elem_ty->prim
                                    : MB_PRIM_USIZE;
                MbStr one_lit;
                mb_strbuf_init(&sb);
                push_int_lit_typed(&sb, 1u, pk);
                one_lit = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, s_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, sv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, cur_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, ev);
                mb_strbuf_push_cstr(em->out, ";\n");
                if (rng->range_inclusive) {
                    MbStr first_v = em_fresh_tmp(em, "_mb_rrf");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, " <= ");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, ") {\n");
                    em->indent += 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "bool ");
                    mb_strbuf_push_str(em->out, first_v);
                    mb_strbuf_push_cstr(em->out, " = true;\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "for (;;) {\n");
                    em->indent += 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "if (!");
                    mb_strbuf_push_str(em->out, first_v);
                    mb_strbuf_push_cstr(em->out, ") { if (");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " == ");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, ") { break; } ");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " = (");
                    push_c_type(em->out, e->for_elem_ty);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " - ");
                    mb_strbuf_push_str(em->out, one_lit);
                    mb_strbuf_push_cstr(em->out, "); }\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, first_v);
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
                    mb_strbuf_push_cstr(em->out, "while (");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " > ");
                    mb_strbuf_push_str(em->out, s_var);
                    mb_strbuf_push_cstr(em->out, ") {\n");
                    em->indent += 1u;
                    em_indent(em);
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " = (");
                    push_c_type(em->out, e->for_elem_ty);
                    mb_strbuf_push_cstr(em->out, ")(");
                    mb_strbuf_push_str(em->out, cur_var);
                    mb_strbuf_push_cstr(em->out, " - ");
                    mb_strbuf_push_str(em->out, one_lit);
                    mb_strbuf_push_cstr(em->out, ");\n");
                    emit_bind_pat(em, bind_pat, cur_var);
                    emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                    em->indent -= 1u;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "}\n");
                }
                return mb_str_empty();
            }

            if (e->for_is_chunks) {
                const MbType *cbase = (e->cond->resolved_ty->kind == MB_TY_REF) ? e->cond->resolved_ty->inner : e->cond->resolved_ty;
                bool is_exact = (cbase != NULL && cbase->kind == MB_TY_NAMED &&
                                 ((cbase->name.len > 13u && memcmp(cbase->name.ptr, "ChunksExact__", 13u) == 0) ||
                                  (cbase->name.len > 16u && memcmp(cbase->name.ptr, "ChunksExactMut__", 16u) == 0)));
                MbStr iv = emit_expr(em, e->cond);
                MbStr cv = em_fresh_tmp(em, "_mb_fc");
                MbStr off = em_fresh_tmp(em, "_mb_fco");
                MbStr chk = em_fresh_tmp(em, "_mb_fck");
                em_indent(em);
                push_c_decl(em->out, cbase, cv);
                mb_strbuf_push_cstr(em->out, " = ");
                if (e->cond->resolved_ty->kind == MB_TY_REF) {
                    mb_strbuf_push_cstr(em->out, "*(");
                    mb_strbuf_push_str(em->out, iv);
                    mb_strbuf_push_char(em->out, ')');
                } else {
                    mb_strbuf_push_str(em->out, iv);
                }
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".chunk_size > 0u) {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                if (is_exact) {
                    mb_strbuf_push_str(em->out, off);
                    mb_strbuf_push_cstr(em->out, " + ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size <= ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                } else {
                    mb_strbuf_push_str(em->out, off);
                    mb_strbuf_push_cstr(em->out, " < ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".len; ");
                }
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " += ");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".chunk_size) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, chk);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, chk);
                mb_strbuf_push_cstr(em->out, ".ptr = ");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".ptr + ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, chk);
                if (is_exact) {
                    mb_strbuf_push_cstr(em->out, ".len = ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                } else {
                    mb_strbuf_push_cstr(em->out, ".len = ((");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, off);
                    mb_strbuf_push_cstr(em->out, ") < ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size) ? (");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".len - ");
                    mb_strbuf_push_str(em->out, off);
                    mb_strbuf_push_cstr(em->out, ") : ");
                    mb_strbuf_push_str(em->out, cv);
                    mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                }
                emit_bind_pat(em, bind_pat, chk);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_enum_chunks) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr cv = em_fresh_tmp(em, "_mb_ec");
                MbStr off = em_fresh_tmp(em, "_mb_eco");
                MbStr idx = em_fresh_tmp(em, "_mb_eci");
                MbStr pr = em_fresh_tmp(em, "_mb_ecp");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, cv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".chunk_size > 0u) {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " = 0u, ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".len; ");
                mb_strbuf_push_str(em->out, off);
                mb_strbuf_push_cstr(em->out, " += ");
                mb_strbuf_push_str(em->out, cv);
                mb_strbuf_push_cstr(em->out, ".chunk_size, ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, pr);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0 = "); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.ptr = "); mb_strbuf_push_str(em->out, cv); mb_strbuf_push_cstr(em->out, ".ptr + "); mb_strbuf_push_str(em->out, off); mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.len = (("); mb_strbuf_push_str(em->out, cv); mb_strbuf_push_cstr(em->out, ".len - "); mb_strbuf_push_str(em->out, off); mb_strbuf_push_cstr(em->out, ") < "); mb_strbuf_push_str(em->out, cv); mb_strbuf_push_cstr(em->out, ".chunk_size) ? ("); mb_strbuf_push_str(em->out, cv); mb_strbuf_push_cstr(em->out, ".len - "); mb_strbuf_push_str(em->out, off); mb_strbuf_push_cstr(em->out, ") : "); mb_strbuf_push_str(em->out, cv); mb_strbuf_push_cstr(em->out, ".chunk_size;\n");
                emit_bind_pat(em, bind_pat, pr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_zip_chunks) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr zv = em_fresh_tmp(em, "_mb_zc");
                MbStr ao = em_fresh_tmp(em, "_mb_zao");
                MbStr bo = em_fresh_tmp(em, "_mb_zbo");
                MbStr pr = em_fresh_tmp(em, "_mb_zpr");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, zv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_cs > 0u && ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs > 0u) {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, ao);
                mb_strbuf_push_cstr(em->out, " = 0u, ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, ao);
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_cs <= ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_len && ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs <= ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_len; ");
                mb_strbuf_push_str(em->out, ao);
                mb_strbuf_push_cstr(em->out, " += ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_cs, ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " += ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, pr);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0.ptr = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr + "); mb_strbuf_push_str(em->out, ao); mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0.len = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_cs; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.ptr = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr + "); mb_strbuf_push_str(em->out, bo); mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.len = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_cs;\n");
                emit_bind_pat(em, bind_pat, pr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_zip_mut_chunks || e->for_is_zip_imm_chunks_mut) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr zv = em_fresh_tmp(em, "_mb_zmc");
                MbStr ai = em_fresh_tmp(em, "_mb_zma");
                MbStr bo = em_fresh_tmp(em, "_mb_zmb");
                MbStr pr = em_fresh_tmp(em, "_mb_zmp");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, zv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "if (");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs > 0u) {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, ai);
                mb_strbuf_push_cstr(em->out, " = 0u, ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, ai);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_len && ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " + ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs <= ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_len; ");
                mb_strbuf_push_str(em->out, ai);
                mb_strbuf_push_cstr(em->out, " += 1u, ");
                mb_strbuf_push_str(em->out, bo);
                mb_strbuf_push_cstr(em->out, " += ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_cs) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, pr);
                mb_strbuf_push_cstr(em->out, "; ");
                if (e->for_elem_ty->type_arg_count == 2u && e->for_elem_ty->type_args[0]->kind == MB_TY_SLICE) {
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0.ptr = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr + "); mb_strbuf_push_str(em->out, bo); mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0.len = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_cs; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr["); mb_strbuf_push_str(em->out, ai); mb_strbuf_push_cstr(em->out, "];\n");
                } else {
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr["); mb_strbuf_push_str(em->out, ai); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.ptr = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr + "); mb_strbuf_push_str(em->out, bo); mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1.len = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_cs;\n");
                }
                emit_bind_pat(em, bind_pat, pr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_zip_mut_mut_arr) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr zv = em_fresh_tmp(em, "_mb_zmma");
                MbStr idx = em_fresh_tmp(em, "_mb_zmmi");
                MbStr pr = em_fresh_tmp(em, "_mb_zmmp");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, zv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_len && ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_len && ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".c_len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, pr);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0._0 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "]; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0._1 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "]; ");
                mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1 = "); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".c_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "];\n");
                emit_bind_pat(em, bind_pat, pr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_zip_mut_arr) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr zv = em_fresh_tmp(em, "_mb_zma");
                MbStr idx = em_fresh_tmp(em, "_mb_zmi");
                MbStr pr = em_fresh_tmp(em, "_mb_zmp");
                em_indent(em);
                push_c_decl(em->out, e->cond->resolved_ty, zv);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "for (size_t ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " = 0u; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".a_len && ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " < ");
                mb_strbuf_push_str(em->out, zv);
                mb_strbuf_push_cstr(em->out, ".b_len; ");
                mb_strbuf_push_str(em->out, idx);
                mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, pr);
                mb_strbuf_push_cstr(em->out, "; ");
                if (e->for_elem_ty->type_arg_count == 2u &&
                    e->for_elem_ty->type_args[0]->kind == MB_TY_PRIM &&
                    e->for_elem_ty->type_args[1]->kind == MB_TY_TUPLE) {
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0 = "); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1._0 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._1._1 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "];\n");
                } else {
                    mb_strbuf_push_str(em->out, pr); mb_strbuf_push_cstr(em->out, "._0 = &"); mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".a_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "]; ");
                    mb_strbuf_push_str(em->out, pr);
                    mb_strbuf_push_cstr(em->out, (e->for_elem_ty->type_arg_count >= 2u &&
                                                  e->for_elem_ty->type_args[1]->kind == MB_TY_REF)
                                                     ? "._1 = &" : "._1 = ");
                    mb_strbuf_push_str(em->out, zv); mb_strbuf_push_cstr(em->out, ".b_ptr["); mb_strbuf_push_str(em->out, idx); mb_strbuf_push_cstr(em->out, "];\n");
                }
                emit_bind_pat(em, bind_pat, pr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_str_split) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr ss_var = em_fresh_tmp(em, "_mb_fss");
                MbStr sp_v = em_fresh_tmp(em, "_mb_fssp");
                MbStr sl_v = em_fresh_tmp(em, "_mb_fssl");
                MbStr elem_var = em_fresh_tmp(em, "_mb_fsse");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSplitIter ");
                mb_strbuf_push_str(em->out, ss_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "const char *");
                mb_strbuf_push_str(em->out, sp_v);
                mb_strbuf_push_cstr(em->out, " = NULL; size_t ");
                mb_strbuf_push_str(em->out, sl_v);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (mb_str_split_iter_next(&");
                mb_strbuf_push_str(em->out, ss_var);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, sp_v);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, sl_v);
                mb_strbuf_push_cstr(em->out, ")) {\n");
                em->indent += 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbStrSlice ");
                mb_strbuf_push_str(em->out, elem_var);
                mb_strbuf_push_cstr(em->out, " = { ");
                mb_strbuf_push_str(em->out, sp_v);
                mb_strbuf_push_cstr(em->out, ", ");
                mb_strbuf_push_str(em->out, sl_v);
                mb_strbuf_push_cstr(em->out, " };\n");
                emit_bind_pat(em, bind_pat, elem_var);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }

            if (e->for_is_chars) {
                bool is_esc = (e->cond->resolved_ty != NULL && e->cond->resolved_ty->kind == MB_TY_NAMED &&
                               mb_str_eq_cstr(e->cond->resolved_ty->name, "MbEscapeDebug"));
                MbStr iv = emit_expr(em, e->cond);
                MbStr c_var = em_fresh_tmp(em, "_mb_fch");
                MbStr cp_v = em_fresh_tmp(em, "_mb_fcp");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, is_esc ? "MbEscapeDebug " : "MbChars ");
                mb_strbuf_push_str(em->out, c_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "uint32_t ");
                mb_strbuf_push_str(em->out, cp_v);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, is_esc ? "while (mb_escape_debug_next(&" : "while (mb_chars_next(&");
                mb_strbuf_push_str(em->out, c_var);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp_v);
                mb_strbuf_push_cstr(em->out, ")) {\n");
                em->indent += 1u;
                emit_bind_pat(em, bind_pat, cp_v);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }
            if (e->for_is_char_indices) {
                MbStr iv = emit_expr(em, e->cond);
                MbStr ci_var = em_fresh_tmp(em, "_mb_fci");
                MbStr idx_v = em_fresh_tmp(em, "_mb_fcix");
                MbStr cp_v = em_fresh_tmp(em, "_mb_fccp");
                MbStr tup_var = em_fresh_tmp(em, "_mb_fcp");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "MbCharIndices ");
                mb_strbuf_push_str(em->out, ci_var);
                mb_strbuf_push_cstr(em->out, " = ");
                mb_strbuf_push_str(em->out, iv);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "size_t ");
                mb_strbuf_push_str(em->out, idx_v);
                mb_strbuf_push_cstr(em->out, " = 0u; uint32_t ");
                mb_strbuf_push_str(em->out, cp_v);
                mb_strbuf_push_cstr(em->out, " = 0u;\n");
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "while (mb_char_indices_next(&");
                mb_strbuf_push_str(em->out, ci_var);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, idx_v);
                mb_strbuf_push_cstr(em->out, ", &");
                mb_strbuf_push_str(em->out, cp_v);
                mb_strbuf_push_cstr(em->out, ")) {\n");
                em->indent += 1u;
                em_indent(em);
                push_c_decl(em->out, e->for_elem_ty, tup_var);
                mb_strbuf_push_cstr(em->out, ";\n");
                em_indent(em);
                mb_strbuf_push_str(em->out, tup_var);
                mb_strbuf_push_cstr(em->out, "._0 = ");
                mb_strbuf_push_str(em->out, idx_v);
                mb_strbuf_push_cstr(em->out, "; ");
                mb_strbuf_push_str(em->out, tup_var);
                mb_strbuf_push_cstr(em->out, "._1 = ");
                mb_strbuf_push_str(em->out, cp_v);
                mb_strbuf_push_cstr(em->out, ";\n");
                emit_bind_pat(em, bind_pat, tup_var);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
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

                {
                    bool is_rev_iter = (!e->for_is_array && e->cond->resolved_ty != NULL &&
                                        e->cond->resolved_ty->kind == MB_TY_NAMED &&
                                        !e->cond->resolved_ty->is_enum_ty &&
                                        e->cond->resolved_ty->name.len > 9u &&
                                        memcmp(e->cond->resolved_ty->name.ptr, "RevIter__", 9u) == 0);
                    em_indent(em);
                    if (is_rev_iter) {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx_var);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, sl_var);
                        mb_strbuf_push_cstr(em->out, ".len; ");
                        mb_strbuf_push_str(em->out, idx_var);
                        mb_strbuf_push_cstr(em->out, "-- > 0u; ) {\n");
                    } else {
                        mb_strbuf_push_cstr(em->out, "for (size_t ");
                        mb_strbuf_push_str(em->out, idx_var);
                        mb_strbuf_push_cstr(em->out, " = 0u; ");
                        mb_strbuf_push_str(em->out, idx_var);
                        mb_strbuf_push_cstr(em->out, " < ");
                        if (e->for_is_array) {
                            mb_strbuf_push_cstr(em->out, "((size_t)");
                            mb_strbuf_push_u64(em->out, e->resolved_array_len);
                            mb_strbuf_push_cstr(em->out, "u)");
                        } else {
                            mb_strbuf_push_str(em->out, sl_var);
                            mb_strbuf_push_cstr(em->out, ".len");
                        }
                        mb_strbuf_push_cstr(em->out, "; ");
                        mb_strbuf_push_str(em->out, idx_var);
                        mb_strbuf_push_cstr(em->out, " += 1u) {\n");
                    }
                }
                em->indent += 1u;

                if (e->for_is_enumerate) {
                    MbStr tup_var = em_fresh_tmp(em, "_mb_enp");
                    bool has_base = (e->lhs != NULL && e->lhs->resolved_ty != NULL &&
                                     e->lhs->resolved_ty->kind == MB_TY_NAMED &&
                                     e->lhs->resolved_ty->name.len > 11u &&
                                     memcmp(e->lhs->resolved_ty->name.ptr, "Enumerate__", 11u) == 0);
                    em_indent(em);
                    push_c_decl(em->out, e->for_elem_ty, tup_var);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tup_var);
                    mb_strbuf_push_cstr(em->out, "._0 = ");
                    if (has_base) {
                        mb_strbuf_push_str(em->out, sl_var);
                        mb_strbuf_push_cstr(em->out, ".base + ");
                    }
                    mb_strbuf_push_str(em->out, idx_var);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    em_indent(em);
                    mb_strbuf_push_str(em->out, tup_var);
                    mb_strbuf_push_cstr(em->out, "._1 = &(");
                    mb_strbuf_push_str(em->out, sl_var);
                    mb_strbuf_push_cstr(em->out, ".ptr[");
                    mb_strbuf_push_str(em->out, idx_var);
                    mb_strbuf_push_cstr(em->out, "]);\n");
                    elem_expr = tup_var;
                } else {
                    mb_strbuf_init(&sb);
                    if (!e->for_bind_by_val) {
                        mb_strbuf_push_cstr(&sb, "&(");
                    }
                    if (e->for_is_array) {
                        bool is_ref_arr = (e->cond->resolved_ty != NULL && e->cond->resolved_ty->kind == MB_TY_REF);
                        if (is_ref_arr) { mb_strbuf_push_cstr(&sb, "(*("); }
                        mb_strbuf_push_str(&sb, sl_var);
                        if (is_ref_arr) { mb_strbuf_push_cstr(&sb, "))"); }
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
                }

                emit_bind_pat(em, bind_pat, elem_expr);
                emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
                em->indent -= 1u;
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "}\n");
                return mb_str_empty();
            }
        }

        case MB_EXPR_LOOP: {
            bool has_val = (e->resolved_ty != NULL && !mb_type_is_unit(e->resolved_ty));
            MbStr tmp = mb_str_empty();
            MbLabelFrame *lf;
            if (has_val) {
                tmp = em_fresh_tmp(em, "_mb_lv");
                em_indent(em);
                push_c_decl(em->out, e->resolved_ty, tmp);
                mb_strbuf_push_cstr(em->out, "; memset(&");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, ", 0, sizeof(");
                mb_strbuf_push_str(em->out, tmp);
                mb_strbuf_push_cstr(em->out, "));\n");
            }
            lf = (e->label.len > 0u || has_val)
                     ? em_push_label(em, e->label, true, tmp, has_val ? e->resolved_ty : NULL)
                     : NULL;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "for (;;) {\n");
            em->indent += 1u;
            emit_block_body(em, e->then_branch, mb_str_empty(), NULL);
            if (lf != NULL && lf->used_cnt) {
                em_indent(em);
                mb_strbuf_push_cstr(em->out, "_mb_cnt_");
                mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                mb_strbuf_push_cstr(em->out, ":;\n");
            }
            em->indent -= 1u;
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "}\n");
            if (lf != NULL) {
                if (lf->used_brk) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "_mb_brk_");
                    mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                    mb_strbuf_push_cstr(em->out, ":;\n");
                }
                em->label_depth -= 1u;
            }
            return tmp;
        }

        case MB_EXPR_MATCH:
            return emit_match_expr(em, e);

        case MB_EXPR_BREAK: {
            if (e->label.len > 0u) {
                MbLabelFrame *lf = em_find_label(em, e->label);
                if (lf != NULL) {
                    if (e->lhs != NULL && lf->result_var.len > 0u && !mb_type_is_unit(lf->result_ty)) {
                        MbStr bv = emit_expr(em, e->lhs);
                        bv = emit_coerce(em, bv, e->lhs->resolved_ty, lf->result_ty);
                        em_indent(em);
                        mb_strbuf_push_str(em->out, lf->result_var);
                        mb_strbuf_push_cstr(em->out, " = ");
                        mb_strbuf_push_str(em->out, bv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                    lf->used_brk = true;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "goto _mb_brk_");
                    mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
            }
            if (e->lhs != NULL) {
                MbLabelFrame *lf = em_find_label(em, mb_str_empty());
                if (lf != NULL && lf->result_var.len > 0u && !mb_type_is_unit(lf->result_ty)) {
                    MbStr bv = emit_expr(em, e->lhs);
                    bv = emit_coerce(em, bv, e->lhs->resolved_ty, lf->result_ty);
                    em_indent(em);
                    mb_strbuf_push_str(em->out, lf->result_var);
                    mb_strbuf_push_cstr(em->out, " = ");
                    mb_strbuf_push_str(em->out, bv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "break;\n");
            return mb_str_empty();
        }

        case MB_EXPR_CONTINUE: {
            if (e->label.len > 0u) {
                MbLabelFrame *lf = em_find_label(em, e->label);
                if (lf != NULL) {
                    lf->used_cnt = true;
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "goto _mb_cnt_");
                    mb_strbuf_push_u64(em->out, (uint64_t)lf->id);
                    mb_strbuf_push_cstr(em->out, ";\n");
                    return mb_str_empty();
                }
            }
            em_indent(em);
            mb_strbuf_push_cstr(em->out, "continue;\n");
            return mb_str_empty();
        }

        case MB_EXPR_RETURN: {
            if (e->lhs != NULL && !mb_type_is_c_void(e->lhs->resolved_ty)) {
                MbStr rv = emit_expr(em, e->lhs);
                if (em->cur_fn != NULL) {
                    rv = emit_coerce(em, rv, e->lhs->resolved_ty, em->cur_fn->ret_ty);
                }
                if (em->cur_fn != NULL && mb_type_is_c_void(em->cur_fn->ret_ty)) {
                    if (rv.len > 0u) {
                        em_indent(em);
                        mb_strbuf_push_cstr(em->out, "(void)(");
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, ");\n");
                    }
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "return;\n");
                } else if (em->cur_fn != NULL && em->cur_fn->ret_ty != NULL && em->cur_fn->ret_ty->kind == MB_TY_ARRAY) {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "memcpy(*_mb_sret, ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ", sizeof(*_mb_sret));\n");
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "return;\n");
                } else {
                    em_indent(em);
                    mb_strbuf_push_cstr(em->out, "return ");
                    mb_strbuf_push_str(em->out, rv);
                    mb_strbuf_push_cstr(em->out, ";\n");
                }
            } else {
                if (e->lhs != NULL) {
                    MbStr rv = emit_expr(em, e->lhs);
                    if (rv.len > 0u) {
                        em_indent(em);
                        mb_strbuf_push_str(em->out, rv);
                        mb_strbuf_push_cstr(em->out, ";\n");
                    }
                }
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

static void emit_cval_const_expr(MbStrBuf *out, const MbConstVal *cv, const MbType *ty);

static void emit_const_expr(MbEmitter *em, const MbExpr *e) {
    if (e->resolved_const_cval != NULL) {
        emit_cval_const_expr(em->out, (const MbConstVal *)e->resolved_const_cval, e->resolved_ty);
        return;
    }
    if (e->kind == MB_EXPR_CALL && e->rt_method == MB_RT_NONNULL_DANGLING && e->resolved_struct_idx >= 0) {
        mb_strbuf_push_cstr(em->out, "{ (");
        push_c_type(em->out, em->prog->structs[e->resolved_struct_idx]->fields[0].ty);
        mb_strbuf_push_cstr(em->out, ")(uintptr_t)8u }");
        return;
    }
    if (e->kind == MB_EXPR_CALL && (e->rt_method == MB_RT_ATOMIC_NEW || e->rt_method == MB_RT_NONZERO_NEW_UNCHECKED ||
                                    e->rt_method == MB_RT_CELL_NEW || e->rt_method == MB_RT_MAYBEUNINIT_NEW) &&
        e->arg_count == 1u) {
        mb_strbuf_push_cstr(em->out, "{ ");
        emit_const_expr(em, e->args[0]);
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_CALL &&
        (e->rt_method == MB_RT_MAYBEUNINIT_UNINIT || e->rt_method == MB_RT_ONCELOCK_NEW)) {
        mb_strbuf_push_cstr(em->out, "{ 0 }");
        return;
    }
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
        push_int_lit_typed(em->out, (uint64_t)e->char_val,
                           (e->int_suffix == MB_PRIM_U8) ? MB_PRIM_U8 : MB_PRIM_CHAR);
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
    if (e->kind == MB_EXPR_FLOAT) {
        mb_strbuf_push_str(em->out, e->str_val);
        if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
            e->resolved_ty->prim == MB_PRIM_F32) {
            mb_strbuf_push_char(em->out, 'f');
        }
        return;
    }
    if (e->kind == MB_EXPR_BYTE_STR) {
        if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_REF &&
            e->resolved_ty->inner != NULL && e->resolved_ty->inner->kind == MB_TY_ARRAY) {
            mb_strbuf_push_cstr(em->out, "((const uint8_t (*)[");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "])");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_char(em->out, ')');
        } else {
            mb_strbuf_push_cstr(em->out, "{ (const uint8_t *)");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "u }");
        }
        return;
    }
    if (e->kind == MB_EXPR_IDENT) {
        size_t ci;
        MbStr target = (e->resolved_ident_c_name.len > 0u) ? e->resolved_ident_c_name : e->name;
        for (ci = 0u; ci < em->prog->const_count; ci += 1u) {
            const MbItem *c = em->prog->consts[ci];
            if (mb_str_eq(c->name, target)) {
                if (c->has_resolved_const_int) {
                    MbPrimKind pk = (c->const_ty != NULL && c->const_ty->kind == MB_TY_PRIM)
                                        ? c->const_ty->prim
                                        : MB_PRIM_I64;
                    push_int_lit_typed(em->out, c->resolved_const_u64, pk);
                    return;
                }
                if (c->resolved_const_cval != NULL) {
                    emit_cval_const_expr(em->out, (const MbConstVal *)c->resolved_const_cval, c->const_ty);
                    return;
                }
                if (c->const_val != NULL) {
                    emit_const_expr(em, c->const_val);
                    return;
                }
            }
        }
        mb_strbuf_push_str(em->out, target);
        return;
    }
    if (e->kind == MB_EXPR_PATH && e->is_prim_const && e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM) {
        MbPrimKind pk = e->resolved_ty->prim;
        if (mb_prim_is_signed(pk) && e->prim_const_i64 < 0) {
            mb_strbuf_push_cstr(em->out, (pk == MB_PRIM_I64) ? "INT64_MIN" :
                                         (pk == MB_PRIM_I32) ? "INT32_MIN" :
                                         (pk == MB_PRIM_I16) ? "INT16_MIN" :
                                         (pk == MB_PRIM_I8)  ? "INT8_MIN" : "PTRDIFF_MIN");
        } else {
            uint64_t uv = mb_prim_is_signed(pk) ? (uint64_t)e->prim_const_i64 : e->prim_const_u64;
            push_int_lit_typed(em->out, uv, pk);
        }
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
    if (e->kind == MB_EXPR_FLOAT) {
        mb_strbuf_push_str(em->out, e->str_val);
        if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_PRIM &&
            e->resolved_ty->prim == MB_PRIM_F32) {
            mb_strbuf_push_char(em->out, 'f');
        }
        return;
    }
    if (e->kind == MB_EXPR_BYTE_STR) {
        if (e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_REF &&
            e->resolved_ty->inner != NULL && e->resolved_ty->inner->kind == MB_TY_ARRAY) {
            mb_strbuf_push_cstr(em->out, "((const uint8_t (*)[");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "])");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_char(em->out, ')');
        } else {
            mb_strbuf_push_cstr(em->out, "{ (const uint8_t *)");
            push_c_string_lit(em->out, e->str_val);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)e->str_val.len);
            mb_strbuf_push_cstr(em->out, "u }");
        }
        return;
    }
    if (e->kind == MB_EXPR_PATH && e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
        const MbItem *en = em->prog->enums[e->resolved_enum_idx];
        const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
        mb_strbuf_push_cstr(em->out, "{ (uint32_t)");
        mb_strbuf_push_str(em->out, en->name);
        mb_strbuf_push_cstr(em->out, "__TAG_");
        mb_strbuf_push_str(em->out, vd->name);
        mb_strbuf_push_cstr(em->out, ", { 0 } }");
        return;
    }
    if (e->kind == MB_EXPR_CALL && e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
        const MbItem *en = em->prog->enums[e->resolved_enum_idx];
        const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ (uint32_t)");
        mb_strbuf_push_str(em->out, en->name);
        mb_strbuf_push_cstr(em->out, "__TAG_");
        mb_strbuf_push_str(em->out, vd->name);
        if (e->arg_count > 0u) {
            mb_strbuf_push_cstr(em->out, ", { .");
            mb_strbuf_push_str(em->out, vd->name);
            mb_strbuf_push_cstr(em->out, " = { ");
            for (i = 0u; i < e->arg_count; i += 1u) {
                const MbType *dst_t = (i < vd->tuple_count) ? vd->tuple_tys[i] : NULL;
                const MbExpr *ae = e->args[i];
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                if (dst_t != NULL && dst_t->kind == MB_TY_REF && dst_t->inner != NULL &&
                    dst_t->inner->kind == MB_TY_DYN_TRAIT &&
                    ae->resolved_ty != NULL && ae->resolved_ty->kind == MB_TY_REF &&
                    ae->resolved_ty->inner != NULL && ae->resolved_ty->inner->kind != MB_TY_DYN_TRAIT) {
                    const MbDynTraitRec *dt = &em->prog->dyn_traits[dst_t->inner->dyn_trait_idx];
                    mb_strbuf_push_cstr(em->out, "{ (void *)(");
                    emit_const_expr(em, ae);
                    mb_strbuf_push_cstr(em->out, "), &mb_vtable_");
                    mb_strbuf_push_str(em->out, dt->name);
                    mb_strbuf_push_cstr(em->out, "_for_");
                    mb_strbuf_push_str(em->out, ae->resolved_ty->inner->name);
                    mb_strbuf_push_cstr(em->out, " }");
                } else {
                    emit_const_expr(em, ae);
                }
            }
            mb_strbuf_push_cstr(em->out, " } } }");
        } else {
            mb_strbuf_push_cstr(em->out, ", { 0 } }");
        }
        return;
    }
    if (e->kind == MB_EXPR_ARRAY_LIT) {
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ ");
        if (e->is_array_repeat) {
            for (i = 0u; i < e->repeat_count; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                emit_const_expr(em, e->lhs);
            }
        } else {
            for (i = 0u; i < e->elem_count; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                emit_const_expr(em, e->elems[i]);
            }
        }
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_METHOD_CALL && e->is_slice_len && e->is_array_index) {
        mb_strbuf_push_cstr(em->out, "((size_t)UINT64_C(");
        mb_strbuf_push_u64(em->out, e->resolved_array_len);
        mb_strbuf_push_cstr(em->out, "))");
        return;
    }
    if (e->kind == MB_EXPR_IDENT) {
        MbStr cname = (e->resolved_ident_c_name.len > 0u) ? e->resolved_ident_c_name : e->name;
        size_t ci;
        for (ci = 0u; ci < em->prog->const_count; ci += 1u) {
            if (mb_str_eq(em->prog->consts[ci]->name, cname) && em->prog->consts[ci]->const_val != NULL) {
                emit_const_expr(em, em->prog->consts[ci]->const_val);
                return;
            }
        }
    }
    if (e->kind == MB_EXPR_FIELD && e->lhs != NULL && e->lhs->kind == MB_EXPR_IDENT) {
        MbStr cname = (e->lhs->resolved_ident_c_name.len > 0u) ? e->lhs->resolved_ident_c_name : e->lhs->name;
        size_t ci;
        for (ci = 0u; ci < em->prog->const_count; ci += 1u) {
            const MbItem *c = em->prog->consts[ci];
            if (mb_str_eq(c->name, cname) && c->const_val != NULL && c->const_val->kind == MB_EXPR_STRUCT_LIT) {
                size_t fk;
                for (fk = 0u; fk < c->const_val->field_count; fk += 1u) {
                    if (mb_str_eq(c->const_val->fields[fk].name, e->name)) {
                        emit_const_expr(em, c->const_val->fields[fk].value);
                        return;
                    }
                }
            }
        }
    }
    if (e->kind == MB_EXPR_TUPLE) {
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ ");
        for (i = 0u; i < e->elem_count; i += 1u) {
            if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
            emit_const_expr(em, e->elems[i]);
        }
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_UNARY && e->un_op == MB_UN_DEREF &&
        e->lhs != NULL && e->lhs->kind == MB_EXPR_BYTE_STR &&
        e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_ARRAY) {
        size_t bi;
        mb_strbuf_push_cstr(em->out, "{ ");
        for (bi = 0u; bi < e->lhs->str_val.len; bi += 1u) {
            if (bi > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
            mb_strbuf_push_cstr(em->out, "(uint8_t)");
            mb_strbuf_push_u64(em->out, (uint64_t)(uint8_t)e->lhs->str_val.ptr[bi]);
            mb_strbuf_push_char(em->out, 'u');
        }
        if (e->lhs->str_val.len == 0u) {
            mb_strbuf_push_cstr(em->out, "0u");
        }
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_UNARY && (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) &&
        e->resolved_ty != NULL && e->resolved_ty->kind == MB_TY_SLICE &&
        e->lhs != NULL && e->lhs->kind == MB_EXPR_ARRAY_LIT) {
        if (!e->lhs->is_array_repeat && e->lhs->elem_count == 0u) {
            mb_strbuf_push_cstr(em->out, "{ NULL, 0u }");
            return;
        }
        {
            size_t count = e->lhs->is_array_repeat ? (size_t)e->lhs->repeat_count : e->lhs->elem_count;
            mb_strbuf_push_cstr(em->out, "{ (");
            if (!e->resolved_ty->is_mut) { mb_strbuf_push_cstr(em->out, "const "); }
            push_c_type(em->out, e->resolved_ty->inner);
            mb_strbuf_push_cstr(em->out, "[])");
            emit_const_expr(em, e->lhs);
            mb_strbuf_push_cstr(em->out, ", ");
            mb_strbuf_push_u64(em->out, (uint64_t)count);
            mb_strbuf_push_cstr(em->out, "u }");
            return;
        }
    }
    if (e->kind == MB_EXPR_UNARY && (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) &&
        e->lhs != NULL && e->lhs->kind == MB_EXPR_IDENT) {
        MbStr target = (e->lhs->resolved_ident_c_name.len > 0u) ? e->lhs->resolved_ident_c_name : e->lhs->name;
        mb_strbuf_push_cstr(em->out, "(&");
        mb_strbuf_push_str(em->out, target);
        mb_strbuf_push_char(em->out, ')');
        return;
    }
    if (e->kind == MB_EXPR_UNARY && (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) &&
        e->lhs != NULL && e->lhs->resolved_ty != NULL) {
        mb_strbuf_push_cstr(em->out, "(&(");
        push_c_type(em->out, e->lhs->resolved_ty);
        mb_strbuf_push_char(em->out, ')');
        emit_const_expr(em, e->lhs);
        mb_strbuf_push_char(em->out, ')');
        return;
    }
    if (e->kind == MB_EXPR_CALL && e->resolved_struct_idx >= 0) {
        const MbItem *st = em->prog->structs[e->resolved_struct_idx];
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ ");
        if (e->arg_count == 0u) {
            mb_strbuf_push_cstr(em->out, "0u");
        } else {
            for (i = 0u; i < e->arg_count; i += 1u) {
                const MbType *dst_t = (i < st->field_count) ? st->fields[i].ty : NULL;
                const MbExpr *ae = e->args[i];
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                if (dst_t != NULL && dst_t->kind == MB_TY_REF && dst_t->inner != NULL &&
                    dst_t->inner->kind == MB_TY_DYN_TRAIT &&
                    ae->resolved_ty != NULL && ae->resolved_ty->kind == MB_TY_REF &&
                    ae->resolved_ty->inner != NULL && ae->resolved_ty->inner->kind != MB_TY_DYN_TRAIT) {
                    const MbDynTraitRec *dt = &em->prog->dyn_traits[dst_t->inner->dyn_trait_idx];
                    mb_strbuf_push_cstr(em->out, "{ (void *)(");
                    emit_const_expr(em, ae);
                    mb_strbuf_push_cstr(em->out, "), &mb_vtable_");
                    mb_strbuf_push_str(em->out, dt->name);
                    mb_strbuf_push_cstr(em->out, "_for_");
                    mb_strbuf_push_str(em->out, ae->resolved_ty->inner->name);
                    mb_strbuf_push_cstr(em->out, " }");
                } else {
                    emit_const_expr(em, ae);
                }
            }
        }
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_CALL && e->resolved_fn_idx >= 0) {
        const MbItem *cfn = em->prog->fns[e->resolved_fn_idx];
        if (cfn != NULL && cfn->body != NULL && cfn->body->tail != NULL &&
            cfn->body->tail->kind == MB_EXPR_CALL && cfn->body->tail->resolved_struct_idx >= 0) {
            const MbExpr *tc = cfn->body->tail;
            size_t ai;
            mb_strbuf_push_cstr(em->out, "{ ");
            if (tc->arg_count == 0u) {
                mb_strbuf_push_cstr(em->out, "0u");
            } else {
                for (ai = 0u; ai < tc->arg_count; ai += 1u) {
                    const MbExpr *av = tc->args[ai];
                    if (ai > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                    if (av != NULL && av->kind == MB_EXPR_IDENT) {
                        size_t pk;
                        for (pk = 0u; pk < cfn->param_count && pk < e->arg_count; pk += 1u) {
                            if (mb_str_eq(cfn->params[pk].name, av->name)) {
                                av = e->args[pk];
                                break;
                            }
                        }
                    }
                    if (av != NULL) { emit_const_expr(em, av); } else { mb_strbuf_push_cstr(em->out, "0"); }
                }
            }
            mb_strbuf_push_cstr(em->out, " }");
            return;
        }
        if (cfn != NULL && cfn->body != NULL && cfn->body->tail != NULL &&
            cfn->body->tail->kind == MB_EXPR_STRUCT_LIT &&
            cfn->body->tail->resolved_struct_idx >= 0) {
            const MbExpr *slit = cfn->body->tail;
            const MbItem *st = em->prog->structs[slit->resolved_struct_idx];
            size_t fi;
            mb_strbuf_push_cstr(em->out, "{ ");
            if (st->field_count == 0u) {
                mb_strbuf_push_cstr(em->out, "0u");
            } else {
                for (fi = 0u; fi < st->field_count; fi += 1u) {
                    size_t fj;
                    const MbExpr *fval = NULL;
                    if (fi > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                    for (fj = 0u; fj < slit->field_count; fj += 1u) {
                        if (mb_str_eq(slit->fields[fj].name, st->fields[fi].name)) {
                            fval = slit->fields[fj].value;
                            break;
                        }
                    }
                    if (fval != NULL && fval->kind == MB_EXPR_IDENT) {
                        size_t pk;
                        for (pk = 0u; pk < cfn->param_count && pk < e->arg_count; pk += 1u) {
                            if (mb_str_eq(cfn->params[pk].name, fval->name)) {
                                fval = e->args[pk];
                                break;
                            }
                        }
                    }
                    if (fval != NULL) {
                        emit_const_expr(em, fval);
                    } else {
                        mb_strbuf_push_cstr(em->out, "0");
                    }
                }
            }
            mb_strbuf_push_cstr(em->out, " }");
            return;
        }
    }
    if (e->kind == MB_EXPR_CLOSURE && e->resolved_fn_idx >= 0) {
        push_fn_c_name(em->out, em->prog->fns[e->resolved_fn_idx]);
        return;
    }
    if (e->kind == MB_EXPR_STRUCT_LIT && e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
        const MbItem *en = em->prog->enums[e->resolved_enum_idx];
        const MbVariantDecl *vd = &en->variants[e->resolved_variant_idx];
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ ");
        mb_strbuf_push_u64(em->out, (uint64_t)e->resolved_variant_idx);
        mb_strbuf_push_cstr(em->out, "u, { .");
        mb_strbuf_push_str(em->out, vd->name);
        mb_strbuf_push_cstr(em->out, " = { ");
        if (vd->field_count == 0u) {
            mb_strbuf_push_cstr(em->out, "0u");
        } else {
            for (i = 0u; i < vd->field_count; i += 1u) {
                size_t k;
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                for (k = 0u; k < e->field_count; k += 1u) {
                    if (mb_str_eq(e->fields[k].name, vd->fields[i].name)) {
                        emit_const_expr(em, e->fields[k].value);
                        break;
                    }
                }
            }
        }
        mb_strbuf_push_cstr(em->out, " } } }");
        return;
    }
    if (e->kind == MB_EXPR_STRUCT_LIT && e->resolved_struct_idx >= 0) {
        const MbItem *st = em->prog->structs[e->resolved_struct_idx];
        size_t i;
        mb_strbuf_push_cstr(em->out, "{ ");
        if (st->field_count == 0u) {
            mb_strbuf_push_cstr(em->out, "0u");
        } else {
            for (i = 0u; i < st->field_count; i += 1u) {
                size_t k;
                if (i > 0u) { mb_strbuf_push_cstr(em->out, ", "); }
                for (k = 0u; k < e->field_count; k += 1u) {
                    if (mb_str_eq(e->fields[k].name, st->fields[i].name)) {
                        emit_const_expr(em, e->fields[k].value);
                        break;
                    }
                }
            }
        }
        mb_strbuf_push_cstr(em->out, " }");
        return;
    }
    if (e->kind == MB_EXPR_CALL && (e->rt_method == MB_RT_CELL_NEW || e->rt_method == MB_RT_ATOMIC_NEW) && e->arg_count == 1u) {
        mb_strbuf_push_cstr(em->out, "{ ");
        emit_const_expr(em, e->args[0]);
        mb_strbuf_push_cstr(em->out, " }");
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
            case MB_BIN_SHL: op = "<<"; break;
            case MB_BIN_SHR: op = ">>"; break;
            case MB_BIN_BIT_OR: op = "|"; break;
            case MB_BIN_BIT_AND: op = "&"; break;
            case MB_BIN_BIT_XOR: op = "^"; break;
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
    bool is_sret = (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_ARRAY);
    bool ret_is_ptr_arr = (!is_sret && fn->ret_ty != NULL &&
                           (fn->ret_ty->kind == MB_TY_REF || fn->ret_ty->kind == MB_TY_RAW_PTR) &&
                           fn->ret_ty->inner != NULL && fn->ret_ty->inner->kind == MB_TY_ARRAY);
    bool has_any_param = is_sret || (fn->self_kind != MB_SELF_NONE) || (fn->param_count > 0u) || (fn->using_count > 0u);

    {
        bool is_internal_closure =
            (fn->impl_type.len >= 10u && memcmp(fn->impl_type.ptr, "MbClosure_", 10u) == 0);
        if (is_internal_closure && fn->self_kind == MB_SELF_NONE) {
            mb_strbuf_push_cstr(em->out, "static ");
        } else if (!em->is_lib || is_internal_closure || fn->is_extern_crate ||
                   (!fn->is_pub && fn->impl_type.len == 0u)) {
            mb_strbuf_push_cstr(em->out, "static inline ");
        }
    }
    if (is_sret) {
        mb_strbuf_push_cstr(em->out, "void ");
    } else if (ret_is_ptr_arr) {
        const MbType *leaf = fn->ret_ty->inner;
        while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
        if (!fn->ret_ty->is_mut) { mb_strbuf_push_cstr(em->out, "const "); }
        push_c_val_type(em->out, leaf);
        mb_strbuf_push_cstr(em->out, " (*");
    } else {
        push_c_type(em->out, fn->ret_ty);
        mb_strbuf_push_char(em->out, ' ');
    }
    push_fn_c_name(em->out, fn);
    mb_strbuf_push_char(em->out, '(');

    if (!has_any_param) {
        mb_strbuf_push_cstr(em->out, "void)");
        if (ret_is_ptr_arr) {
            const MbType *a;
            mb_strbuf_push_char(em->out, ')');
            for (a = fn->ret_ty->inner; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
                mb_strbuf_push_char(em->out, '[');
                mb_strbuf_push_u64(em->out, a->array_len > 0u ? a->array_len : 1u);
                mb_strbuf_push_char(em->out, ']');
            }
        }
        return;
    }

    if (is_sret) {
        const MbType *leaf = fn->ret_ty;
        while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
        push_c_val_type(em->out, leaf);
        mb_strbuf_push_cstr(em->out, " (*_mb_sret)");
        for (leaf = fn->ret_ty; leaf != NULL && leaf->kind == MB_TY_ARRAY; leaf = leaf->inner) {
            mb_strbuf_push_char(em->out, '[');
            mb_strbuf_push_u64(em->out, leaf->array_len > 0u ? leaf->array_len : 1u);
            mb_strbuf_push_char(em->out, ']');
        }
        need_comma = true;
    }

    if (fn->self_kind != MB_SELF_NONE) {
        bool target_is_str = (fn->impl_target_ty != NULL && fn->impl_target_ty->kind == MB_TY_PRIM &&
                              fn->impl_target_ty->prim == MB_PRIM_STR);
        bool target_is_dst = (fn->impl_target_ty != NULL && fn->impl_target_ty->is_dst_struct);
        if (need_comma) { mb_strbuf_push_cstr(em->out, ", "); }
        if (target_is_str) {
            mb_strbuf_push_cstr(em->out, "MbStrSlice self");
        } else if (target_is_dst) {
            push_c_type(em->out, fn->impl_target_ty);
            mb_strbuf_push_cstr(em->out, " self");
        } else if (fn->self_kind == MB_SELF_REF) {
            if (fn->impl_target_ty != NULL &&
                (fn->impl_target_ty->kind == MB_TY_REF || fn->impl_target_ty->kind == MB_TY_RAW_PTR)) {
                push_c_type(em->out, fn->impl_target_ty);
                mb_strbuf_push_cstr(em->out, " const *self");
            } else {
                mb_strbuf_push_cstr(em->out, "const ");
                if (fn->impl_target_ty != NULL) {
                    push_c_type(em->out, fn->impl_target_ty);
                } else {
                    mb_strbuf_push_str(em->out, fn->impl_type);
                }
                mb_strbuf_push_cstr(em->out, " *self");
            }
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
        MbStr pname = escape_c99_ident(em->arena, fn->params[i].name);
        if (need_comma) { mb_strbuf_push_cstr(em->out, ", "); }
        if (fn->params[i].ty != NULL && fn->params[i].ty->kind == MB_TY_ARRAY) {
            MbStrBuf ap_sb;
            MbStr ap_name;
            const MbType *leaf = fn->params[i].ty;
            while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
            mb_strbuf_init(&ap_sb);
            mb_strbuf_push_cstr(&ap_sb, "_mb_ap_");
            mb_strbuf_push_str(&ap_sb, pname);
            ap_name = mb_arena_copy_str(em->arena, mb_strbuf_as_str(&ap_sb));
            mb_strbuf_free(&ap_sb);
            if (leaf->kind != MB_TY_REF && leaf->kind != MB_TY_RAW_PTR) {
                mb_strbuf_push_cstr(em->out, "const ");
            }
            push_c_decl(em->out, fn->params[i].ty, ap_name);
        } else {
            push_c_decl(em->out, fn->params[i].ty, pname);
        }
        need_comma = true;
    }

    for (i = 0u; i < fn->using_count; i += 1u) {
        if (need_comma) { mb_strbuf_push_cstr(em->out, ", "); }
        push_c_decl(em->out, fn->usings[i].ty, fn->usings[i].name);
        need_comma = true;
    }

    mb_strbuf_push_char(em->out, ')');
    if (ret_is_ptr_arr) {
        const MbType *a;
        mb_strbuf_push_char(em->out, ')');
        for (a = fn->ret_ty->inner; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
            mb_strbuf_push_char(em->out, '[');
            mb_strbuf_push_u64(em->out, a->array_len > 0u ? a->array_len : 1u);
            mb_strbuf_push_char(em->out, ']');
        }
    }
}

/* Topological emission of struct & enum value-type definitions */
static void emit_type_def_deps(
    const MbResolvedProgram *prog,
    MbStrBuf *out_c,
    const MbType *ty,
    uint8_t *struct_state,
    uint8_t *enum_state
);

static bool is_core_rt_struct_name(MbStr name) {
    return mb_str_eq_cstr(name, "MbLayout") || mb_str_eq_cstr(name, "MbDuration") ||
           mb_str_eq_cstr(name, "MbOrdering") || mb_str_eq_cstr(name, "MbFmtFormatter") ||
           mb_str_eq_cstr(name, "MbChars") || mb_str_eq_cstr(name, "MbEscapeDebug") || mb_str_eq_cstr(name, "MbCharIndices") ||
           mb_str_eq_cstr(name, "MbLines") || mb_str_eq_cstr(name, "MbStrSplitIter") || mb_str_eq_cstr(name, "MbLocation") ||
           mb_str_eq_cstr(name, "MbGlobal") || mb_str_eq_cstr(name, "AllocError") || mb_str_eq_cstr(name, "MbInfallible") ||
           mb_str_eq_cstr(name, "MbFmtError") || mb_str_eq_cstr(name, "MbFmtArguments") ||
           mb_str_eq_cstr(name, "MbRangeFull") || mb_str_eq_cstr(name, "MbTryFromIntError") ||
           mb_str_eq_cstr(name, "MbTypeId") || mb_str_eq_cstr(name, "MbCStr") ||
           mb_str_eq_cstr(name, "MbSimdMask") ||
           mb_str_eq_cstr(name, "MbString") || mb_str_eq_cstr(name, "MbUtf8Chunks") ||
           mb_str_eq_cstr(name, "MbUtf8Error") ||
           mb_str_eq_cstr(name, "MbAtomicU8") || mb_str_eq_cstr(name, "MbAtomicU16") ||
           mb_str_eq_cstr(name, "MbAtomicU32") || mb_str_eq_cstr(name, "MbAtomicU64") ||
           mb_str_eq_cstr(name, "MbAtomicI32") || mb_str_eq_cstr(name, "MbAtomicI64") ||
           mb_str_eq_cstr(name, "MbAtomicUsize") || mb_str_eq_cstr(name, "MbAtomicIsize") ||
           mb_str_eq_cstr(name, "MbAtomicBool") ||
           mb_str_eq_cstr(name, "MbAtomicPtr");
}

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
    if (is_core_rt_struct_name(st->name)) {
        struct_state[idx] = 2u;
        return;
    }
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
    if (ty->kind == MB_TY_FN_PTR) {
        size_t j;
        emit_type_def_deps(prog, out_c, ty->inner, struct_state, enum_state);
        for (j = 0u; j < ty->type_arg_count; j += 1u) {
            emit_type_def_deps(prog, out_c, ty->type_args[j], struct_state, enum_state);
        }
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

static void emit_cval_const_expr(MbStrBuf *out, const MbConstVal *cv, const MbType *ty) {
    size_t i;
    if (cv == NULL) {
        mb_strbuf_push_cstr(out, "0");
        return;
    }
    switch (cv->kind) {
        case MB_CVAL_BOOL:
            mb_strbuf_push_cstr(out, cv->v.b ? "true" : "false");
            return;
        case MB_CVAL_CHAR:
            push_int_lit_typed(out, (uint64_t)cv->v.ch, MB_PRIM_CHAR);
            return;
        case MB_CVAL_U64: {
            MbPrimKind pk = (ty != NULL && ty->kind == MB_TY_PRIM) ? ty->prim
                            : (cv->int_prim != MB_PRIM_NONE ? cv->int_prim : MB_PRIM_U64);
            push_int_lit_typed(out, cv->v.u64, pk);
            return;
        }
        case MB_CVAL_I64: {
            MbPrimKind pk = (ty != NULL && ty->kind == MB_TY_PRIM) ? ty->prim
                            : (cv->int_prim != MB_PRIM_NONE ? cv->int_prim : MB_PRIM_I64);
            if (cv->v.i64 < 0) {
                mb_strbuf_push_cstr(out, "((");
                mb_strbuf_push_cstr(out, prim_c_name(pk));
                mb_strbuf_push_cstr(out, ")(-");
                push_int_lit_typed(out, (uint64_t)(-(cv->v.i64 + 1)) + 1u, MB_PRIM_U64);
                mb_strbuf_push_cstr(out, "))");
            } else {
                push_int_lit_typed(out, (uint64_t)cv->v.i64, pk);
            }
            return;
        }
        case MB_CVAL_ARRAY: {
            const MbType *elem_ty = (ty != NULL && (ty->kind == MB_TY_ARRAY || ty->kind == MB_TY_SLICE)) ? ty->inner : NULL;
            mb_strbuf_push_cstr(out, "{ ");
            for (i = 0u; i < cv->v.arr.len; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(out, ", "); }
                emit_cval_const_expr(out, &cv->v.arr.elems[i], elem_ty);
            }
            mb_strbuf_push_cstr(out, " }");
            return;
        }
        case MB_CVAL_STR:
            mb_strbuf_push_cstr(out, "{ ");
            push_c_string_lit(out, cv->v.str);
            mb_strbuf_push_cstr(out, ", ");
            mb_strbuf_push_u64(out, (uint64_t)cv->v.str.len);
            mb_strbuf_push_cstr(out, "u }");
            return;
        case MB_CVAL_STRUCT:
            if (ty != NULL && ty->kind == MB_TY_REF && ty->inner != NULL) {
                mb_strbuf_push_cstr(out, "(&(const ");
                push_c_type(out, ty->inner);
                mb_strbuf_push_cstr(out, "){ ");
                for (i = 0u; i < cv->v.st.field_count; i += 1u) {
                    if (i > 0u) { mb_strbuf_push_cstr(out, ", "); }
                    emit_cval_const_expr(out, cv->v.st.fields[i].val, NULL);
                }
                mb_strbuf_push_cstr(out, " })");
                return;
            }
            mb_strbuf_push_cstr(out, "{ ");
            for (i = 0u; i < cv->v.st.field_count; i += 1u) {
                if (i > 0u) { mb_strbuf_push_cstr(out, ", "); }
                emit_cval_const_expr(out, cv->v.st.fields[i].val, NULL);
            }
            mb_strbuf_push_cstr(out, " }");
            return;
        case MB_CVAL_ENUM: {
            MbStr ename = (ty != NULL && ty->kind == MB_TY_NAMED && ty->name.len > 0u) ? ty->name : cv->v.en.enum_name;
            mb_strbuf_push_cstr(out, "{ (uint32_t)");
            mb_strbuf_push_str(out, ename);
            mb_strbuf_push_cstr(out, "__TAG_");
            mb_strbuf_push_str(out, cv->v.en.variant_name);
            if (cv->v.en.tuple_count > 0u) {
                mb_strbuf_push_cstr(out, ", { .");
                mb_strbuf_push_str(out, cv->v.en.variant_name);
                mb_strbuf_push_cstr(out, " = { ");
                for (i = 0u; i < cv->v.en.tuple_count; i += 1u) {
                    if (i > 0u) { mb_strbuf_push_cstr(out, ", "); }
                    emit_cval_const_expr(out, &cv->v.en.tuple_vals[i], NULL);
                }
                mb_strbuf_push_cstr(out, " } } }");
            } else {
                mb_strbuf_push_cstr(out, ", { 0 } }");
            }
            return;
        }
        default:
            mb_strbuf_push_cstr(out, "0");
            return;
    }
}

typedef struct MbArrSliceSeen {
    MbStr names[128];
    size_t count;
} MbArrSliceSeen;

static void collect_arr_slice_ty(MbArena *arena, MbStrBuf *out_c, MbArrSliceSeen *seen, const MbType *ty) {
    size_t i;
    if (ty == NULL) { return; }
    if (ty->kind == MB_TY_SLICE && ty->inner != NULL && ty->inner->kind == MB_TY_SLICE) {
        MbStrBuf msb;
        MbStr mname;
        bool dup = false;
        collect_arr_slice_ty(arena, out_c, seen, ty->inner);
        mb_strbuf_init(&msb);
        mb_mangle_type_into(&msb, ty->inner);
        mname = mb_arena_copy_str(arena, mb_strbuf_as_str(&msb));
        mb_strbuf_free(&msb);
        for (i = 0u; i < seen->count; i += 1u) {
            if (mb_str_eq(seen->names[i], mname)) { dup = true; break; }
        }
        if (!dup && seen->count < 128u) {
            seen->names[seen->count] = mname;
            seen->count += 1u;
            mb_strbuf_push_cstr(out_c, "typedef struct MbSlice_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, " { ");
            push_c_val_type(out_c, ty->inner);
            mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSlice_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, ";\n");
            mb_strbuf_push_cstr(out_c, "typedef struct MbSliceConst_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, " { const ");
            push_c_val_type(out_c, ty->inner);
            mb_strbuf_push_cstr(out_c, " *ptr; size_t len; } MbSliceConst_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        return;
    }
    if (ty->kind == MB_TY_SLICE && ty->inner != NULL && ty->inner->kind == MB_TY_ARRAY) {
        MbStrBuf msb;
        MbStr mname;
        bool dup = false;
        mb_strbuf_init(&msb);
        mb_mangle_type_into(&msb, ty->inner);
        mname = mb_arena_copy_str(arena, mb_strbuf_as_str(&msb));
        mb_strbuf_free(&msb);
        for (i = 0u; i < seen->count; i += 1u) {
            if (mb_str_eq(seen->names[i], mname)) { dup = true; break; }
        }
        if (!dup && seen->count < 128u) {
            const MbType *leaf = ty->inner;
            while (leaf->kind == MB_TY_ARRAY) { leaf = leaf->inner; }
            seen->names[seen->count] = mname;
            seen->count += 1u;
            mb_strbuf_push_cstr(out_c, "typedef struct MbSlice_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, " { ");
            push_c_val_type(out_c, leaf);
            mb_strbuf_push_cstr(out_c, " (*ptr)");
            for (const MbType *a = ty->inner; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
                mb_strbuf_push_char(out_c, '[');
                mb_strbuf_push_u64(out_c, a->array_len > 0u ? a->array_len : 1u);
                mb_strbuf_push_char(out_c, ']');
            }
            mb_strbuf_push_cstr(out_c, "; size_t len; } MbSlice_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, ";\n");
            mb_strbuf_push_cstr(out_c, "typedef struct MbSliceConst_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, " { const ");
            push_c_val_type(out_c, leaf);
            mb_strbuf_push_cstr(out_c, " (*ptr)");
            for (const MbType *a = ty->inner; a != NULL && a->kind == MB_TY_ARRAY; a = a->inner) {
                mb_strbuf_push_char(out_c, '[');
                mb_strbuf_push_u64(out_c, a->array_len > 0u ? a->array_len : 1u);
                mb_strbuf_push_char(out_c, ']');
            }
            mb_strbuf_push_cstr(out_c, "; size_t len; } MbSliceConst_");
            mb_strbuf_push_str(out_c, mname);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
    }
    collect_arr_slice_ty(arena, out_c, seen, ty->inner);
    for (i = 0u; i < ty->type_arg_count; i += 1u) {
        collect_arr_slice_ty(arena, out_c, seen, ty->type_args[i]);
    }
}

static void collect_arr_slice_expr(MbArena *arena, MbStrBuf *out_c, MbArrSliceSeen *seen, const MbExpr *e) {
    size_t i;
    if (e == NULL) { return; }
    collect_arr_slice_ty(arena, out_c, seen, e->resolved_ty);
    collect_arr_slice_ty(arena, out_c, seen, e->for_elem_ty);
    collect_arr_slice_expr(arena, out_c, seen, e->lhs);
    collect_arr_slice_expr(arena, out_c, seen, e->rhs);
    collect_arr_slice_expr(arena, out_c, seen, e->cond);
    collect_arr_slice_expr(arena, out_c, seen, e->then_branch);
    collect_arr_slice_expr(arena, out_c, seen, e->else_branch);
    collect_arr_slice_expr(arena, out_c, seen, e->tail);
    collect_arr_slice_expr(arena, out_c, seen, e->callee);
    collect_arr_slice_expr(arena, out_c, seen, e->struct_base);
    for (i = 0u; i < e->arg_count; i += 1u) { collect_arr_slice_expr(arena, out_c, seen, e->args[i]); }
    for (i = 0u; i < e->elem_count; i += 1u) { collect_arr_slice_expr(arena, out_c, seen, e->elems[i]); }
    for (i = 0u; i < e->field_count; i += 1u) { collect_arr_slice_expr(arena, out_c, seen, e->fields[i].value); }
    for (i = 0u; i < e->arm_count; i += 1u) {
        collect_arr_slice_expr(arena, out_c, seen, e->arms[i].guard);
        collect_arr_slice_expr(arena, out_c, seen, e->arms[i].body);
    }
    for (i = 0u; i < e->stmt_count; i += 1u) {
        const MbStmt *s = e->stmts[i];
        if (s != NULL) {
            collect_arr_slice_ty(arena, out_c, seen, s->resolved_ty);
            collect_arr_slice_expr(arena, out_c, seen, s->init);
            collect_arr_slice_expr(arena, out_c, seen, s->expr);
            collect_arr_slice_expr(arena, out_c, seen, s->else_branch);
        }
    }
}

bool mb_emit_c99(
    MbArena *arena,
    const MbResolvedProgram *prog,
    const char *rt_header,
    bool is_lib,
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
    em.is_lib = is_lib;

    mb_strbuf_push_cstr(out_c, "/* Generated by mblaze (Stage-0 Core-Blaze -> ISO C99 transpiler) */\n");
    mb_strbuf_push_cstr(out_c, "#include ");
    push_c_string_lit(out_c, mb_str_from_cstr(rt_header != NULL ? rt_header : "mblaze_rt.h"));
    mb_strbuf_push_cstr(out_c, "\n#include \"mblaze_intrinsics.h\"\n#include \"mblaze_atomics.h\"\n#include \"mblaze_sys_pal.h\"\n\n");

    /* 1. Forward struct & enum typedefs + slice typedefs */
    for (i = 0u; i < prog->struct_count; i += 1u) {
        if (!is_core_rt_struct_name(prog->structs[i]->name)) {
            mb_strbuf_push_cstr(out_c, "typedef struct ");
            mb_strbuf_push_str(out_c, prog->structs[i]->name);
            mb_strbuf_push_char(out_c, ' ');
            mb_strbuf_push_str(out_c, prog->structs[i]->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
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
    /* 1b. Fixed-size array slice typedefs (`&[[T; N]]` / `&mut [[T; N]]`) */
    {
        MbArrSliceSeen seen;
        size_t j;
        memset(&seen, 0, sizeof(seen));
        for (i = 0u; i < prog->struct_count; i += 1u) {
            for (j = 0u; j < prog->structs[i]->field_count; j += 1u) {
                collect_arr_slice_ty(arena, out_c, &seen, prog->structs[i]->fields[j].ty);
            }
        }
        for (i = 0u; i < prog->enum_count; i += 1u) {
            for (j = 0u; j < prog->enums[i]->variant_count; j += 1u) {
                size_t k;
                for (k = 0u; k < prog->enums[i]->variants[j].tuple_count; k += 1u) {
                    collect_arr_slice_ty(arena, out_c, &seen, prog->enums[i]->variants[j].tuple_tys[k]);
                }
                for (k = 0u; k < prog->enums[i]->variants[j].field_count; k += 1u) {
                    collect_arr_slice_ty(arena, out_c, &seen, prog->enums[i]->variants[j].fields[k].ty);
                }
            }
        }
        for (i = 0u; i < prog->fn_count; i += 1u) {
            for (j = 0u; j < prog->fns[i]->param_count; j += 1u) {
                collect_arr_slice_ty(arena, out_c, &seen, prog->fns[i]->params[j].ty);
            }
            collect_arr_slice_ty(arena, out_c, &seen, prog->fns[i]->ret_ty);
            collect_arr_slice_expr(arena, out_c, &seen, prog->fns[i]->body);
        }
    }
    /* 1c. dyn Trait fat-pointer & vtable struct definitions (define all MbDyn_* first so
     * vtable methods may take other `MbDyn_*` fat pointers by value, e.g. `Workers::run(..., &dyn Fn)`). */
    for (i = 0u; i < prog->dyn_trait_count; i += 1u) {
        const MbDynTraitRec *dt = &prog->dyn_traits[i];
        mb_strbuf_push_cstr(out_c, "typedef struct MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, ";\n");
        mb_strbuf_push_cstr(out_c, "typedef struct MbDyn_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " { void *data; const MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " *vtable; } MbDyn_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->dyn_trait_count; i += 1u) {
        const MbDynTraitRec *dt = &prog->dyn_traits[i];
        const MbItem *tr = dt->trait_item;
        size_t m;
        mb_strbuf_push_cstr(out_c, "struct MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " {\n");
        if (tr->method_count == 0u) {
            mb_strbuf_push_cstr(out_c, "    uint8_t _empty;\n");
        } else {
            for (m = 0u; m < tr->method_count; m += 1u) {
                const MbItem *tm = tr->methods[m];
                size_t a;
                mb_strbuf_push_cstr(out_c, "    ");
                push_c_type(out_c, tm->ret_ty);
                mb_strbuf_push_cstr(out_c, " (*");
                mb_strbuf_push_str(out_c, tm->name);
                mb_strbuf_push_cstr(out_c, ")(void *data");
                for (a = 0u; a < tm->param_count; a += 1u) {
                    mb_strbuf_push_cstr(out_c, ", ");
                    push_c_type(out_c, tm->params[a].ty);
                }
                mb_strbuf_push_cstr(out_c, ");\n");
            }
        }
        mb_strbuf_push_cstr(out_c, "};\n");
    }
    if (prog->struct_count > 0u || prog->enum_count > 0u || prog->dyn_trait_count > 0u) {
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
                    if (vd->tuple_tys[k]->kind == MB_TY_ARRAY) {
                        mb_strbuf_push_cstr(out_c, "const ");
                        push_c_val_type(out_c, vd->tuple_tys[k]->inner);
                        mb_strbuf_push_cstr(out_c, " *_");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                    } else {
                        push_c_decl(out_c, vd->tuple_tys[k], mb_strbuf_as_str(&pname));
                    }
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
                    if (vd->tuple_tys[k]->kind == MB_TY_ARRAY) {
                        mb_strbuf_push_cstr(out_c, "    memcpy(_v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_cstr(out_c, "._");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                        mb_strbuf_push_cstr(out_c, ", _");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                        mb_strbuf_push_cstr(out_c, ", sizeof(_v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_cstr(out_c, "._");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                        mb_strbuf_push_cstr(out_c, "));\n");
                    } else {
                        mb_strbuf_push_cstr(out_c, "    _v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_cstr(out_c, "._");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                        mb_strbuf_push_cstr(out_c, " = _");
                        mb_strbuf_push_u64(out_c, (uint64_t)k);
                        mb_strbuf_push_cstr(out_c, ";\n");
                    }
                }
            } else if (vd->kind == MB_VAR_STRUCT && vd->field_count > 0u) {
                for (k = 0u; k < vd->field_count; k += 1u) {
                    if (vd->fields[k].ty != NULL && vd->fields[k].ty->kind == MB_TY_ARRAY) {
                        mb_strbuf_push_cstr(out_c, "    memcpy(_v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_char(out_c, '.');
                        mb_strbuf_push_str(out_c, vd->fields[k].name);
                        mb_strbuf_push_cstr(out_c, ", ");
                        mb_strbuf_push_str(out_c, vd->fields[k].name);
                        mb_strbuf_push_cstr(out_c, ", sizeof(_v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_char(out_c, '.');
                        mb_strbuf_push_str(out_c, vd->fields[k].name);
                        mb_strbuf_push_cstr(out_c, "));\n");
                    } else {
                        mb_strbuf_push_cstr(out_c, "    _v.data.");
                        mb_strbuf_push_str(out_c, vd->name);
                        mb_strbuf_push_char(out_c, '.');
                        mb_strbuf_push_str(out_c, vd->fields[k].name);
                        mb_strbuf_push_cstr(out_c, " = ");
                        mb_strbuf_push_str(out_c, vd->fields[k].name);
                        mb_strbuf_push_cstr(out_c, ";\n");
                    }
                }
            }
            mb_strbuf_push_cstr(out_c, "    return _v;\n}\n\n");
        }
    }

    /* 5. Forward declarations for all functions, methods, closures, and dyn vtables
     * (emitted BEFORE constants & statics so const arrays/structs can reference fn pointers
     * and `&mb_vtable_*`, e.g. `blaze_glob::path::NAMED` and `blaze_radix::Radix::SERIAL`). */
    for (i = 0u; i < prog->fn_count; i += 1u) {
        if (prog->fns[i]->is_extern_c || prog->fns[i]->body == NULL) { continue; }
        emit_fn_sig(&em, prog->fns[i]);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->dyn_impl_count; i += 1u) {
        const MbDynImplRec *di = &prog->dyn_impls[i];
        const MbDynTraitRec *dt = &prog->dyn_traits[di->dyn_trait_idx];
        mb_strbuf_push_cstr(out_c, "static const MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " mb_vtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, "_for_");
        mb_strbuf_push_str(out_c, di->concrete_c_name);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    if (prog->fn_count > 0u || prog->dyn_impl_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 6. Constants & Statics (forward-declare statics so consts can take `&STATIC_TABLE`) */
    for (i = 0u; i < prog->static_count; i += 1u) {
        const MbItem *s = prog->statics[i];
        mb_strbuf_push_cstr(out_c, "static ");
        push_c_decl(out_c, s->const_ty, s->name);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->const_count; i += 1u) {
        const MbItem *c = prog->consts[i];
        if (c->is_anon_const || c->const_val == NULL || mb_type_is_unit(c->const_ty)) {
            continue;
        }
        {
            bool starts_with_const =
                (c->const_ty != NULL && (c->const_ty->kind == MB_TY_REF || c->const_ty->kind == MB_TY_RAW_PTR) &&
                 !c->const_ty->is_mut &&
                 !(c->const_ty->inner != NULL && c->const_ty->inner->kind == MB_TY_PRIM &&
                   c->const_ty->inner->prim == MB_PRIM_STR) &&
                 !(c->const_ty->inner != NULL && c->const_ty->inner->kind == MB_TY_DYN_TRAIT));
            mb_strbuf_push_cstr(out_c, starts_with_const ? "static " : "static const ");
        }
        push_c_decl(out_c, c->const_ty, c->name);
        mb_strbuf_push_cstr(out_c, " = ");
        if (c->has_resolved_const_int && c->const_ty != NULL && c->const_ty->kind == MB_TY_PRIM) {
            push_int_lit_typed(out_c, c->resolved_const_u64, c->const_ty->prim);
        } else if (c->resolved_const_cval != NULL) {
            emit_cval_const_expr(out_c, (const MbConstVal *)c->resolved_const_cval, c->const_ty);
        } else {
            emit_const_expr(&em, c->const_val);
        }
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    for (i = 0u; i < prog->static_count; i += 1u) {
        const MbItem *s = prog->statics[i];
        /* Rust `static` items may contain interior mutability (`Cell`/`UnsafeCell`/`Atomic*`/`thread_local!`),
         * so always emit mutable C99 `static` storage (never `static const` in .rodata). */
        mb_strbuf_push_cstr(out_c, "static ");
        push_c_decl(out_c, s->const_ty, s->name);
        mb_strbuf_push_cstr(out_c, " = ");
        emit_const_expr(&em, s->const_val);
        mb_strbuf_push_cstr(out_c, ";\n");
    }
    if (prog->const_count > 0u || prog->static_count > 0u) {
        mb_strbuf_push_char(out_c, '\n');
    }

    /* 7. Function and method definitions */
    for (i = 0u; i < prog->fn_count; i += 1u) {
        const MbItem *fn = prog->fns[i];
        size_t j;
        if (fn->is_extern_c || fn->body == NULL) { continue; }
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
            MbStr pname = escape_c99_ident(arena, fn->params[j].name);
            if (fn->params[j].ty != NULL && fn->params[j].ty->kind == MB_TY_ARRAY) {
                em_indent(&em);
                push_c_decl(out_c, fn->params[j].ty, pname);
                mb_strbuf_push_cstr(out_c, ";\n");
                em_indent(&em);
                mb_strbuf_push_cstr(out_c, "memcpy(");
                mb_strbuf_push_str(out_c, pname);
                mb_strbuf_push_cstr(out_c, ", _mb_ap_");
                mb_strbuf_push_str(out_c, pname);
                mb_strbuf_push_cstr(out_c, ", sizeof(");
                mb_strbuf_push_str(out_c, pname);
                mb_strbuf_push_cstr(out_c, "));\n");
            }
            em_indent(&em);
            mb_strbuf_push_cstr(out_c, "(void)");
            mb_strbuf_push_str(out_c, pname);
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
            if (!mb_type_is_c_void(fn->ret_ty)) {
                if (tv.len > 0u) {
                    tv = emit_coerce(&em, tv, fn->body->tail->resolved_ty, fn->ret_ty);
                    if (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_ARRAY) {
                        em_indent(&em);
                        mb_strbuf_push_cstr(out_c, "memcpy(*_mb_sret, ");
                        mb_strbuf_push_str(out_c, tv);
                        mb_strbuf_push_cstr(out_c, ", sizeof(*_mb_sret));\n");
                    } else {
                        em_indent(&em);
                        mb_strbuf_push_cstr(out_c, "return ");
                        mb_strbuf_push_str(out_c, tv);
                        mb_strbuf_push_cstr(out_c, ";\n");
                    }
                }
            } else if (tv.len > 0u) {
                em_indent(&em);
                if (!mb_type_is_c_void(fn->body->tail->resolved_ty)) {
                    mb_strbuf_push_cstr(out_c, "(void)(");
                    mb_strbuf_push_str(out_c, tv);
                    mb_strbuf_push_cstr(out_c, ");\n");
                } else {
                    mb_strbuf_push_str(out_c, tv);
                    mb_strbuf_push_cstr(out_c, ";\n");
                }
            }
        }

        em.indent = 0u;
        mb_strbuf_push_cstr(out_c, "}\n\n");
    }

    /* 7b. Static vtable wrappers & vtable definitions for `dyn Trait` */
    for (i = 0u; i < prog->dyn_impl_count; i += 1u) {
        const MbDynImplRec *di = &prog->dyn_impls[i];
        const MbDynTraitRec *dt = &prog->dyn_traits[di->dyn_trait_idx];
        const MbItem *tr = dt->trait_item;
        size_t m;
        for (m = 0u; m < di->method_count; m += 1u) {
            const MbItem *tm = tr->methods[m];
            const MbItem *cfn = (di->method_fn_idxs[m] >= 0) ? prog->fns[di->method_fn_idxs[m]] : NULL;
            size_t a;
            mb_strbuf_push_cstr(out_c, "static ");
            push_c_type(out_c, tm->ret_ty);
            mb_strbuf_push_cstr(out_c, " mb_vwrap_");
            mb_strbuf_push_str(out_c, dt->name);
            mb_strbuf_push_cstr(out_c, "_");
            mb_strbuf_push_str(out_c, di->concrete_c_name);
            mb_strbuf_push_cstr(out_c, "_");
            mb_strbuf_push_str(out_c, tm->name);
            mb_strbuf_push_cstr(out_c, "(void *_data");
            for (a = 0u; a < tm->param_count; a += 1u) {
                MbStrBuf an;
                mb_strbuf_init(&an);
                mb_strbuf_push_cstr(&an, "_a");
                mb_strbuf_push_u64(&an, (uint64_t)a);
                mb_strbuf_push_cstr(out_c, ", ");
                push_c_decl(out_c, tm->params[a].ty, mb_strbuf_as_str(&an));
                mb_strbuf_free(&an);
            }
            mb_strbuf_push_cstr(out_c, ") {\n    ");
            if (cfn != NULL) {
                if (!mb_type_is_unit(tm->ret_ty)) { mb_strbuf_push_cstr(out_c, "return "); }
                push_fn_c_name(out_c, cfn);
                mb_strbuf_push_char(out_c, '(');
                if (cfn->self_kind == MB_SELF_REF) {
                    mb_strbuf_push_cstr(out_c, "(const ");
                    push_c_type(out_c, di->concrete_ty);
                    mb_strbuf_push_cstr(out_c, " *)_data");
                } else if (cfn->self_kind == MB_SELF_REF_MUT) {
                    mb_strbuf_push_cstr(out_c, "(");
                    push_c_type(out_c, di->concrete_ty);
                    mb_strbuf_push_cstr(out_c, " *)_data");
                } else {
                    mb_strbuf_push_cstr(out_c, "(*(");
                    push_c_type(out_c, di->concrete_ty);
                    mb_strbuf_push_cstr(out_c, " *)_data)");
                }
                for (a = 0u; a < tm->param_count; a += 1u) {
                    mb_strbuf_push_cstr(out_c, ", _a");
                    mb_strbuf_push_u64(out_c, (uint64_t)a);
                }
                mb_strbuf_push_cstr(out_c, ");\n");
            } else {
                mb_strbuf_push_cstr(out_c, "(void)_data;\n");
            }
            mb_strbuf_push_cstr(out_c, "}\n");
        }
        mb_strbuf_push_cstr(out_c, "static const MbVtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, " mb_vtable_");
        mb_strbuf_push_str(out_c, dt->name);
        mb_strbuf_push_cstr(out_c, "_for_");
        mb_strbuf_push_str(out_c, di->concrete_c_name);
        mb_strbuf_push_cstr(out_c, " = { ");
        if (di->method_count == 0u) {
            mb_strbuf_push_cstr(out_c, "0u");
        } else {
            for (m = 0u; m < di->method_count; m += 1u) {
                if (m > 0u) { mb_strbuf_push_cstr(out_c, ", "); }
                mb_strbuf_push_cstr(out_c, "mb_vwrap_");
                mb_strbuf_push_str(out_c, dt->name);
                mb_strbuf_push_cstr(out_c, "_");
                mb_strbuf_push_str(out_c, di->concrete_c_name);
                mb_strbuf_push_cstr(out_c, "_");
                mb_strbuf_push_str(out_c, tr->methods[m]->name);
            }
        }
        mb_strbuf_push_cstr(out_c, " };\n\n");
    }

    /* 8. C entry point wrapper (or deterministic lib helper-ref anchor to silence -Wunused-function) */
    if (is_lib) {
        bool has_any_ref = (prog->fn_count > 0u || prog->enum_count > 0u ||
                            prog->const_count > 0u || prog->static_count > 0u);
        if (!has_any_ref) {
            mb_strbuf_push_cstr(out_c, "typedef int mb_empty_tu_ok;\n");
        } else {
            uint64_t h = UINT64_C(14695981039346656037);
            size_t j;
            for (i = 0u; i < prog->fn_count; i += 1u) {
                for (j = 0u; j < prog->fns[i]->name.len; j += 1u) {
                    h ^= (uint64_t)(unsigned char)prog->fns[i]->name.ptr[j];
                    h *= UINT64_C(1099511628211);
                }
            }
            for (i = 0u; i < prog->struct_count; i += 1u) {
                for (j = 0u; j < prog->structs[i]->name.len; j += 1u) {
                    h ^= (uint64_t)(unsigned char)prog->structs[i]->name.ptr[j];
                    h *= UINT64_C(1099511628211);
                }
            }
            for (i = 0u; i < prog->enum_count; i += 1u) {
                for (j = 0u; j < prog->enums[i]->name.len; j += 1u) {
                    h ^= (uint64_t)(unsigned char)prog->enums[i]->name.ptr[j];
                    h *= UINT64_C(1099511628211);
                }
            }
            for (i = 0u; i < prog->const_count; i += 1u) {
                for (j = 0u; j < prog->consts[i]->name.len; j += 1u) {
                    h ^= (uint64_t)(unsigned char)prog->consts[i]->name.ptr[j];
                    h *= UINT64_C(1099511628211);
                }
            }
            mb_strbuf_push_cstr(out_c, "void mb_lib_keep_");
            mb_strbuf_push_u64(out_c, h);
            mb_strbuf_push_cstr(out_c, "(void);\nvoid mb_lib_keep_");
            mb_strbuf_push_u64(out_c, h);
            mb_strbuf_push_cstr(out_c, "(void) {\n");
            for (i = 0u; i < prog->enum_count; i += 1u) {
                const MbItem *en = prog->enums[i];
                for (j = 0u; j < en->variant_count; j += 1u) {
                    mb_strbuf_push_cstr(out_c, "    (void)&");
                    mb_strbuf_push_str(out_c, en->name);
                    mb_strbuf_push_cstr(out_c, "__make_");
                    mb_strbuf_push_str(out_c, en->variants[j].name);
                    mb_strbuf_push_cstr(out_c, ";\n");
                }
            }
            for (i = 0u; i < prog->const_count; i += 1u) {
                if (prog->consts[i]->is_anon_const || prog->consts[i]->const_val == NULL ||
                    mb_type_is_unit(prog->consts[i]->const_ty)) { continue; }
                mb_strbuf_push_cstr(out_c, "    (void)");
                mb_strbuf_push_str(out_c, prog->consts[i]->name);
                mb_strbuf_push_cstr(out_c, ";\n");
            }
            for (i = 0u; i < prog->static_count; i += 1u) {
                mb_strbuf_push_cstr(out_c, "    (void)");
                mb_strbuf_push_str(out_c, prog->statics[i]->name);
                mb_strbuf_push_cstr(out_c, ";\n");
            }
            for (i = 0u; i < prog->fn_count; i += 1u) {
                if (prog->fns[i]->is_extern_c || prog->fns[i]->body == NULL) { continue; }
                mb_strbuf_push_cstr(out_c, "    (void)&");
                push_fn_c_name(out_c, prog->fns[i]);
                mb_strbuf_push_cstr(out_c, ";\n");
            }
            mb_strbuf_push_cstr(out_c, "}\n");
        }
    } else if (prog->main_fn_idx >= 0) {
        const MbItem *mfn = prog->fns[prog->main_fn_idx];
        size_t j;
        mb_strbuf_push_cstr(out_c, "int main(void) {\n");
        for (i = 0u; i < prog->enum_count; i += 1u) {
            const MbItem *en = prog->enums[i];
            for (j = 0u; j < en->variant_count; j += 1u) {
                mb_strbuf_push_cstr(out_c, "    (void)&");
                mb_strbuf_push_str(out_c, en->name);
                mb_strbuf_push_cstr(out_c, "__make_");
                mb_strbuf_push_str(out_c, en->variants[j].name);
                mb_strbuf_push_cstr(out_c, ";\n");
            }
        }
        for (i = 0u; i < prog->const_count; i += 1u) {
            if (prog->consts[i]->is_anon_const || prog->consts[i]->const_val == NULL ||
                mb_type_is_unit(prog->consts[i]->const_ty)) {
                continue;
            }
            mb_strbuf_push_cstr(out_c, "    (void)");
            mb_strbuf_push_str(out_c, prog->consts[i]->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        for (i = 0u; i < prog->static_count; i += 1u) {
            mb_strbuf_push_cstr(out_c, "    (void)");
            mb_strbuf_push_str(out_c, prog->statics[i]->name);
            mb_strbuf_push_cstr(out_c, ";\n");
        }
        for (i = 0u; i < prog->fn_count; i += 1u) {
            if (prog->fns[i]->is_extern_c || prog->fns[i]->body == NULL) { continue; }
            mb_strbuf_push_cstr(out_c, "    (void)&");
            push_fn_c_name(out_c, prog->fns[i]);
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
