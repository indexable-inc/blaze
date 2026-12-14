#include "clone.h"

#include <string.h>

static const MbType *subst_lookup(const MbSubst *s, MbStr name) {
    size_t i;
    if (s == NULL) {
        return NULL;
    }
    for (i = 0u; i < s->count; i += 1u) {
        if (mb_str_eq(s->names[i], name)) {
            return s->tys[i];
        }
    }
    return NULL;
}

static const char *prim_mangle_name(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_UNIT:  return "unit";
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
        case MB_PRIM_STR:   return "str";
        case MB_PRIM_NEVER: return "never";
        case MB_PRIM_NONE:  return "unit";
    }
    return "unit";
}

/* Primitive and reference-to-primitive spellings are self-delimiting. Keep
 * fnptr_ref_unit_ret_ref_unit as used by the Stage-1 harness. Other type
 * names can contain separators such as _ret_, so frame them by byte length. */
static void mangle_type_part(MbStrBuf *sb, const MbType *ty) {
    const MbType *base = ty;
    MbStrBuf part;
    while (base != NULL && base->kind == MB_TY_REF) {
        base = base->inner;
    }
    if (base == NULL || base->kind == MB_TY_PRIM) {
        mb_mangle_type_into(sb, ty);
        return;
    }
    mb_strbuf_init(&part);
    mb_mangle_type_into(&part, ty);
    mb_strbuf_push_u64(sb, (uint64_t)part.len);
    mb_strbuf_push_char(sb, '_');
    mb_strbuf_push_str(sb, mb_strbuf_as_str(&part));
    mb_strbuf_free(&part);
}

void mb_mangle_type_into(MbStrBuf *sb, const MbType *ty) {
    size_t i;
    if (ty == NULL) {
        mb_strbuf_push_cstr(sb, "unit");
        return;
    }
    switch (ty->kind) {
        case MB_TY_INFER:
            mb_strbuf_push_char(sb, '_');
            return;
        case MB_TY_PRIM:
            mb_strbuf_push_cstr(sb, prim_mangle_name(ty->prim));
            return;
        case MB_TY_NAMED:
            /* Preserve the Stage-1 signature spelling. The first signature
             * part cannot be "named" (primitive, reference, length or ret).
             * Escape even user names that already start with fnptr_named_. */
            if (ty->name.ptr != NULL && ty->name.len >= 6u &&
                memcmp(ty->name.ptr, "fnptr_", 6u) == 0) {
                mb_strbuf_push_cstr(sb, "fnptr_named_");
            }
            mb_strbuf_push_str(sb, ty->name);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_cstr(sb, "__");
                mb_mangle_type_into(sb, ty->type_args[i]);
            }
            return;
        case MB_TY_TYPE_PARAM:
            mb_strbuf_push_str(sb, ty->name);
            return;
        case MB_TY_CONST_VAL:
            if (ty->const_is_bool) {
                mb_strbuf_push_cstr(sb, ty->array_len != 0u ? "ctrue" : "cfalse");
            } else {
                mb_strbuf_push_char(sb, 'c');
                mb_strbuf_push_u64(sb, ty->array_len);
            }
            return;
        case MB_TY_REF:
            if (ty->inner != NULL && ty->inner->kind == MB_TY_SLICE && ty->inner->is_unsized_slice) {
                mb_strbuf_push_cstr(sb, ty->is_mut ? "mutslice_" : "slice_");
                mb_mangle_type_into(sb, ty->inner->inner);
                return;
            }
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mutref_" : "ref_");
            mb_mangle_type_into(sb, ty->inner);
            return;
        case MB_TY_RAW_PTR:
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mptr_" : "cptr_");
            mb_mangle_type_into(sb, ty->inner);
            return;
        case MB_TY_SLICE:
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mutslice_" : "slice_");
            mb_mangle_type_into(sb, ty->inner);
            return;
        case MB_TY_ARRAY:
            mb_strbuf_push_cstr(sb, "arr");
            mb_strbuf_push_u64(sb, ty->array_len);
            mb_strbuf_push_char(sb, '_');
            mb_mangle_type_into(sb, ty->inner);
            return;
        case MB_TY_TUPLE:
            mb_strbuf_push_cstr(sb, "MbTuple");
            mb_strbuf_push_u64(sb, (uint64_t)ty->type_arg_count);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_cstr(sb, "__");
                mb_mangle_type_into(sb, ty->type_args[i]);
            }
            return;
        case MB_TY_ASSOC_PROJ:
            mb_strbuf_push_cstr(sb, "assoc_");
            mangle_type_part(sb, ty->inner);
            mb_strbuf_push_cstr(sb, "__trait");
            mb_strbuf_push_u64(sb, (uint64_t)ty->path_seg_count);
            for (i = 0u; i < ty->path_seg_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_strbuf_push_u64(sb, (uint64_t)ty->path_segs[i].len);
                mb_strbuf_push_char(sb, '_');
                mb_strbuf_push_str(sb, ty->path_segs[i]);
            }
            mb_strbuf_push_cstr(sb, "__");
            mb_strbuf_push_u64(sb, (uint64_t)ty->name.len);
            mb_strbuf_push_char(sb, '_');
            mb_strbuf_push_str(sb, ty->name);
            if (ty->projection_trait_arg_count > 0u) {
                mb_strbuf_push_cstr(sb, "__trait_args");
                mb_strbuf_push_u64(sb, (uint64_t)ty->projection_trait_arg_count);
                for (i = 0u; i < ty->projection_trait_arg_count; i += 1u) {
                    mb_strbuf_push_cstr(sb, "__");
                    mangle_type_part(sb, ty->projection_trait_args[i]);
                }
            }
            if (ty->type_arg_count > 0u) {
                mb_strbuf_push_cstr(sb, "__assoc_args");
                mb_strbuf_push_u64(sb, (uint64_t)ty->type_arg_count);
                for (i = 0u; i < ty->type_arg_count; i += 1u) {
                    mb_strbuf_push_cstr(sb, "__");
                    mangle_type_part(sb, ty->type_args[i]);
                }
            }
            return;
        case MB_TY_IMPL_TRAIT:
            mb_strbuf_push_cstr(sb, "impl_");
            mb_strbuf_push_str(sb, ty->name);
            return;
        case MB_TY_DYN_TRAIT:
            mb_strbuf_push_cstr(sb, "dyn_");
            mb_strbuf_push_str(sb, ty->name);
            return;
        case MB_TY_FN_PTR:
            mb_strbuf_push_cstr(sb, "fnptr");
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mangle_type_part(sb, ty->type_args[i]);
            }
            mb_strbuf_push_cstr(sb, "_ret_");
            mangle_type_part(sb, ty->inner);
            return;
    }
}

MbStr mb_mangle_inst_name(MbArena *arena, MbStr base, MbType *const *args, size_t arg_count) {
    MbStrBuf sb;
    MbStr res;
    size_t i;
    if (arg_count == 0u) {
        return base;
    }
    mb_strbuf_init(&sb);
    mb_strbuf_push_str(&sb, base);
    for (i = 0u; i < arg_count; i += 1u) {
        mb_strbuf_push_cstr(&sb, "__");
        mb_mangle_type_into(&sb, args[i]);
    }
    res = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

static MbStr *clone_segs_subst(MbArena *arena, const MbStr *segs, size_t count, const MbSubst *s);

static MbType **clone_type_args(MbArena *arena, MbType *const *args, size_t count, const MbSubst *s) {
    MbType **out = (MbType **)mb_arena_alloc_array(arena, count, sizeof(MbType *), 8u);
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        out[i] = mb_clone_type_subst(arena, args[i], s);
    }
    return out;
}

static MbTraitBound *clone_bounds_subst(MbArena *arena, const MbTraitBound *bounds,
                                       size_t count, const MbSubst *s) {
    MbTraitBound *out;
    size_t i;
    if (count == 0u) { return NULL; }
    out = (MbTraitBound *)mb_arena_alloc_array(arena, count, sizeof(*out), 8u);
    for (i = 0u; i < count; i += 1u) {
        out[i] = bounds[i];
        if (bounds[i].type_arg_count > 0u) {
            out[i].type_args = clone_type_args(arena, bounds[i].type_args,
                                               bounds[i].type_arg_count, s);
        }
        out[i].fn_ty = mb_clone_type_subst(arena, bounds[i].fn_ty, s);
    }
    return out;
}

static void clone_generic_subst(MbArena *arena, MbGenericParam *out,
                                const MbGenericParam *param, const MbSubst *s) {
    *out = *param;
    out->bounds = clone_bounds_subst(arena, param->bounds, param->bound_count, s);
    out->const_ty = mb_clone_type_subst(arena, param->const_ty, s);
    out->default_ty = mb_clone_type_subst(arena, param->default_ty, s);
    out->default_const_expr = mb_clone_expr_subst(arena, param->default_const_expr, s);
}

MbGenericParam *mb_clone_generics_subst(MbArena *arena, const MbGenericParam *params,
                                       size_t count, const MbSubst *s) {
    MbGenericParam *out;
    size_t i;
    if (count == 0u) { return NULL; }
    out = (MbGenericParam *)mb_arena_alloc_array(arena, count, sizeof(*out), 8u);
    for (i = 0u; i < count; i += 1u) {
        clone_generic_subst(arena, &out[i], &params[i], s);
    }
    return out;
}

MbType *mb_clone_type_subst(MbArena *arena, const MbType *ty, const MbSubst *s) {
    MbType *out;
    size_t i;
    if (ty == NULL) {
        return NULL;
    }

    if (s != NULL && ty->kind == MB_TY_NAMED && ty->path_seg_count > 1u) {
        MbStrBuf qsb;
        mb_strbuf_init(&qsb);
        mb_strbuf_push_str(&qsb, ty->path_segs[0]);
        mb_strbuf_push_cstr(&qsb, "::");
        mb_strbuf_push_str(&qsb, ty->path_segs[1]);
        const MbType *projection = subst_lookup(s, mb_strbuf_as_str(&qsb));
        mb_strbuf_free(&qsb);

        const MbType *rep = subst_lookup(s, ty->path_segs[0]);
        bool use_projection = projection != NULL &&
            (ty->path_seg_count > 2u || ty->type_arg_count == 0u || projection->kind == MB_TY_ASSOC_PROJ);
        if (use_projection || rep != NULL) {
            size_t first_segment = use_projection ? 2u : 1u;
            out = mb_clone_type_subst(arena, use_projection ? projection : rep, NULL);
            if (use_projection) { out->span = ty->span; }
            for (i = first_segment; i < ty->path_seg_count; i += 1u) {
                MbType *proj = (MbType *)mb_arena_alloc(arena, sizeof(MbType), 8u);
                *proj = (MbType){
                    .kind = MB_TY_ASSOC_PROJ,
                    .span = ty->span,
                    .name = ty->path_segs[i],
                    .inner = out,
                    .resolved_sym_idx = -1,
                    .closure_id = -1,
                    .dyn_trait_idx = -1
                };
                out = proj;
            }
            if (ty->type_arg_count > 0u) {
                out->type_args = clone_type_args(arena, ty->type_args, ty->type_arg_count, s);
                out->type_arg_count = ty->type_arg_count;
            }
            out->assoc_binding_name = ty->assoc_binding_name;
            return out;
        }
    }
    if ((ty->kind == MB_TY_TYPE_PARAM) ||
        (ty->kind == MB_TY_IMPL_TRAIT) ||
        (ty->kind == MB_TY_NAMED && ty->path_seg_count <= 1u && ty->type_arg_count == 0u)) {
        const MbType *rep = subst_lookup(s, ty->name);
        if (rep != NULL) {
            out = mb_clone_type_subst(arena, rep, NULL);
            out->assoc_binding_name = ty->assoc_binding_name;
            return out;
        }
    }

    out = (MbType *)mb_arena_alloc(arena, sizeof(MbType), 8u);
    *out = *ty;
    out->resolved_sym_idx = ty->resolved_sym_idx;

    if (ty->path_seg_count > 0u) {
        out->path_segs = clone_segs_subst(arena, ty->path_segs, ty->path_seg_count, s);
    }
    if (ty->type_arg_count > 0u) {
        out->type_args = clone_type_args(arena, ty->type_args, ty->type_arg_count, s);
    }
    if (ty->projection_context == NULL && ty->projection_trait_arg_count > 0u) {
        out->projection_trait_args = clone_type_args(arena, ty->projection_trait_args, ty->projection_trait_arg_count, s);
    }
    if (ty->inner != NULL) {
        out->inner = mb_clone_type_subst(arena, ty->inner, s);
        /* Collapse `&N` where `N: ?Sized` substituted to `[T]` (represented as MB_TY_SLICE) */
        if (s != NULL && ty->kind == MB_TY_REF &&
            (ty->inner->kind == MB_TY_TYPE_PARAM || ty->inner->kind == MB_TY_NAMED) &&
            out->inner != NULL && out->inner->kind == MB_TY_SLICE &&
            out->inner->is_unsized_slice) {
            out->inner->is_mut = ty->is_mut;
            out->inner->assoc_binding_name = ty->assoc_binding_name;
            out->inner->is_unsized_slice = false;
            return out->inner;
        }
    }
    if (ty->array_len_expr != NULL) {
        out->array_len_expr = mb_clone_expr_subst(arena, ty->array_len_expr, s);
    }
    if (s != NULL && ty->kind == MB_TY_ARRAY && ty->array_len_const.len > 0u) {
        const MbType *rep = subst_lookup(s, ty->array_len_const);
        if (rep != NULL && rep->kind == MB_TY_CONST_VAL) {
            out->array_len = rep->array_len;
            out->array_len_const = mb_str_empty();
        }
    }
    if (s != NULL) {
        /* Force re-resolution if any generic arg or named type changed */
        if (ty->kind == MB_TY_NAMED && ty->type_arg_count > 0u) {
            out->resolved_sym_idx = -1;
        }
    }
    return out;
}

static MbStr *clone_segs_subst(MbArena *arena, const MbStr *segs, size_t count, const MbSubst *s) {
    MbStr *out;
    if (count == 0u) {
        return NULL;
    }
    out = (MbStr *)mb_arena_alloc_array(arena, count, sizeof(MbStr), 8u);
    memcpy(out, segs, count * sizeof(MbStr));
    if (s != NULL) {
        const MbType *rep = subst_lookup(s, out[0]);
        if (rep != NULL) {
            if (rep->kind == MB_TY_NAMED) {
                out[0] = rep->name;
            } else if (rep->kind == MB_TY_PRIM) {
                out[0] = mb_str_from_cstr(prim_mangle_name(rep->prim));
            }
        }
    }
    return out;
}

MbPat *mb_clone_pat_subst(MbArena *arena, const MbPat *pat, const MbSubst *s) {
    MbPat *out;
    size_t i;
    if (pat == NULL) {
        return NULL;
    }
    out = (MbPat *)mb_arena_alloc(arena, sizeof(MbPat), 8u);
    /* The syntax prefix includes both range literal suffixes. */
    memcpy(out, pat, offsetof(MbPat, resolved_enum_idx));
    out->resolved_enum_idx = -1;
    out->resolved_variant_idx = -1;
    out->resolved_struct_idx = -1;
    out->resolved_bind_tys = NULL;
    out->resolved_ident_ty = NULL;
    out->resolved_pat_ty = NULL;
    out->range_start_path = mb_clone_expr_subst(arena, pat->range_start_path, s);
    out->range_end_path = mb_clone_expr_subst(arena, pat->range_end_path, s);

    if (pat->inner != NULL) {
        out->inner = mb_clone_pat_subst(arena, pat->inner, s);
    }
    if (pat->sub_pat_count > 0u) {
        out->sub_pats = (MbPat **)mb_arena_alloc_array(arena, pat->sub_pat_count, sizeof(MbPat *), 8u);
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            out->sub_pats[i] = mb_clone_pat_subst(arena, pat->sub_pats[i], s);
        }
    }
    if (pat->path_seg_count > 0u) {
        out->path_segs = clone_segs_subst(arena, pat->path_segs, pat->path_seg_count, s);
    }
    if (pat->range_end_seg_count > 0u) {
        out->range_end_segs = clone_segs_subst(arena, pat->range_end_segs, pat->range_end_seg_count, s);
    }
    if (pat->tuple_bind_count > 0u) {
        out->tuple_binds = (MbStr *)mb_arena_alloc_array(arena, pat->tuple_bind_count, sizeof(MbStr), 8u);
        memcpy(out->tuple_binds, pat->tuple_binds, pat->tuple_bind_count * sizeof(MbStr));
    }
    if (pat->field_pat_count > 0u) {
        out->field_pats = (MbFieldPat *)mb_arena_alloc_array(arena, pat->field_pat_count, sizeof(MbFieldPat), 8u);
        for (i = 0u; i < pat->field_pat_count; i += 1u) {
            out->field_pats[i] = pat->field_pats[i];
            if (pat->field_pats[i].pat != NULL) {
                out->field_pats[i].pat = mb_clone_pat_subst(arena, pat->field_pats[i].pat, s);
            }
        }
    }
    return out;
}

static MbItem *mb_clone_item_subst_impl(MbArena *arena, const MbItem *it, const MbSubst *s, bool preserve_generics);

MbStmt *mb_clone_stmt_subst(MbArena *arena, const MbStmt *st, const MbSubst *s) {
    MbStmt *out;
    if (st == NULL) {
        return NULL;
    }
    out = (MbStmt *)mb_arena_alloc(arena, sizeof(MbStmt), 8u);
    *out = *st;
    out->resolved_ty = NULL;
    out->resolved_drop_with = NULL;
    out->resolved_c_name = mb_str_empty();
    if (st->pat != NULL) {
        out->pat = mb_clone_pat_subst(arena, st->pat, s);
    }
    if (st->ty != NULL) {
        out->ty = mb_clone_type_subst(arena, st->ty, s);
    }
    if (st->init != NULL) {
        out->init = mb_clone_expr_subst(arena, st->init, s);
    }
    if (st->else_branch != NULL) {
        out->else_branch = mb_clone_expr_subst(arena, st->else_branch, s);
    }
    if (st->expr != NULL) {
        out->expr = mb_clone_expr_subst(arena, st->expr, s);
    }
    if (st->item != NULL) {
        out->item = mb_clone_item_subst_impl(arena, st->item, s, true);
    }
    return out;
}

static MbUsingParam *clone_usings(MbArena *arena, const MbUsingParam *params,
                                  size_t count, const MbSubst *s) {
    MbUsingParam *out = mb_arena_alloc_array(arena, count, sizeof(*out), 8u);
    for (size_t i = 0u; i < count; ++i) {
        out[i] = params[i];
        out[i].resolved_c_name = mb_str_empty();
        out[i].ty = mb_clone_type_subst(arena, params[i].ty, s);
    }
    return out;
}

MbExpr *mb_clone_expr_subst(MbArena *arena, const MbExpr *e, const MbSubst *s) {
    MbExpr *out;
    size_t i;
    if (e == NULL) {
        return NULL;
    }
    out = (MbExpr *)mb_arena_alloc(arena, sizeof(MbExpr), 8u);
    /* Only copy syntax. The zeroed resolver suffix owns specialization-specific
     * plans, including hidden arguments, closure captures and local aliases. */
    memcpy(out, e, offsetof(MbExpr, resolved_ty));
    out->resolved_fn_idx = -1;
    out->resolved_alt_fn_idx = -1;
    out->resolved_struct_idx = -1;
    out->resolved_enum_idx = -1;
    out->resolved_variant_idx = -1;
    out->resolved_closure_id = -1;
    out->resolved_closure_call_id = -1;
    out->resolved_try_ret_enum_idx = -1;
    out->resolved_const_item_idx = -1;

    if (s != NULL && e->kind == MB_EXPR_IDENT) {
        const MbType *rep = subst_lookup(s, e->name);
        if (rep != NULL && rep->kind == MB_TY_CONST_VAL) {
            if (rep->const_is_bool) {
                out->kind = MB_EXPR_BOOL;
                out->bool_val = (rep->array_len != 0u);
            } else if (rep->prim == MB_PRIM_CHAR) {
                out->kind = MB_EXPR_CHAR;
                out->char_val = (uint32_t)rep->array_len;
                out->int_suffix = MB_PRIM_CHAR;
            } else {
                out->kind = MB_EXPR_INT;
                out->int_val = rep->array_len;
                out->int_val_hi = 0u;
                out->int_suffix = (rep->prim != MB_PRIM_NONE) ? rep->prim : MB_PRIM_USIZE;
            }
            return out;
        }
    }

    if (e->path_seg_count > 0u) {
        out->path_segs = clone_segs_subst(arena, e->path_segs, e->path_seg_count, s);
        if (e->kind == MB_EXPR_PATH && e->path_seg_count == 2u && e->cast_ty == NULL) {
            const MbType *rep = subst_lookup(s, e->path_segs[0]);
            if (rep != NULL && rep->kind != MB_TY_TYPE_PARAM &&
                rep->kind != MB_TY_INFER && rep->kind != MB_TY_CONST_VAL) {
                out->cast_ty = mb_clone_type_subst(arena, rep, NULL);
                out->name = e->path_segs[0];
            }
        }
    }
    if (e->type_arg_count > 0u) {
        out->type_args = (MbType **)mb_arena_alloc_array(arena, e->type_arg_count, sizeof(MbType *), 8u);
        for (i = 0u; i < e->type_arg_count; i += 1u) {
            out->type_args[i] = mb_clone_type_subst(arena, e->type_args[i], s);
        }
    }
    if (e->path_qualifier_type_arg_count > 0u) {
        out->path_qualifier_type_args = (MbType **)mb_arena_alloc_array(
            arena, e->path_qualifier_type_arg_count, sizeof(MbType *), 8u);
        for (i = 0u; i < e->path_qualifier_type_arg_count; i += 1u) {
            out->path_qualifier_type_args[i] = mb_clone_type_subst(arena, e->path_qualifier_type_args[i], s);
        }
    }
    if (e->lhs != NULL) { out->lhs = mb_clone_expr_subst(arena, e->lhs, s); }
    if (e->rhs != NULL) { out->rhs = mb_clone_expr_subst(arena, e->rhs, s); }
    if (e->repeat_count_expr != NULL) { out->repeat_count_expr = mb_clone_expr_subst(arena, e->repeat_count_expr, s); }
    if (e->cast_ty != NULL) { out->cast_ty = mb_clone_type_subst(arena, e->cast_ty, s); }
    if (e->qual_trait_ty != NULL) { out->qual_trait_ty = mb_clone_type_subst(arena, e->qual_trait_ty, s); }
    if (e->callee != NULL) { out->callee = mb_clone_expr_subst(arena, e->callee, s); }
    if (e->arg_count > 0u) {
        out->args = (MbExpr **)mb_arena_alloc_array(arena, e->arg_count, sizeof(MbExpr *), 8u);
        for (i = 0u; i < e->arg_count; i += 1u) {
            out->args[i] = mb_clone_expr_subst(arena, e->args[i], s);
        }
    }
    if (e->field_count > 0u) {
        out->fields = (MbFieldInit *)mb_arena_alloc_array(arena, e->field_count, sizeof(MbFieldInit), 8u);
        for (i = 0u; i < e->field_count; i += 1u) {
            out->fields[i] = e->fields[i];
            out->fields[i].value = mb_clone_expr_subst(arena, e->fields[i].value, s);
        }
    }
    if (e->struct_base != NULL) { out->struct_base = mb_clone_expr_subst(arena, e->struct_base, s); }
    if (e->elem_count > 0u) {
        out->elems = (MbExpr **)mb_arena_alloc_array(arena, e->elem_count, sizeof(MbExpr *), 8u);
        for (i = 0u; i < e->elem_count; i += 1u) {
            out->elems[i] = mb_clone_expr_subst(arena, e->elems[i], s);
        }
    }
    if (e->stmt_count > 0u) {
        out->stmts = (MbStmt **)mb_arena_alloc_array(arena, e->stmt_count, sizeof(MbStmt *), 8u);
        for (i = 0u; i < e->stmt_count; i += 1u) {
            out->stmts[i] = mb_clone_stmt_subst(arena, e->stmts[i], s);
        }
    }
    if (e->tail != NULL) { out->tail = mb_clone_expr_subst(arena, e->tail, s); }
    if (e->cond != NULL) { out->cond = mb_clone_expr_subst(arena, e->cond, s); }
    if (e->let_pat != NULL) { out->let_pat = mb_clone_pat_subst(arena, e->let_pat, s); }
    if (e->let_scrut != NULL) { out->let_scrut = mb_clone_expr_subst(arena, e->let_scrut, s); }
    if (e->let_guard != NULL) { out->let_guard = mb_clone_expr_subst(arena, e->let_guard, s); }
    if (e->then_branch != NULL) { out->then_branch = mb_clone_expr_subst(arena, e->then_branch, s); }
    if (e->else_branch != NULL) { out->else_branch = mb_clone_expr_subst(arena, e->else_branch, s); }
    if (e->for_pat != NULL) { out->for_pat = mb_clone_pat_subst(arena, e->for_pat, s); }
    if (e->arm_count > 0u) {
        out->arms = (MbMatchArm *)mb_arena_alloc_array(arena, e->arm_count, sizeof(MbMatchArm), 8u);
        for (i = 0u; i < e->arm_count; i += 1u) {
            out->arms[i] = e->arms[i];
            out->arms[i].pat = mb_clone_pat_subst(arena, e->arms[i].pat, s);
            if (e->arms[i].guard_pat != NULL) {
                out->arms[i].guard_pat = mb_clone_pat_subst(arena, e->arms[i].guard_pat, s);
            }
            if (e->arms[i].guard_scrut != NULL) {
                out->arms[i].guard_scrut = mb_clone_expr_subst(arena, e->arms[i].guard_scrut, s);
            }
            if (e->arms[i].guard != NULL) {
                out->arms[i].guard = mb_clone_expr_subst(arena, e->arms[i].guard, s);
            }
            out->arms[i].body = mb_clone_expr_subst(arena, e->arms[i].body, s);
        }
    }
    if (e->closure_param_count > 0u) {
        out->closure_params = (MbParam *)mb_arena_alloc_array(arena, e->closure_param_count, sizeof(MbParam), 8u);
        for (i = 0u; i < e->closure_param_count; i += 1u) {
            out->closure_params[i] = e->closure_params[i];
            out->closure_params[i].resolved_drop_with = NULL;
            if (e->closure_params[i].ty != NULL) {
                out->closure_params[i].ty = mb_clone_type_subst(arena, e->closure_params[i].ty, s);
            }
        }
    }
    out->closure_usings = clone_usings(arena, e->closure_usings, e->closure_using_count, s);
    if (e->closure_ret_ty != NULL) {
        out->closure_ret_ty = mb_clone_type_subst(arena, e->closure_ret_ty, s);
    }
    return out;
}

static MbItem *mb_clone_item_subst_impl(MbArena *arena, const MbItem *it, const MbSubst *s, bool preserve_generics) {
    MbItem *out;
    MbSubst filtered;
    const MbSubst *use_s = s;
    size_t i;
    if (it == NULL) {
        return NULL;
    }
    out = (MbItem *)mb_arena_alloc(arena, sizeof(MbItem), 8u);
    *out = *it;
    out->drop_needed = false;
    out->drop_method = NULL;
    out->resolved_self_drop_with = NULL;
    out->has_resolved_const_int = false;
    out->resolved_const_cval = NULL;
    if (preserve_generics && it->generic_count > 0u) {
        out->generics = (MbGenericParam *)mb_arena_alloc_array(arena, it->generic_count, sizeof(MbGenericParam), 8u);
        out->generic_count = it->generic_count;
        if (s != NULL && s->count > 0u) {
            MbStr *fnames = (MbStr *)mb_arena_alloc_array(arena, s->count, sizeof(MbStr), 8u);
            MbType **ftys = (MbType **)mb_arena_alloc_array(arena, s->count, sizeof(MbType *), 8u);
            size_t fc = 0u;
            for (i = 0u; i < s->count; i += 1u) {
                size_t g;
                bool shadowed = false;
                for (g = 0u; g < it->generic_count; g += 1u) {
                    MbStr generic = it->generics[g].name;
                    MbStr name = s->names[i];
                    if (mb_str_eq(name, generic) ||
                        (name.ptr != NULL && name.len >= 2u && generic.len <= name.len - 2u &&
                         mb_str_eq((MbStr){name.ptr, generic.len}, generic) &&
                         name.ptr[generic.len] == ':' && name.ptr[generic.len + 1u] == ':')) {
                        shadowed = true;
                        break;
                    }
                }
                if (!shadowed) {
                    fnames[fc] = s->names[i];
                    ftys[fc] = s->tys[i];
                    fc += 1u;
                }
            }
            filtered.names = fnames;
            filtered.tys = ftys;
            filtered.count = fc;
            use_s = (fc > 0u) ? &filtered : NULL;
        }
        for (i = 0u; i < it->generic_count; i += 1u) {
            clone_generic_subst(arena, &out->generics[i], &it->generics[i], use_s);
        }
    } else {
        out->generics = NULL;
        out->generic_count = 0u;
        for (i = 0u; i < it->generic_count; i += 1u) {
            const MbGenericParam *param = &it->generics[i];
            if (subst_lookup(use_s, param->name) != NULL) { continue; }
            if (out->generics == NULL) {
                out->generics = (MbGenericParam *)mb_arena_alloc_array(
                    arena, it->generic_count - i, sizeof(*out->generics), 8u);
            }
            clone_generic_subst(arena, &out->generics[out->generic_count], param, use_s);
            out->generic_count += 1u;
        }
    }
    out->outer_where_params = mb_clone_generics_subst(arena, it->outer_where_params,
                                                      it->outer_where_param_count, use_s);
    s = use_s;

    if (it->field_count > 0u) {
        out->fields = (MbFieldDecl *)mb_arena_alloc_array(arena, it->field_count, sizeof(MbFieldDecl), 8u);
        for (i = 0u; i < it->field_count; i += 1u) {
            out->fields[i] = it->fields[i];
            out->fields[i].ty = mb_clone_type_subst(arena, it->fields[i].ty, s);
            out->fields[i].default_expr = mb_clone_expr_subst(arena, it->fields[i].default_expr, s);
        }
    }
    if (it->variant_count > 0u) {
        out->variants = (MbVariantDecl *)mb_arena_alloc_array(arena, it->variant_count, sizeof(MbVariantDecl), 8u);
        for (i = 0u; i < it->variant_count; i += 1u) {
            const MbVariantDecl *src = &it->variants[i];
            MbVariantDecl *dst = &out->variants[i];
            size_t k;
            *dst = *src;
            dst->discriminant = mb_clone_expr_subst(arena, src->discriminant, s);
            if (src->tuple_count > 0u) {
                dst->tuple_tys = (MbType **)mb_arena_alloc_array(arena, src->tuple_count, sizeof(MbType *), 8u);
                for (k = 0u; k < src->tuple_count; k += 1u) {
                    dst->tuple_tys[k] = mb_clone_type_subst(arena, src->tuple_tys[k], s);
                }
            }
            if (src->field_count > 0u) {
                dst->fields = (MbFieldDecl *)mb_arena_alloc_array(arena, src->field_count, sizeof(MbFieldDecl), 8u);
                for (k = 0u; k < src->field_count; k += 1u) {
                    dst->fields[k] = src->fields[k];
                    dst->fields[k].ty = mb_clone_type_subst(arena, src->fields[k].ty, s);
                    dst->fields[k].default_expr = mb_clone_expr_subst(arena, src->fields[k].default_expr, s);
                }
            }
        }
    }
    if (it->param_count > 0u) {
        out->params = (MbParam *)mb_arena_alloc_array(arena, it->param_count, sizeof(MbParam), 8u);
        for (i = 0u; i < it->param_count; i += 1u) {
            out->params[i] = it->params[i];
            out->params[i].resolved_drop_with = NULL;
            out->params[i].ty = mb_clone_type_subst(arena, it->params[i].ty, s);
        }
    }
    out->usings = clone_usings(arena, it->usings, it->using_count, s);
    if (it->ret_ty != NULL) {
        out->ret_ty = mb_clone_type_subst(arena, it->ret_ty, s);
    }
    if (it->body != NULL) {
        out->body = mb_clone_expr_subst(arena, it->body, s);
    }
    if (it->alias_ty != NULL) {
        out->alias_ty = mb_clone_type_subst(arena, it->alias_ty, s);
    }
    if (it->impl_target_ty != NULL) {
        out->impl_target_ty = mb_clone_type_subst(arena, it->impl_target_ty, s);
    }
    if (it->trait_ty != NULL) { out->trait_ty = mb_clone_type_subst(arena, it->trait_ty, s); }
    /* Block-local impls and traits keep their own method generic binders. */
    if (it->method_count > 0u) {
        out->methods = mb_arena_alloc_array(arena, it->method_count, sizeof(*out->methods), 8u);
        for (i = 0u; i < it->method_count; ++i) {
            out->methods[i] = mb_clone_item_subst_impl(arena, it->methods[i], s, true);
        }
    }
    if (it->mod_item_count > 0u) {
        out->mod_items = mb_arena_alloc_array(arena, it->mod_item_count, sizeof(*out->mod_items), 8u);
        for (i = 0u; i < it->mod_item_count; ++i) {
            out->mod_items[i] = mb_clone_item_subst_impl(arena, it->mod_items[i], s, true);
        }
    }
    if (it->assoc_type_count > 0u) {
        out->assoc_types = (MbAssocType *)mb_arena_alloc_array(arena, it->assoc_type_count, sizeof(MbAssocType), 8u);
        for (i = 0u; i < it->assoc_type_count; i += 1u) {
            out->assoc_types[i] = it->assoc_types[i];
            out->assoc_types[i].generics = mb_clone_generics_subst(arena, it->assoc_types[i].generics,
                                                                  it->assoc_types[i].generic_count, s);
            out->assoc_types[i].bounds = clone_bounds_subst(arena, it->assoc_types[i].bounds,
                                                            it->assoc_types[i].bound_count, s);
            if (it->assoc_types[i].ty != NULL) {
                out->assoc_types[i].ty = mb_clone_type_subst(arena, it->assoc_types[i].ty, s);
            }
        }
    }
    if (it->assoc_const_count > 0u) {
        out->assoc_consts = (MbItem **)mb_arena_alloc_array(arena, it->assoc_const_count, sizeof(MbItem *), 8u);
        for (i = 0u; i < it->assoc_const_count; i += 1u) {
            out->assoc_consts[i] = mb_clone_item_subst(arena, it->assoc_consts[i], s);
        }
    }
    if (it->const_ty != NULL) {
        out->const_ty = mb_clone_type_subst(arena, it->const_ty, s);
    }
    if (it->const_val != NULL) {
        out->const_val = mb_clone_expr_subst(arena, it->const_val, s);
    }
    return out;
}

MbItem *mb_clone_item_subst(MbArena *arena, const MbItem *it, const MbSubst *s) {
    return mb_clone_item_subst_impl(arena, it, s, false);
}
