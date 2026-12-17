#include "trait_solver.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal Utilities & Safe Dynamic Array Growth
 * ========================================================================= */

static void mb_ts_oom(const char *where) {
    (void)fprintf(stderr, "mblaze trait_solver fatal: out of memory (%s)\n", where);
    exit(1);
}

static void *mb_ts_grow_array(void *ptr, size_t *cap, size_t needed, size_t elem_size, const char *where) {
    size_t new_cap;
    void *next;

    if (needed <= *cap) {
        return ptr;
    }
    new_cap = (*cap == 0u) ? 16u : *cap;
    while (new_cap < needed) {
        if (new_cap > SIZE_MAX / 2u) {
            new_cap = needed;
            break;
        }
        new_cap *= 2u;
    }
    if (elem_size != 0u && new_cap > SIZE_MAX / elem_size) {
        mb_ts_oom(where);
    }
    next = realloc(ptr, new_cap * elem_size);
    if (next == NULL) {
        mb_ts_oom(where);
    }
    *cap = new_cap;
    return next;
}

static bool mb_ts_prim_is_int(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_U8:
        case MB_PRIM_U16:
        case MB_PRIM_U32:
        case MB_PRIM_U64:
        case MB_PRIM_U128:
        case MB_PRIM_USIZE:
        case MB_PRIM_I8:
        case MB_PRIM_I16:
        case MB_PRIM_I32:
        case MB_PRIM_I64:
        case MB_PRIM_I128:
        case MB_PRIM_ISIZE:
            return true;
        default:
            return false;
    }
}

static const char *mb_ts_prim_name(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_UNIT:  return "()";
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
        case MB_PRIM_NEVER: return "!";
        case MB_PRIM_NONE:
        default:
            return "<none>";
    }
}

/* Registry copies retain the count, so a missing nonempty array cannot be copied. */
static bool mb_ts_has_array(const void *src, size_t count, const char *where) {
    if (count != 0u && src == NULL) {
        (void)fprintf(stderr, "mblaze trait_solver fatal: missing array (%s)\n", where);
        exit(1);
    }
    return count != 0u;
}

static MbTyId *mb_ts_dup_ty_ids(MbArena *arena, const MbTyId *src, size_t count) {
    MbTyId *dst;
    if (!mb_ts_has_array(src, count, __func__)) {
        return NULL;
    }
    dst = (MbTyId *)mb_arena_alloc_array(arena, count, sizeof(MbTyId), 4u);
    memcpy(dst, src, count * sizeof(MbTyId));
    return dst;
}

static MbTsGenericParam *mb_ts_dup_generics(MbArena *arena, const MbTsGenericParam *src, size_t count) {
    MbTsGenericParam *dst;
    size_t i;
    if (!mb_ts_has_array(src, count, __func__)) {
        return NULL;
    }
    dst = (MbTsGenericParam *)mb_arena_alloc_array(arena, count, sizeof(MbTsGenericParam), 8u);
    for (i = 0u; i < count; i += 1u) {
        dst[i].idx = src[i].idx;
        dst[i].is_const = src[i].is_const;
        dst[i].name = mb_arena_copy_str(arena, src[i].name);
    }
    return dst;
}

static MbTsTraitRef mb_ts_dup_trait_ref(MbArena *arena, const MbTsTraitRef *src) {
    MbTsTraitRef dst;
    dst.self_ty = src->self_ty;
    dst.trait_name = mb_arena_copy_str(arena, src->trait_name);
    dst.trait_args = mb_ts_dup_ty_ids(arena, src->trait_args, src->trait_arg_count);
    dst.trait_arg_count = src->trait_arg_count;
    return dst;
}

static MbTsWherePred *mb_ts_dup_where_preds(MbArena *arena, const MbTsWherePred *src, size_t count) {
    MbTsWherePred *dst;
    size_t i;
    if (!mb_ts_has_array(src, count, __func__)) {
        return NULL;
    }
    dst = (MbTsWherePred *)mb_arena_alloc_array(arena, count, sizeof(MbTsWherePred), 8u);
    for (i = 0u; i < count; i += 1u) {
        dst[i].kind = src[i].kind;
        if (src[i].kind == MB_PRED_TRAIT) {
            dst[i].trait_ref = mb_ts_dup_trait_ref(arena, &src[i].trait_ref);
            dst[i].proj_ty = MB_TY_ID_NONE;
            dst[i].eq_ty = MB_TY_ID_NONE;
        } else {
            dst[i].proj_ty = src[i].proj_ty;
            dst[i].eq_ty = src[i].eq_ty;
        }
    }
    return dst;
}

static MbTsAssocBinding *mb_ts_dup_assocs(MbArena *arena, const MbTsAssocBinding *src, size_t count) {
    MbTsAssocBinding *dst;
    size_t i;
    if (!mb_ts_has_array(src, count, __func__)) {
        return NULL;
    }
    dst = (MbTsAssocBinding *)mb_arena_alloc_array(arena, count, sizeof(MbTsAssocBinding), 8u);
    for (i = 0u; i < count; i += 1u) {
        dst[i].name = mb_arena_copy_str(arena, src[i].name);
        dst[i].ty = src[i].ty;
    }
    return dst;
}

static MbTsMethodSig *mb_ts_dup_methods(MbArena *arena, const MbTsMethodSig *src, size_t count) {
    MbTsMethodSig *dst;
    size_t i;
    if (!mb_ts_has_array(src, count, __func__)) {
        return NULL;
    }
    dst = (MbTsMethodSig *)mb_arena_alloc_array(arena, count, sizeof(MbTsMethodSig), 8u);
    for (i = 0u; i < count; i += 1u) {
        dst[i].name = mb_arena_copy_str(arena, src[i].name);
        dst[i].self_kind = src[i].self_kind;
        dst[i].generics = mb_ts_dup_generics(arena, src[i].generics, src[i].generic_count);
        dst[i].generic_count = src[i].generic_count;
        dst[i].param_tys = mb_ts_dup_ty_ids(arena, src[i].param_tys, src[i].param_count);
        dst[i].param_count = src[i].param_count;
        dst[i].ret_ty = src[i].ret_ty;
        dst[i].where_preds = mb_ts_dup_where_preds(arena, src[i].where_preds, src[i].where_count);
        dst[i].where_count = src[i].where_count;
        dst[i].ast_fn_idx = src[i].ast_fn_idx;
        dst[i].is_default = src[i].is_default;
    }
    return dst;
}

/* =========================================================================
 * Lifecycle
 * ========================================================================= */

void mb_ts_init(MbTraitSolver *s, MbArena *arena) {
    if (s == NULL) {
        return;
    }
    memset(s, 0, sizeof(MbTraitSolver));
    s->arena = arena;
    s->max_depth = MB_TS_DEFAULT_MAX_DEPTH;
}

static void mb_ts_clear_method_index(MbTsMethodIndex *index) {
    free(index->heads);
    free(index->links);
    *index = (MbTsMethodIndex){0};
}

void mb_ts_free(MbTraitSolver *s) {
    if (s == NULL) {
        return;
    }
    free(s->types);
    free(s->vars);
    free(s->undo);
    free(s->traits);
    free(s->trait_index);
    free(s->inherent_impls);
    free(s->trait_impls);
    free(s->impl_index);
    free(s->impl_next);
    mb_ts_clear_method_index(&s->inherent_methods);
    mb_ts_clear_method_index(&s->trait_methods);
    free(s->assumptions);
    free(s->active_goals);
    memset(s, 0, sizeof(MbTraitSolver));
}

void mb_ts_set_max_depth(MbTraitSolver *s, uint32_t max_depth) {
    if (s == NULL) {
        return;
    }
    /* Recursive walks allow twice this depth and increment once more. */
    if (max_depth > UINT32_MAX / 2u) { max_depth = UINT32_MAX / 2u; }
    s->max_depth = (max_depth > 0u) ? max_depth : 1u;
}

/* =========================================================================
 * Type Pool & Constructors
 * ========================================================================= */

static MbTyId mb_ts_push_type(MbTraitSolver *s, const MbTsType *ty) {
    MbTyId id;
    if (s->type_count >= (size_t)MB_TY_ID_NONE) {
        mb_ts_oom("type pool overflow");
    }
    s->types = (MbTsType *)mb_ts_grow_array(
        s->types, &s->type_cap, s->type_count + 1u, sizeof(MbTsType), "types"
    );
    id = (MbTyId)s->type_count;
    s->types[s->type_count] = *ty;
    s->type_count += 1u;
    return id;
}

const MbTsType *mb_ts_get_type(const MbTraitSolver *s, MbTyId id) {
    if (s == NULL || id == MB_TY_ID_NONE || (size_t)id >= s->type_count) {
        return NULL;
    }
    return &s->types[id];
}

MbTyId mb_ts_ty_prim(MbTraitSolver *s, MbPrimKind prim) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_PRIM;
    t.prim = prim;
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_var(MbTraitSolver *s, MbTyVarKind kind, MbTyVar *out_var) {
    MbTyVar v;
    MbTsType t;
    if (s->var_count >= (size_t)MB_TY_VAR_NONE) {
        mb_ts_oom("type var pool overflow");
    }
    s->vars = (MbTsTyVarEntry *)mb_ts_grow_array(
        s->vars, &s->var_cap, s->var_count + 1u, sizeof(MbTsTyVarEntry), "vars"
    );
    v = (MbTyVar)s->var_count;
    s->vars[s->var_count].parent = v;
    s->vars[s->var_count].rank = 0u;
    s->vars[s->var_count].kind = kind;
    s->vars[s->var_count].bound_ty = MB_TY_ID_NONE;
    s->var_count += 1u;

    if (out_var != NULL) {
        *out_var = v;
    }

    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_VAR;
    t.var = v;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_param(MbTraitSolver *s, uint32_t param_idx, MbStr name) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_PARAM;
    t.param_idx = param_idx;
    t.name = mb_arena_copy_str(s->arena, name);
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_const_val(MbTraitSolver *s, MbPrimKind prim, uint64_t val) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_CONST_VAL;
    t.prim = prim;
    t.const_u64 = val;
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_const_param(MbTraitSolver *s, uint32_t param_idx, MbStr name) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_CONST_PARAM;
    t.param_idx = param_idx;
    t.name = mb_arena_copy_str(s->arena, name);
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_ref(MbTraitSolver *s, bool is_mut, MbTyId inner) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_REF;
    t.is_mut = is_mut;
    t.inner = inner;
    t.var = MB_TY_VAR_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_raw_ptr(MbTraitSolver *s, bool is_mut, MbTyId inner) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_RAW_PTR;
    t.is_mut = is_mut;
    t.inner = inner;
    t.var = MB_TY_VAR_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_slice(MbTraitSolver *s, MbTyId elem) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_SLICE;
    t.inner = elem;
    t.var = MB_TY_VAR_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_array(MbTraitSolver *s, MbTyId elem, MbTyId len) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_TS_TY_ARRAY;
    t.inner = elem;
    t.array_len = len;
    t.var = MB_TY_VAR_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_tuple(MbTraitSolver *s, const MbTyId *elems, size_t elem_count) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    if (elem_count != 0u && elems == NULL) { return MB_TY_ID_NONE; }
    t.kind = MB_TS_TY_TUPLE;
    t.args = mb_ts_dup_ty_ids(s->arena, elems, elem_count);
    t.arg_count = elem_count;
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_adt(MbTraitSolver *s, MbStr name, const MbTyId *args, size_t arg_count) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    if (arg_count != 0u && args == NULL) { return MB_TY_ID_NONE; }
    t.kind = MB_TS_TY_ADT;
    t.name = mb_arena_copy_str(s->arena, name);
    t.args = mb_ts_dup_ty_ids(s->arena, args, arg_count);
    t.arg_count = arg_count;
    t.var = MB_TY_VAR_NONE;
    t.inner = MB_TY_ID_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_fn_ptr(MbTraitSolver *s, const MbTyId *params, size_t param_count, MbTyId ret) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    if (param_count != 0u && params == NULL) { return MB_TY_ID_NONE; }
    t.kind = MB_TS_TY_FN_PTR;
    t.args = mb_ts_dup_ty_ids(s->arena, params, param_count);
    t.arg_count = param_count;
    t.inner = ret;
    t.var = MB_TY_VAR_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

MbTyId mb_ts_ty_proj(
    MbTraitSolver *s,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name
) {
    MbTsType t;
    memset(&t, 0, sizeof(t));
    if (trait_arg_count != 0u && trait_args == NULL) { return MB_TY_ID_NONE; }
    t.kind = MB_TS_TY_PROJ;
    t.inner = self_ty;
    t.name = mb_arena_copy_str(s->arena, trait_name);
    t.assoc_name = mb_arena_copy_str(s->arena, assoc_name);
    t.args = mb_ts_dup_ty_ids(s->arena, trait_args, trait_arg_count);
    t.arg_count = trait_arg_count;
    t.var = MB_TY_VAR_NONE;
    t.array_len = MB_TY_ID_NONE;
    return mb_ts_push_type(s, &t);
}

/* =========================================================================
 * Transactional Union-Find & Snapshots
 * ========================================================================= */

static void mb_ts_record_undo(MbTraitSolver *s, MbTyVar v) {
    if (s->snapshot_depth == 0u) {
        return;
    }
    s->undo = (MbTsUndoEntry *)mb_ts_grow_array(
        s->undo, &s->undo_cap, s->undo_len + 1u, sizeof(MbTsUndoEntry), "undo"
    );
    s->undo[s->undo_len].var = v;
    s->undo[s->undo_len].prev_parent = s->vars[v].parent;
    s->undo[s->undo_len].prev_rank = s->vars[v].rank;
    s->undo[s->undo_len].prev_kind = s->vars[v].kind;
    s->undo[s->undo_len].prev_bound_ty = s->vars[v].bound_ty;
    s->undo_len += 1u;
}

MbTsSnapshot mb_ts_snapshot(MbTraitSolver *s) {
    MbTsSnapshot snap;
    snap.undo_len = s->undo_len;
    snap.var_count = s->var_count;
    s->snapshot_depth += 1u;
    snap.depth = s->snapshot_depth;
    return snap;
}

void mb_ts_rollback(MbTraitSolver *s, MbTsSnapshot snap) {
    while (s->undo_len > snap.undo_len) {
        MbTsUndoEntry e;
        s->undo_len -= 1u;
        e = s->undo[s->undo_len];
        if ((size_t)e.var < s->var_count) {
            s->vars[e.var].parent = e.prev_parent;
            s->vars[e.var].rank = e.prev_rank;
            s->vars[e.var].kind = e.prev_kind;
            s->vars[e.var].bound_ty = e.prev_bound_ty;
        }
    }
    s->var_count = snap.var_count;
    if (s->snapshot_depth > 0u) {
        s->snapshot_depth -= 1u;
    }
    if (s->snapshot_depth == 0u) {
        s->undo_len = 0u;
    }
}

void mb_ts_commit(MbTraitSolver *s, MbTsSnapshot snap) {
    (void)snap;
    if (s->snapshot_depth > 0u) {
        s->snapshot_depth -= 1u;
    }
    if (s->snapshot_depth == 0u) {
        s->undo_len = 0u;
    }
}

MbTyVar mb_ts_find_var(MbTraitSolver *s, MbTyVar v) {
    MbTyVar root;
    if (s == NULL || v == MB_TY_VAR_NONE || (size_t)v >= s->var_count) {
        return MB_TY_VAR_NONE;
    }
    root = v;
    while (s->vars[root].parent != root) {
        root = s->vars[root].parent;
    }
    /* Path compression only outside active snapshots to keep find read-only in probes */
    if (s->snapshot_depth == 0u) {
        MbTyVar cur = v;
        while (s->vars[cur].parent != root) {
            MbTyVar next = s->vars[cur].parent;
            s->vars[cur].parent = root;
            cur = next;
        }
    }
    return root;
}

MbTyId mb_ts_resolve_shallow(MbTraitSolver *s, MbTyId ty) {
    uint32_t steps = 0u;
    while (ty != MB_TY_ID_NONE && (size_t)ty < s->type_count && steps < 256u) {
        const MbTsType *t = &s->types[ty];
        MbTyVar root;
        if (t->kind != MB_TS_TY_VAR) {
            return ty;
        }
        root = mb_ts_find_var(s, t->var);
        if (root == MB_TY_VAR_NONE) {
            return ty;
        }
        if (s->vars[root].bound_ty == MB_TY_ID_NONE) {
            return ty;
        }
        ty = s->vars[root].bound_ty;
        steps += 1u;
    }
    return ty;
}

static MbTyId mb_ts_deep_resolve_inner(MbTraitSolver *s, MbTyId ty, uint32_t depth) {
    MbTsType t;
    MbTyId *new_args;
    size_t i;
    bool changed;

    if (ty == MB_TY_ID_NONE || (size_t)ty >= s->type_count || depth > s->max_depth * 2u) {
        return ty;
    }
    ty = mb_ts_resolve_shallow(s, ty);
    t = s->types[ty];

    switch (t.kind) {
        case MB_TS_TY_PRIM:
        case MB_TS_TY_VAR:
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_VAL:
        case MB_TS_TY_CONST_PARAM:
            return ty;

        case MB_TS_TY_REF: {
            MbTyId inner = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            if (inner == t.inner) {
                return ty;
            }
            return mb_ts_ty_ref(s, t.is_mut, inner);
        }
        case MB_TS_TY_RAW_PTR: {
            MbTyId inner = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            if (inner == t.inner) {
                return ty;
            }
            return mb_ts_ty_raw_ptr(s, t.is_mut, inner);
        }
        case MB_TS_TY_SLICE: {
            MbTyId elem = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            if (elem == t.inner) {
                return ty;
            }
            return mb_ts_ty_slice(s, elem);
        }
        case MB_TS_TY_ARRAY: {
            MbTyId elem = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            MbTyId len = mb_ts_deep_resolve_inner(s, t.array_len, depth + 1u);
            if (elem == t.inner && len == t.array_len) {
                return ty;
            }
            return mb_ts_ty_array(s, elem, len);
        }
        case MB_TS_TY_TUPLE: {
            if (t.arg_count == 0u) {
                return ty;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            changed = false;
            for (i = 0u; i < t.arg_count; i += 1u) {
                new_args[i] = mb_ts_deep_resolve_inner(s, t.args[i], depth + 1u);
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            if (!changed) {
                return ty;
            }
            return mb_ts_ty_tuple(s, new_args, t.arg_count);
        }
        case MB_TS_TY_ADT: {
            if (t.arg_count == 0u) {
                return ty;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            changed = false;
            for (i = 0u; i < t.arg_count; i += 1u) {
                new_args[i] = mb_ts_deep_resolve_inner(s, t.args[i], depth + 1u);
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            if (!changed) {
                return ty;
            }
            return mb_ts_ty_adt(s, t.name, new_args, t.arg_count);
        }
        case MB_TS_TY_FN_PTR: {
            MbTyId ret = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            changed = (ret != t.inner);
            new_args = NULL;
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    new_args[i] = mb_ts_deep_resolve_inner(s, t.args[i], depth + 1u);
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            if (!changed) {
                return ty;
            }
            return mb_ts_ty_fn_ptr(s, new_args, t.arg_count, ret);
        }
        case MB_TS_TY_PROJ: {
            MbTyId self_ty = mb_ts_deep_resolve_inner(s, t.inner, depth + 1u);
            changed = (self_ty != t.inner);
            new_args = NULL;
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    new_args[i] = mb_ts_deep_resolve_inner(s, t.args[i], depth + 1u);
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            if (!changed) {
                return ty;
            }
            return mb_ts_ty_proj(s, self_ty, t.name, new_args, t.arg_count, t.assoc_name);
        }
    }
    return ty;
}

MbTyId mb_ts_deep_resolve(MbTraitSolver *s, MbTyId ty) {
    return mb_ts_deep_resolve_inner(s, ty, 0u);
}

/* Structural equality after chasing union-find bindings */
static bool mb_ts_type_eq_inner(MbTraitSolver *s, MbTyId a, MbTyId b, uint32_t depth) {
    const MbTsType *ta;
    const MbTsType *tb;
    size_t i;

    if (depth > s->max_depth * 2u) {
        return false;
    }
    a = mb_ts_resolve_shallow(s, a);
    b = mb_ts_resolve_shallow(s, b);
    if (a == b) {
        return true;
    }
    if (a == MB_TY_ID_NONE || b == MB_TY_ID_NONE) {
        return false;
    }
    ta = mb_ts_get_type(s, a);
    tb = mb_ts_get_type(s, b);
    if (ta == NULL || tb == NULL || ta->kind != tb->kind) {
        return false;
    }

    switch (ta->kind) {
        case MB_TS_TY_PRIM:
            return ta->prim == tb->prim;
        case MB_TS_TY_VAR:
            return mb_ts_find_var(s, ta->var) == mb_ts_find_var(s, tb->var);
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_PARAM:
            return ta->param_idx == tb->param_idx && mb_str_eq(ta->name, tb->name);
        case MB_TS_TY_CONST_VAL:
            return ta->prim == tb->prim && ta->const_u64 == tb->const_u64;
        case MB_TS_TY_REF:
        case MB_TS_TY_RAW_PTR:
            return ta->is_mut == tb->is_mut && mb_ts_type_eq_inner(s, ta->inner, tb->inner, depth + 1u);
        case MB_TS_TY_SLICE:
            return mb_ts_type_eq_inner(s, ta->inner, tb->inner, depth + 1u);
        case MB_TS_TY_ARRAY:
            return mb_ts_type_eq_inner(s, ta->inner, tb->inner, depth + 1u)
                && mb_ts_type_eq_inner(s, ta->array_len, tb->array_len, depth + 1u);
        case MB_TS_TY_TUPLE:
            if (ta->arg_count != tb->arg_count) {
                return false;
            }
            for (i = 0u; i < ta->arg_count; i += 1u) {
                if (!mb_ts_type_eq_inner(s, ta->args[i], tb->args[i], depth + 1u)) {
                    return false;
                }
            }
            return true;
        case MB_TS_TY_ADT:
            if (!mb_str_eq(ta->name, tb->name) || ta->arg_count != tb->arg_count) {
                return false;
            }
            for (i = 0u; i < ta->arg_count; i += 1u) {
                if (!mb_ts_type_eq_inner(s, ta->args[i], tb->args[i], depth + 1u)) {
                    return false;
                }
            }
            return true;
        case MB_TS_TY_FN_PTR:
            if (ta->arg_count != tb->arg_count) {
                return false;
            }
            if (!mb_ts_type_eq_inner(s, ta->inner, tb->inner, depth + 1u)) {
                return false;
            }
            for (i = 0u; i < ta->arg_count; i += 1u) {
                if (!mb_ts_type_eq_inner(s, ta->args[i], tb->args[i], depth + 1u)) {
                    return false;
                }
            }
            return true;
        case MB_TS_TY_PROJ:
            if (!mb_str_eq(ta->name, tb->name) || !mb_str_eq(ta->assoc_name, tb->assoc_name)
                || ta->arg_count != tb->arg_count) {
                return false;
            }
            if (!mb_ts_type_eq_inner(s, ta->inner, tb->inner, depth + 1u)) {
                return false;
            }
            for (i = 0u; i < ta->arg_count; i += 1u) {
                if (!mb_ts_type_eq_inner(s, ta->args[i], tb->args[i], depth + 1u)) {
                    return false;
                }
            }
            return true;
    }
    return false;
}

bool mb_ts_type_eq(MbTraitSolver *s, MbTyId a, MbTyId b) {
    return mb_ts_type_eq_inner(s, a, b, 0u);
}

/* =========================================================================
 * Occurs Check & Unification
 * ========================================================================= */

/* Only an exhausted walk permits binding. A truncated walk could hide the
 * target and create an infinite type in subsequent AST conversion. */
static MbUnifyStatus mb_ts_occurs_inner(MbTraitSolver *s, MbTyVar target_root, MbTyId ty, uint32_t depth) {
    const MbTsType *t;
    MbUnifyStatus status;
    size_t i;

    if (depth > s->max_depth * 2u) {
        return MB_UNIFY_ERR_OVERFLOW;
    }
    ty = mb_ts_resolve_shallow(s, ty);
    t = mb_ts_get_type(s, ty);
    if (t == NULL) {
        return MB_UNIFY_ERR_MISMATCH;
    }

    switch (t->kind) {
        case MB_TS_TY_VAR: {
            /* MB_TY_VAR_NONE asks whether any inference variable remains. */
            MbTyVar root = mb_ts_find_var(s, t->var);
            if (root == MB_TY_VAR_NONE) { return MB_UNIFY_ERR_MISMATCH; }
            return target_root == MB_TY_VAR_NONE || root == target_root
                ? MB_UNIFY_ERR_OCCURS : MB_UNIFY_OK;
        }
        case MB_TS_TY_PRIM:
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_VAL:
        case MB_TS_TY_CONST_PARAM:
            return MB_UNIFY_OK;
        case MB_TS_TY_REF:
        case MB_TS_TY_RAW_PTR:
        case MB_TS_TY_SLICE:
        case MB_TS_TY_ARRAY:
        case MB_TS_TY_FN_PTR:
        case MB_TS_TY_PROJ:
            status = mb_ts_occurs_inner(s, target_root, t->inner, depth + 1u);
            if (status != MB_UNIFY_OK) { return status; }
            if (t->kind == MB_TS_TY_ARRAY) {
                return mb_ts_occurs_inner(s, target_root, t->array_len, depth + 1u);
            }
            break;
        case MB_TS_TY_TUPLE:
        case MB_TS_TY_ADT:
            break;
    }
    for (i = 0u; i < t->arg_count; i += 1u) {
        status = mb_ts_occurs_inner(s, target_root, t->args[i], depth + 1u);
        if (status != MB_UNIFY_OK) { return status; }
    }
    return MB_UNIFY_OK;
}

static bool mb_ts_is_const_type(const MbTsType *t) {
    return t->kind == MB_TS_TY_CONST_VAL || t->kind == MB_TS_TY_CONST_PARAM;
}

static MbUnifyStatus mb_ts_bind_var(MbTraitSolver *s, MbTyVar var_id, MbTyId target_ty) {
    MbTyVar root = mb_ts_find_var(s, var_id);
    const MbTsType *t = mb_ts_get_type(s, target_ty);
    MbTyVarKind kind;

    if (root == MB_TY_VAR_NONE || t == NULL) {
        return MB_UNIFY_ERR_MISMATCH;
    }
    kind = s->vars[root].kind;
    if (kind == MB_TVK_CONST) {
        if (!mb_ts_is_const_type(t)) {
            return MB_UNIFY_ERR_KIND;
        }
    } else if (kind == MB_TVK_INT) {
        if (t->kind != MB_TS_TY_PRIM || !mb_ts_prim_is_int(t->prim)) {
            return MB_UNIFY_ERR_KIND;
        }
    } else {
        if (mb_ts_is_const_type(t)) {
            return MB_UNIFY_ERR_KIND;
        }
    }

    MbUnifyStatus status = mb_ts_occurs_inner(s, root, target_ty, 0u);
    if (status != MB_UNIFY_OK) { return status; }
    mb_ts_record_undo(s, root);
    s->vars[root].bound_ty = target_ty;
    return MB_UNIFY_OK;
}

static MbUnifyStatus mb_ts_union_vars(MbTraitSolver *s, MbTyVar a, MbTyVar b) {
    MbTyVar ra = mb_ts_find_var(s, a);
    MbTyVar rb = mb_ts_find_var(s, b);
    MbTyVarKind ka;
    MbTyVarKind kb;
    MbTyVarKind merged_kind;

    if (ra == MB_TY_VAR_NONE || rb == MB_TY_VAR_NONE) {
        return MB_UNIFY_ERR_MISMATCH;
    }
    if (ra == rb) {
        return MB_UNIFY_OK;
    }
    ka = s->vars[ra].kind;
    kb = s->vars[rb].kind;
    if (ka == MB_TVK_CONST || kb == MB_TVK_CONST) {
        if (ka != MB_TVK_CONST || kb != MB_TVK_CONST) {
            return MB_UNIFY_ERR_KIND;
        }
        merged_kind = MB_TVK_CONST;
    } else if (ka == MB_TVK_INT || kb == MB_TVK_INT) {
        merged_kind = MB_TVK_INT;
    } else {
        merged_kind = MB_TVK_GENERAL;
    }

    if (s->vars[ra].rank < s->vars[rb].rank) {
        mb_ts_record_undo(s, ra);
        mb_ts_record_undo(s, rb);
        s->vars[ra].parent = rb;
        s->vars[rb].kind = merged_kind;
    } else if (s->vars[ra].rank > s->vars[rb].rank) {
        mb_ts_record_undo(s, ra);
        mb_ts_record_undo(s, rb);
        s->vars[rb].parent = ra;
        s->vars[ra].kind = merged_kind;
    } else {
        mb_ts_record_undo(s, ra);
        mb_ts_record_undo(s, rb);
        s->vars[rb].parent = ra;
        s->vars[ra].rank += 1u;
        s->vars[ra].kind = merged_kind;
    }
    return MB_UNIFY_OK;
}

static MbUnifyStatus mb_ts_unify_inner(MbTraitSolver *s, MbTyId a, MbTyId b, uint32_t depth) {
    MbTsType ta;
    MbTsType tb;
    size_t i;

    if (depth > s->max_depth * 2u) {
        return MB_UNIFY_ERR_OVERFLOW;
    }
    a = mb_ts_resolve_shallow(s, a);
    b = mb_ts_resolve_shallow(s, b);
    if (mb_ts_get_type(s, a) == NULL || mb_ts_get_type(s, b) == NULL) {
        return MB_UNIFY_ERR_MISMATCH;
    }
    if (a == b) {
        return MB_UNIFY_OK;
    }

    /* Try normalizing associated type projections before structural matching */
    if (s->types[a].kind == MB_TS_TY_PROJ) {
        MbTsProjResult pr;
        MbTsType pa = s->types[a];
        MbSolveStatus ps = mb_project_assoc(s, pa.inner, pa.name, pa.args, pa.arg_count, pa.assoc_name, &pr);
        if (ps == MB_SOLVE_OK) {
            a = mb_ts_resolve_shallow(s, pr.resolved_ty);
            if (mb_ts_get_type(s, a) == NULL) { return MB_UNIFY_ERR_MISMATCH; }
        } else if (ps == MB_SOLVE_CYCLE) {
            return MB_UNIFY_ERR_CYCLE;
        } else if (ps == MB_SOLVE_OVERFLOW) {
            return MB_UNIFY_ERR_OVERFLOW;
        }
    }
    if (s->types[b].kind == MB_TS_TY_PROJ) {
        MbTsProjResult pr;
        MbTsType pb = s->types[b];
        MbSolveStatus ps = mb_project_assoc(s, pb.inner, pb.name, pb.args, pb.arg_count, pb.assoc_name, &pr);
        if (ps == MB_SOLVE_OK) {
            b = mb_ts_resolve_shallow(s, pr.resolved_ty);
            if (mb_ts_get_type(s, b) == NULL) { return MB_UNIFY_ERR_MISMATCH; }
        } else if (ps == MB_SOLVE_CYCLE) {
            return MB_UNIFY_ERR_CYCLE;
        } else if (ps == MB_SOLVE_OVERFLOW) {
            return MB_UNIFY_ERR_OVERFLOW;
        }
    }

    if (a == b) {
        return MB_UNIFY_OK;
    }

    ta = s->types[a];
    tb = s->types[b];

    if (ta.kind == MB_TS_TY_VAR && tb.kind == MB_TS_TY_VAR) {
        return mb_ts_union_vars(s, ta.var, tb.var);
    }
    if (ta.kind == MB_TS_TY_VAR) {
        return mb_ts_bind_var(s, ta.var, b);
    }
    if (tb.kind == MB_TS_TY_VAR) {
        return mb_ts_bind_var(s, tb.var, a);
    }

    if (ta.kind != tb.kind) {
        return MB_UNIFY_ERR_MISMATCH;
    }

    switch (ta.kind) {
        case MB_TS_TY_PRIM:
            return (ta.prim == tb.prim) ? MB_UNIFY_OK : MB_UNIFY_ERR_MISMATCH;
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_PARAM:
            return (ta.param_idx == tb.param_idx && mb_str_eq(ta.name, tb.name))
                ? MB_UNIFY_OK : MB_UNIFY_ERR_MISMATCH;
        case MB_TS_TY_CONST_VAL:
            return (ta.prim == tb.prim && ta.const_u64 == tb.const_u64)
                ? MB_UNIFY_OK : MB_UNIFY_ERR_MISMATCH;
        case MB_TS_TY_REF:
        case MB_TS_TY_RAW_PTR:
            if (ta.is_mut != tb.is_mut) {
                return MB_UNIFY_ERR_MISMATCH;
            }
            return mb_ts_unify_inner(s, ta.inner, tb.inner, depth + 1u);
        case MB_TS_TY_SLICE:
            return mb_ts_unify_inner(s, ta.inner, tb.inner, depth + 1u);
        case MB_TS_TY_ARRAY: {
            MbUnifyStatus st = mb_ts_unify_inner(s, ta.inner, tb.inner, depth + 1u);
            if (st != MB_UNIFY_OK) {
                return st;
            }
            return mb_ts_unify_inner(s, ta.array_len, tb.array_len, depth + 1u);
        }
        case MB_TS_TY_TUPLE:
            if (ta.arg_count != tb.arg_count) {
                return MB_UNIFY_ERR_MISMATCH;
            }
            for (i = 0u; i < ta.arg_count; i += 1u) {
                MbUnifyStatus st = mb_ts_unify_inner(s, ta.args[i], tb.args[i], depth + 1u);
                if (st != MB_UNIFY_OK) {
                    return st;
                }
            }
            return MB_UNIFY_OK;
        case MB_TS_TY_ADT:
            if (!mb_str_eq(ta.name, tb.name) || ta.arg_count != tb.arg_count) {
                return MB_UNIFY_ERR_MISMATCH;
            }
            for (i = 0u; i < ta.arg_count; i += 1u) {
                MbUnifyStatus st = mb_ts_unify_inner(s, ta.args[i], tb.args[i], depth + 1u);
                if (st != MB_UNIFY_OK) {
                    return st;
                }
            }
            return MB_UNIFY_OK;
        case MB_TS_TY_FN_PTR: {
            MbUnifyStatus st;
            if (ta.arg_count != tb.arg_count) {
                return MB_UNIFY_ERR_MISMATCH;
            }
            for (i = 0u; i < ta.arg_count; i += 1u) {
                st = mb_ts_unify_inner(s, ta.args[i], tb.args[i], depth + 1u);
                if (st != MB_UNIFY_OK) {
                    return st;
                }
            }
            return mb_ts_unify_inner(s, ta.inner, tb.inner, depth + 1u);
        }
        case MB_TS_TY_PROJ: {
            MbUnifyStatus st;
            if (!mb_str_eq(ta.name, tb.name) || !mb_str_eq(ta.assoc_name, tb.assoc_name)
                || ta.arg_count != tb.arg_count) {
                return MB_UNIFY_ERR_MISMATCH;
            }
            st = mb_ts_unify_inner(s, ta.inner, tb.inner, depth + 1u);
            if (st != MB_UNIFY_OK) {
                return st;
            }
            for (i = 0u; i < ta.arg_count; i += 1u) {
                st = mb_ts_unify_inner(s, ta.args[i], tb.args[i], depth + 1u);
                if (st != MB_UNIFY_OK) {
                    return st;
                }
            }
            return MB_UNIFY_OK;
        }
        case MB_TS_TY_VAR:
            break;
    }
    return MB_UNIFY_ERR_MISMATCH;
}

MbUnifyStatus mb_ts_unify(MbTraitSolver *s, MbTyId a, MbTyId b) {
    MbTsSnapshot snap;
    MbUnifyStatus st;
    if (s == NULL) {
        return MB_UNIFY_ERR_MISMATCH;
    }
    snap = mb_ts_snapshot(s);
    st = mb_ts_unify_inner(s, a, b, 0u);
    if (st == MB_UNIFY_OK) {
        mb_ts_commit(s, snap);
    } else {
        mb_ts_rollback(s, snap);
    }
    return st;
}

/* =========================================================================
 * Generic Parameter Substitution
 * ========================================================================= */

typedef struct MbTsSubstEntry {
    uint32_t param_idx;
    bool is_const;
    MbTyId replacement;
} MbTsSubstEntry;

static MbTyId mb_ts_subst_lookup(
    const MbTsSubstEntry *entries,
    size_t count,
    uint32_t param_idx,
    bool is_const
) {
    size_t i;
    /* Search from the back so inner/method bindings shadow outer/impl bindings */
    for (i = count; i > 0u; i -= 1u) {
        const MbTsSubstEntry *e = &entries[i - 1u];
        if (e->param_idx == param_idx && e->is_const == is_const) {
            return e->replacement;
        }
    }
    return MB_TY_ID_NONE;
}

static MbTyId mb_ts_subst_type_inner(
    MbTraitSolver *s,
    MbTyId ty,
    const MbTsSubstEntry *entries,
    size_t entry_count,
    uint32_t depth
) {
    MbTsType t;
    MbTyId *new_args;
    size_t i;

    if (ty == MB_TY_ID_NONE || (size_t)ty >= s->type_count || depth > s->max_depth * 2u) {
        return ty;
    }
    t = s->types[ty];
    switch (t.kind) {
        case MB_TS_TY_PRIM:
        case MB_TS_TY_VAR:
        case MB_TS_TY_CONST_VAL:
            return ty;
        case MB_TS_TY_PARAM: {
            MbTyId rep = mb_ts_subst_lookup(entries, entry_count, t.param_idx, false);
            return (rep != MB_TY_ID_NONE) ? rep : ty;
        }
        case MB_TS_TY_CONST_PARAM: {
            MbTyId rep = mb_ts_subst_lookup(entries, entry_count, t.param_idx, true);
            return (rep != MB_TY_ID_NONE) ? rep : ty;
        }
        case MB_TS_TY_REF: {
            MbTyId inner = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            return (inner == t.inner) ? ty : mb_ts_ty_ref(s, t.is_mut, inner);
        }
        case MB_TS_TY_RAW_PTR: {
            MbTyId inner = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            return (inner == t.inner) ? ty : mb_ts_ty_raw_ptr(s, t.is_mut, inner);
        }
        case MB_TS_TY_SLICE: {
            MbTyId elem = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            return (elem == t.inner) ? ty : mb_ts_ty_slice(s, elem);
        }
        case MB_TS_TY_ARRAY: {
            MbTyId elem = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            MbTyId len = mb_ts_subst_type_inner(s, t.array_len, entries, entry_count, depth + 1u);
            return (elem == t.inner && len == t.array_len) ? ty : mb_ts_ty_array(s, elem, len);
        }
        case MB_TS_TY_TUPLE: {
            bool changed = false;
            if (t.arg_count == 0u) {
                return ty;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            for (i = 0u; i < t.arg_count; i += 1u) {
                new_args[i] = mb_ts_subst_type_inner(s, t.args[i], entries, entry_count, depth + 1u);
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            return changed ? mb_ts_ty_tuple(s, new_args, t.arg_count) : ty;
        }
        case MB_TS_TY_ADT: {
            bool changed = false;
            if (t.arg_count == 0u) {
                return ty;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            for (i = 0u; i < t.arg_count; i += 1u) {
                new_args[i] = mb_ts_subst_type_inner(s, t.args[i], entries, entry_count, depth + 1u);
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            return changed ? mb_ts_ty_adt(s, t.name, new_args, t.arg_count) : ty;
        }
        case MB_TS_TY_FN_PTR: {
            MbTyId ret = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            bool changed = (ret != t.inner);
            new_args = NULL;
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    new_args[i] = mb_ts_subst_type_inner(s, t.args[i], entries, entry_count, depth + 1u);
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            return changed ? mb_ts_ty_fn_ptr(s, new_args, t.arg_count, ret) : ty;
        }
        case MB_TS_TY_PROJ: {
            MbTyId self_ty = mb_ts_subst_type_inner(s, t.inner, entries, entry_count, depth + 1u);
            bool changed = (self_ty != t.inner);
            new_args = NULL;
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    new_args[i] = mb_ts_subst_type_inner(s, t.args[i], entries, entry_count, depth + 1u);
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            return changed ? mb_ts_ty_proj(s, self_ty, t.name, new_args, t.arg_count, t.assoc_name) : ty;
        }
    }
    return ty;
}

static MbTyId mb_ts_subst_type(
    MbTraitSolver *s,
    MbTyId ty,
    const MbTsSubstEntry *entries,
    size_t entry_count
) {
    if (entry_count == 0u || entries == NULL) {
        return ty;
    }
    return mb_ts_subst_type_inner(s, ty, entries, entry_count, 0u);
}

static MbTsTraitRef mb_ts_subst_trait_ref(
    MbTraitSolver *s,
    const MbTsTraitRef *ref,
    const MbTsSubstEntry *entries,
    size_t entry_count
) {
    MbTsTraitRef out;
    size_t i;
    out.self_ty = mb_ts_subst_type(s, ref->self_ty, entries, entry_count);
    out.trait_name = ref->trait_name;
    out.trait_arg_count = ref->trait_arg_count;
    out.trait_args = NULL;
    if (ref->trait_arg_count > 0u) {
        out.trait_args = (MbTyId *)mb_arena_alloc_array(s->arena, ref->trait_arg_count, sizeof(MbTyId), 4u);
        for (i = 0u; i < ref->trait_arg_count; i += 1u) {
            out.trait_args[i] = mb_ts_subst_type(s, ref->trait_args[i], entries, entry_count);
        }
    }
    return out;
}

static MbTsSubstEntry *mb_ts_fresh_subst(
    MbTraitSolver *s,
    const MbTsGenericParam *generics,
    size_t generic_count
) {
    MbTsSubstEntry *entries;
    size_t i;
    if (generic_count == 0u || generics == NULL) {
        return NULL;
    }
    entries = (MbTsSubstEntry *)mb_arena_alloc_array(s->arena, generic_count, sizeof(MbTsSubstEntry), 8u);
    for (i = 0u; i < generic_count; i += 1u) {
        entries[i].param_idx = generics[i].idx;
        entries[i].is_const = generics[i].is_const;
        entries[i].replacement = mb_ts_ty_var(
            s, generics[i].is_const ? MB_TVK_CONST : MB_TVK_GENERAL, NULL
        );
    }
    return entries;
}

/* =========================================================================
 * Registry Builders
 * ========================================================================= */

typedef struct MbTsTraitSlot {
    uint64_t hash;
    size_t trait_idx_plus_one;
} MbTsTraitSlot;

static uint64_t mb_ts_name_hash(MbStr name) {
    uint64_t hash = UINT64_C(14695981039346656037);
    if (name.ptr == NULL) { return hash; }
    for (size_t i = 0u; i < name.len; i += 1u) {
        hash ^= (unsigned char)name.ptr[i];
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static MbTsTraitSlot *mb_ts_probe_trait(const MbTraitSolver *s, MbStr name, uint64_t hash) {
    size_t mask = s->trait_index_cap - 1u;
    size_t pos = (size_t)hash & mask;
    for (;;) {
        MbTsTraitSlot *slot = &s->trait_index[pos];
        if (slot->trait_idx_plus_one == 0u ||
            (slot->hash == hash &&
             mb_str_eq(s->traits[slot->trait_idx_plus_one - 1u].name, name))) {
            return slot;
        }
        pos = (pos + 1u) & mask;
    }
}

static void mb_ts_index_trait(MbTraitSolver *s, size_t idx) {
    if (s->trait_count > s->trait_index_cap / 2u) {
        size_t old_cap = s->trait_index_cap;
        MbTsTraitSlot *old_index = s->trait_index;
        if (old_cap > SIZE_MAX / 2u / sizeof(*old_index)) { mb_ts_oom("trait index"); }
        s->trait_index_cap = old_cap == 0u ? 16u : old_cap * 2u;
        s->trait_index = (MbTsTraitSlot *)calloc(s->trait_index_cap, sizeof(*old_index));
        if (s->trait_index == NULL) { mb_ts_oom("trait index"); }
        for (size_t i = 0u; i < old_cap; i += 1u) {
            MbTsTraitSlot old = old_index[i];
            if (old.trait_idx_plus_one != 0u) {
                MbStr name = s->traits[old.trait_idx_plus_one - 1u].name;
                *mb_ts_probe_trait(s, name, old.hash) = old;
            }
        }
        free(old_index);
    }
    MbStr name = s->traits[idx].name;
    uint64_t hash = mb_ts_name_hash(name);
    MbTsTraitSlot *slot = mb_ts_probe_trait(s, name, hash);
    /* Preserve the first declaration for duplicate names. */
    if (slot->trait_idx_plus_one == 0u) {
        *slot = (MbTsTraitSlot){ hash, idx + 1u };
    }
}

static const MbTsTraitDef *mb_ts_find_trait(const MbTraitSolver *s, MbStr name) {
    if (s->trait_index_cap == 0u) { return NULL; }
    const MbTsTraitSlot *slot = mb_ts_probe_trait(s, name, mb_ts_name_hash(name));
    return slot->trait_idx_plus_one == 0u ? NULL : &s->traits[slot->trait_idx_plus_one - 1u];
}

size_t mb_ts_add_trait(MbTraitSolver *s, const MbTsTraitDef *def) {
    MbTsTraitDef copy;
    size_t i;
    size_t idx;

    memset(&copy, 0, sizeof(copy));
    copy.name = mb_arena_copy_str(s->arena, def->name);
    copy.trait_param_count = def->trait_param_count;
    copy.supertrait_count = def->supertrait_count;
    if (mb_ts_has_array(def->supertraits, def->supertrait_count, "supertraits")) {
        copy.supertraits = (MbTsTraitRef *)mb_arena_alloc_array(
            s->arena, def->supertrait_count, sizeof(MbTsTraitRef), 8u
        );
        for (i = 0u; i < def->supertrait_count; i += 1u) {
            copy.supertraits[i] = mb_ts_dup_trait_ref(s->arena, &def->supertraits[i]);
        }
    }
    copy.assoc_count = def->assoc_count;
    if (mb_ts_has_array(def->assoc_names, def->assoc_count, "associated names")) {
        copy.assoc_names = (MbStr *)mb_arena_alloc_array(s->arena, def->assoc_count, sizeof(MbStr), 8u);
        for (i = 0u; i < def->assoc_count; i += 1u) {
            copy.assoc_names[i] = mb_arena_copy_str(s->arena, def->assoc_names[i]);
        }
    }
    copy.default_assocs = mb_ts_dup_assocs(s->arena, def->default_assocs, def->default_assoc_count);
    copy.default_assoc_count = def->default_assoc_count;
    copy.methods = mb_ts_dup_methods(s->arena, def->methods, def->method_count);
    copy.method_count = def->method_count;

    s->traits = (MbTsTraitDef *)mb_ts_grow_array(
        s->traits, &s->trait_cap, s->trait_count + 1u, sizeof(MbTsTraitDef), "traits"
    );
    idx = s->trait_count;
    s->traits[idx] = copy;
    s->trait_count += 1u;
    mb_ts_index_trait(s, idx);
    mb_ts_clear_method_index(&s->trait_methods);
    return idx;
}

int32_t mb_ts_add_inherent_impl(MbTraitSolver *s, const MbTsInherentImpl *impl) {
    MbTsInherentImpl copy;
    int32_t id;

    memset(&copy, 0, sizeof(copy));
    if (s->inherent_impl_count > INT32_MAX) { mb_ts_oom("impl id overflow"); }
    id = (int32_t)s->inherent_impl_count;
    copy.impl_id = id;
    copy.generics = mb_ts_dup_generics(s->arena, impl->generics, impl->generic_count);
    copy.generic_count = impl->generic_count;
    copy.target_ty = impl->target_ty;
    copy.where_preds = mb_ts_dup_where_preds(s->arena, impl->where_preds, impl->where_count);
    copy.where_count = impl->where_count;
    copy.methods = mb_ts_dup_methods(s->arena, impl->methods, impl->method_count);
    copy.method_count = impl->method_count;

    s->inherent_impls = (MbTsInherentImpl *)mb_ts_grow_array(
        s->inherent_impls, &s->inherent_impl_cap, s->inherent_impl_count + 1u,
        sizeof(MbTsInherentImpl), "inherent_impls"
    );
    s->inherent_impls[s->inherent_impl_count] = copy;
    s->inherent_impl_count += 1u;
    mb_ts_clear_method_index(&s->inherent_methods);
    return id;
}

static size_t mb_ts_pattern_specificity(const MbTraitSolver *s, MbTyId id) {
    const MbTsType *ty = mb_ts_get_type(s, id);
    size_t score;
    size_t i;
    if (ty == NULL || ty->kind == MB_TS_TY_PARAM || ty->kind == MB_TS_TY_CONST_PARAM ||
        ty->kind == MB_TS_TY_VAR) { return 0u; }
    score = 1u;
    if (ty->kind == MB_TS_TY_REF || ty->kind == MB_TS_TY_RAW_PTR || ty->kind == MB_TS_TY_SLICE ||
        ty->kind == MB_TS_TY_ARRAY || ty->kind == MB_TS_TY_FN_PTR || ty->kind == MB_TS_TY_PROJ) {
        score += mb_ts_pattern_specificity(s, ty->inner);
    }
    if (ty->kind == MB_TS_TY_ARRAY) { score += mb_ts_pattern_specificity(s, ty->array_len); }
    for (i = 0u; i < ty->arg_count; i += 1u) {
        score += mb_ts_pattern_specificity(s, ty->args[i]);
    }
    return score;
}

static int mb_ts_impl_priority(const MbTsTraitImpl *a, bool a_default,
                               const MbTsTraitImpl *b, bool b_default) {
    a_default = a_default || a->is_default;
    b_default = b_default || b->is_default;
    if (a_default != b_default) { return a_default ? -1 : 1; }
    if (!a_default) { return 0; }
    if (a->specificity == b->specificity) { return 0; }
    return a->specificity > b->specificity ? 1 : -1;
}

/* One-based links survive trait_impls reallocations. All self types, including
 * blanket impls, participate in the same chain for a given trait and arity. */
typedef struct MbTsImplSlot {
    size_t head;
    size_t tail;
} MbTsImplSlot;

static MbTsImplSlot *mb_ts_probe_impls(MbTraitSolver *s, MbStr name, size_t arity) {
    size_t mask = s->impl_index_cap - 1u;
    size_t pos = ((size_t)mb_ts_name_hash(name) ^ arity) & mask;
    for (;;) {
        MbTsImplSlot *slot = &s->impl_index[pos];
        if (slot->head == 0u) { return slot; }
        const MbTsTraitImpl *first = &s->trait_impls[slot->head - 1u];
        if (first->trait_arg_count == arity && mb_str_eq(first->trait_name, name)) {
            return slot;
        }
        pos = (pos + 1u) & mask;
    }
}

static void mb_ts_index_impl(MbTraitSolver *s) {
    size_t count = s->trait_impl_count;
    const MbTsTraitImpl *impl = &s->trait_impls[count - 1u];
    if (count > s->impl_index_cap / 2u) {
        size_t old_cap = s->impl_index_cap;
        MbTsImplSlot *old = s->impl_index;
        if (old_cap > SIZE_MAX / 2u / sizeof(*old)) { mb_ts_oom("impl index"); }
        s->impl_index_cap = old_cap == 0u ? 16u : old_cap * 2u;
        s->impl_index = calloc(s->impl_index_cap, sizeof(*old));
        if (s->impl_index == NULL) { mb_ts_oom("impl index"); }
        size_t *links = realloc(s->impl_next, (s->impl_index_cap / 2u) * sizeof(*links));
        if (links == NULL) { mb_ts_oom("impl links"); }
        s->impl_next = links;
        for (size_t i = 0u; i < old_cap; i += 1u) {
            if (old[i].head != 0u) {
                const MbTsTraitImpl *first = &s->trait_impls[old[i].head - 1u];
                *mb_ts_probe_impls(s, first->trait_name, first->trait_arg_count) = old[i];
            }
        }
        free(old);
    }
    MbTsImplSlot *slot = mb_ts_probe_impls(s, impl->trait_name, impl->trait_arg_count);
    s->impl_next[count - 1u] = 0u;
    if (slot->tail == 0u) {
        slot->head = count;
    } else {
        s->impl_next[slot->tail - 1u] = count;
    }
    slot->tail = count;
}

static size_t mb_ts_impl_head(MbTraitSolver *s, MbStr name, size_t arity) {
    return s->impl_index_cap == 0u ? 0u : mb_ts_probe_impls(s, name, arity)->head;
}

typedef struct MbTsProbeBinding {
    MbTyVar var;
    MbTyId ty;
    size_t seen;
} MbTsProbeBinding;

typedef struct MbTsImplRanking {
    size_t matches;
    size_t binding_count;
    MbTsProbeBinding *bindings;
    bool uncertain;
} MbTsImplRanking;

/* Compare only bindings of caller variables. Probe-local roots are reused
 * after rollback, so only fully resolved types can witness agreement. */
static void mb_ts_rank_impl(MbTraitSolver *s, MbTsSnapshot snap, size_t idx,
                            MbTsImplRanking *rank, size_t *winner, size_t *count) {
    size_t bindings = 0u;
    rank->matches += 1u;
    for (size_t i = snap.undo_len; !rank->uncertain && i < s->undo_len; i += 1u) {
        MbTyVar var = s->undo[i].var;
        if ((size_t)var >= snap.var_count) { continue; }
        MbTyVar root = mb_ts_find_var(s, var);
        MbTyId ty = s->vars[root].bound_ty;
        if (mb_ts_occurs_inner(s, MB_TY_VAR_NONE, ty, 0u) != MB_UNIFY_OK) {
            rank->uncertain = true;
            break;
        }
        size_t k = 0u;
        while (k < rank->binding_count && rank->bindings[k].var != var) { k += 1u; }
        if (k == rank->binding_count && rank->matches == 1u) {
            if (k == 0u) {
                rank->bindings = mb_arena_alloc_array(
                    s->arena, s->undo_len - i, sizeof(MbTsProbeBinding), 8u
                );
            }
            rank->bindings[k] = (MbTsProbeBinding){ var, mb_ts_deep_resolve(s, ty), 0u };
            rank->binding_count += 1u;
        } else if (k == rank->binding_count || !mb_ts_type_eq(s, rank->bindings[k].ty, ty)) {
            rank->uncertain = true;
            break;
        }
        if (rank->bindings[k].seen != rank->matches) {
            rank->bindings[k].seen = rank->matches;
            bindings += 1u;
        }
    }
    if (bindings != rank->binding_count) { rank->uncertain = true; }
    if (rank->uncertain && rank->matches > 1u) {
        *count = rank->matches;
        return;
    }
    int priority = *count == 0u ? 1 :
        mb_ts_impl_priority(&s->trait_impls[idx], false, &s->trait_impls[*winner], false);
    if (priority > 0) {
        *count = 1u;
        *winner = idx;
    } else if (priority == 0) {
        *count += 1u;
    }
}

int32_t mb_ts_add_trait_impl(MbTraitSolver *s, const MbTsTraitImpl *impl) {
    MbTsTraitImpl copy;
    const MbTsType *target;
    int32_t id;

    memset(&copy, 0, sizeof(copy));
    if (s->trait_impl_count > INT32_MAX) { mb_ts_oom("impl id overflow"); }
    id = (int32_t)s->trait_impl_count;
    copy.impl_id = id;
    copy.generics = mb_ts_dup_generics(s->arena, impl->generics, impl->generic_count);
    copy.generic_count = impl->generic_count;
    copy.trait_name = mb_arena_copy_str(s->arena, impl->trait_name);
    copy.trait_args = mb_ts_dup_ty_ids(s->arena, impl->trait_args, impl->trait_arg_count);
    copy.trait_arg_count = impl->trait_arg_count;
    copy.target_ty = impl->target_ty;
    target = mb_ts_get_type(s, impl->target_ty);
    copy.is_blanket = impl->is_blanket || (target != NULL && target->kind == MB_TS_TY_PARAM);
    copy.is_default = impl->is_default;
    copy.specificity = mb_ts_pattern_specificity(s, copy.target_ty);
    for (size_t i = 0u; i < copy.trait_arg_count; i += 1u) {
        copy.specificity += mb_ts_pattern_specificity(s, copy.trait_args[i]);
    }
    copy.where_preds = mb_ts_dup_where_preds(s->arena, impl->where_preds, impl->where_count);
    copy.where_count = impl->where_count;
    copy.assocs = mb_ts_dup_assocs(s->arena, impl->assocs, impl->assoc_count);
    copy.assoc_count = impl->assoc_count;
    copy.methods = mb_ts_dup_methods(s->arena, impl->methods, impl->method_count);
    copy.method_count = impl->method_count;

    s->trait_impls = (MbTsTraitImpl *)mb_ts_grow_array(
        s->trait_impls, &s->trait_impl_cap, s->trait_impl_count + 1u,
        sizeof(MbTsTraitImpl), "trait_impls"
    );
    s->trait_impls[s->trait_impl_count] = copy;
    s->trait_impl_count += 1u;
    mb_ts_index_impl(s);
    mb_ts_clear_method_index(&s->trait_methods);
    return id;
}

void mb_ts_add_assumption(MbTraitSolver *s, const MbTsWherePred *pred) {
    MbTsWherePred copy;
    memset(&copy, 0, sizeof(copy));
    copy.kind = pred->kind;
    if (pred->kind == MB_PRED_TRAIT) {
        copy.trait_ref = mb_ts_dup_trait_ref(s->arena, &pred->trait_ref);
        copy.proj_ty = MB_TY_ID_NONE;
        copy.eq_ty = MB_TY_ID_NONE;
    } else {
        copy.proj_ty = pred->proj_ty;
        copy.eq_ty = pred->eq_ty;
    }
    s->assumptions = (MbTsWherePred *)mb_ts_grow_array(
        s->assumptions, &s->assumption_cap, s->assumption_count + 1u,
        sizeof(MbTsWherePred), "assumptions"
    );
    s->assumptions[s->assumption_count] = copy;
    s->assumption_count += 1u;
}

void mb_ts_clear_assumptions(MbTraitSolver *s) {
    if (s == NULL) {
        return;
    }
    s->assumption_count = 0u;
}

/* =========================================================================
 * Active Goal Stack (Cycle & Depth Detection)
 * ========================================================================= */

static bool mb_ts_active_goal_matches(
    MbTraitSolver *s,
    const MbTsActiveGoal *g,
    bool is_proj,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name
) {
    size_t i;
    if (g->is_proj != is_proj) {
        return false;
    }
    if (!mb_str_eq(g->trait_name, trait_name)) {
        return false;
    }
    if (is_proj && !mb_str_eq(g->assoc_name, assoc_name)) {
        return false;
    }
    if (g->trait_arg_count != trait_arg_count) {
        return false;
    }
    if (!mb_ts_type_eq(s, g->self_ty, self_ty)) {
        return false;
    }
    for (i = 0u; i < trait_arg_count; i += 1u) {
        if (!mb_ts_type_eq(s, g->trait_args[i], trait_args[i])) {
            return false;
        }
    }
    return true;
}

static MbSolveStatus mb_ts_push_active_goal(
    MbTraitSolver *s,
    bool is_proj,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name
) {
    size_t i;
    MbTsActiveGoal g;

    for (i = 0u; i < s->active_goal_count; i += 1u) {
        if (mb_ts_active_goal_matches(
                s, &s->active_goals[i], is_proj, self_ty, trait_name,
                trait_args, trait_arg_count, assoc_name)) {
            return MB_SOLVE_CYCLE;
        }
    }
    if (s->active_goal_count >= (size_t)s->max_depth) {
        return MB_SOLVE_OVERFLOW;
    }

    s->active_goals = (MbTsActiveGoal *)mb_ts_grow_array(
        s->active_goals, &s->active_goal_cap, s->active_goal_count + 1u,
        sizeof(MbTsActiveGoal), "active_goals"
    );
    g.is_proj = is_proj;
    g.self_ty = self_ty;
    g.trait_name = trait_name;
    g.trait_args = mb_ts_dup_ty_ids(s->arena, trait_args, trait_arg_count);
    g.trait_arg_count = trait_arg_count;
    g.assoc_name = assoc_name;
    s->active_goals[s->active_goal_count] = g;
    s->active_goal_count += 1u;
    return MB_SOLVE_OK;
}

static void mb_ts_pop_active_goal(MbTraitSolver *s) {
    if (s->active_goal_count > 0u) {
        s->active_goal_count -= 1u;
    }
}

/* =========================================================================
 * Type Normalization (Reduces All Concrete Associated Type Projections)
 * ========================================================================= */

static MbSolveStatus mb_ts_normalize_inner(MbTraitSolver *s, MbTyId ty, uint32_t depth, MbTyId *out_ty) {
    MbTsType t;
    MbTyId *new_args;
    size_t i;
    bool changed;
    MbSolveStatus st;

    if (depth > s->max_depth * 2u) {
        return MB_SOLVE_OVERFLOW;
    }
    if (ty == MB_TY_ID_NONE || (size_t)ty >= s->type_count) {
        *out_ty = ty;
        return MB_SOLVE_OK;
    }
    ty = mb_ts_resolve_shallow(s, ty);
    t = s->types[ty];

    switch (t.kind) {
        case MB_TS_TY_PRIM:
        case MB_TS_TY_VAR:
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_VAL:
        case MB_TS_TY_CONST_PARAM:
            *out_ty = ty;
            return MB_SOLVE_OK;

        case MB_TS_TY_REF: {
            MbTyId inner;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &inner);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            *out_ty = (inner == t.inner) ? ty : mb_ts_ty_ref(s, t.is_mut, inner);
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_RAW_PTR: {
            MbTyId inner;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &inner);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            *out_ty = (inner == t.inner) ? ty : mb_ts_ty_raw_ptr(s, t.is_mut, inner);
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_SLICE: {
            MbTyId elem;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &elem);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            *out_ty = (elem == t.inner) ? ty : mb_ts_ty_slice(s, elem);
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_ARRAY: {
            MbTyId elem;
            MbTyId len;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &elem);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            st = mb_ts_normalize_inner(s, t.array_len, depth + 1u, &len);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            *out_ty = (elem == t.inner && len == t.array_len) ? ty : mb_ts_ty_array(s, elem, len);
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_TUPLE: {
            if (t.arg_count == 0u) {
                *out_ty = ty;
                return MB_SOLVE_OK;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            changed = false;
            for (i = 0u; i < t.arg_count; i += 1u) {
                st = mb_ts_normalize_inner(s, t.args[i], depth + 1u, &new_args[i]);
                if (st != MB_SOLVE_OK) {
                    return st;
                }
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            *out_ty = changed ? mb_ts_ty_tuple(s, new_args, t.arg_count) : ty;
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_ADT: {
            if (t.arg_count == 0u) {
                *out_ty = ty;
                return MB_SOLVE_OK;
            }
            new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
            changed = false;
            for (i = 0u; i < t.arg_count; i += 1u) {
                st = mb_ts_normalize_inner(s, t.args[i], depth + 1u, &new_args[i]);
                if (st != MB_SOLVE_OK) {
                    return st;
                }
                if (new_args[i] != t.args[i]) {
                    changed = true;
                }
            }
            *out_ty = changed ? mb_ts_ty_adt(s, t.name, new_args, t.arg_count) : ty;
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_FN_PTR: {
            MbTyId ret;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &ret);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            changed = (ret != t.inner);
            new_args = NULL;
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    st = mb_ts_normalize_inner(s, t.args[i], depth + 1u, &new_args[i]);
                    if (st != MB_SOLVE_OK) {
                        return st;
                    }
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            *out_ty = changed ? mb_ts_ty_fn_ptr(s, new_args, t.arg_count, ret) : ty;
            return MB_SOLVE_OK;
        }
        case MB_TS_TY_PROJ: {
            MbTyId norm_self;
            MbTsProjResult pr;
            st = mb_ts_normalize_inner(s, t.inner, depth + 1u, &norm_self);
            if (st != MB_SOLVE_OK) {
                return st;
            }
            new_args = NULL;
            changed = (norm_self != t.inner);
            if (t.arg_count > 0u) {
                new_args = (MbTyId *)mb_arena_alloc_array(s->arena, t.arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < t.arg_count; i += 1u) {
                    st = mb_ts_normalize_inner(s, t.args[i], depth + 1u, &new_args[i]);
                    if (st != MB_SOLVE_OK) {
                        return st;
                    }
                    if (new_args[i] != t.args[i]) {
                        changed = true;
                    }
                }
            }
            st = mb_project_assoc(s, norm_self, t.name, new_args, t.arg_count, t.assoc_name, &pr);
            if (st == MB_SOLVE_OK) {
                *out_ty = pr.resolved_ty;
                return MB_SOLVE_OK;
            }
            if (st == MB_SOLVE_CYCLE || st == MB_SOLVE_OVERFLOW || st == MB_SOLVE_AMBIGUOUS) {
                return st;
            }
            /* Rigid / unprojected assoc type stays intact */
            *out_ty = changed
                ? mb_ts_ty_proj(s, norm_self, t.name, new_args, t.arg_count, t.assoc_name)
                : ty;
            return MB_SOLVE_OK;
        }
    }
    *out_ty = ty;
    return MB_SOLVE_OK;
}

MbSolveStatus mb_ts_normalize(MbTraitSolver *s, MbTyId ty, MbTyId *out_ty) {
    MbTyId result = ty;
    MbSolveStatus st;
    if (s == NULL) {
        if (out_ty != NULL) {
            *out_ty = ty;
        }
        return MB_SOLVE_NO_IMPL;
    }
    st = mb_ts_normalize_inner(s, ty, 0u, &result);
    if (out_ty != NULL) {
        *out_ty = result;
    }
    return st;
}

/* =========================================================================
 * Where-Clause & Supertrait Checking
 * ========================================================================= */

static MbSolveStatus mb_ts_check_where_preds(
    MbTraitSolver *s,
    const MbTsWherePred *preds,
    size_t count,
    const MbTsSubstEntry *subst,
    size_t subst_count
) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (preds[i].kind == MB_PRED_TRAIT) {
            MbTsTraitRef sub_ref = mb_ts_subst_trait_ref(s, &preds[i].trait_ref, subst, subst_count);
            MbSolveStatus st = mb_solve_obligation(s, &sub_ref, NULL);
            if (st != MB_SOLVE_OK) {
                return st;
            }
        } else {
            MbTyId sub_proj = mb_ts_subst_type(s, preds[i].proj_ty, subst, subst_count);
            MbTyId sub_eq = mb_ts_subst_type(s, preds[i].eq_ty, subst, subst_count);
            MbTyId norm_proj;
            MbTyId norm_eq;
            MbSolveStatus ns;
            MbUnifyStatus us;
            const MbTsType *pt;

            pt = mb_ts_get_type(s, mb_ts_resolve_shallow(s, sub_proj));
            if (pt != NULL && pt->kind == MB_TS_TY_PROJ) {
                MbTsType pt_copy = *pt;
                MbTsProjResult pr;
                MbTyId proj_self;
                MbTyId *proj_args = NULL;
                size_t k;
                ns = mb_ts_normalize(s, pt_copy.inner, &proj_self);
                if (ns != MB_SOLVE_OK) {
                    return ns;
                }
                if (pt_copy.arg_count > 0u) {
                    proj_args = (MbTyId *)mb_arena_alloc_array(s->arena, pt_copy.arg_count, sizeof(MbTyId), 4u);
                    for (k = 0u; k < pt_copy.arg_count; k += 1u) {
                        ns = mb_ts_normalize(s, pt_copy.args[k], &proj_args[k]);
                        if (ns != MB_SOLVE_OK) {
                            return ns;
                        }
                    }
                }
                ns = mb_project_assoc(
                    s, proj_self, pt_copy.name, proj_args, pt_copy.arg_count, pt_copy.assoc_name, &pr
                );
                if (ns != MB_SOLVE_OK) {
                    return ns;
                }
                norm_proj = pr.resolved_ty;
            } else {
                ns = mb_ts_normalize(s, sub_proj, &norm_proj);
                if (ns != MB_SOLVE_OK) {
                    return ns;
                }
            }

            ns = mb_ts_normalize(s, sub_eq, &norm_eq);
            if (ns != MB_SOLVE_OK) {
                return ns;
            }
            us = mb_ts_unify(s, norm_proj, norm_eq);
            if (us == MB_UNIFY_ERR_CYCLE) {
                return MB_SOLVE_CYCLE;
            }
            if (us == MB_UNIFY_ERR_OVERFLOW) {
                return MB_SOLVE_OVERFLOW;
            }
            if (us != MB_UNIFY_OK) {
                return MB_SOLVE_NO_IMPL;
            }
        }
    }
    return MB_SOLVE_OK;
}

static MbTsSubstEntry *mb_ts_build_trait_subst(
    MbTraitSolver *s,
    MbTyId self_ty,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    size_t *out_count
) {
    if (trait_arg_count >= UINT32_MAX) { mb_ts_oom("trait substitution"); }
    size_t total = 1u + trait_arg_count;
    MbTsSubstEntry *entries = (MbTsSubstEntry *)mb_arena_alloc_array(
        s->arena, total, sizeof(MbTsSubstEntry), 8u
    );
    size_t i;
    entries[0].param_idx = 0u;
    entries[0].is_const = false;
    entries[0].replacement = self_ty;
    for (i = 0u; i < trait_arg_count; i += 1u) {
        const MbTsType *at = mb_ts_get_type(s, mb_ts_resolve_shallow(s, trait_args[i]));
        entries[1u + i].param_idx = (uint32_t)(1u + i);
        entries[1u + i].is_const = (at != NULL && mb_ts_is_const_type(at));
        entries[1u + i].replacement = trait_args[i];
    }
    *out_count = total;
    return entries;
}

static MbSolveStatus mb_ts_check_supertraits(
    MbTraitSolver *s,
    MbStr trait_name,
    MbTyId self_ty,
    const MbTyId *trait_args,
    size_t trait_arg_count
) {
    const MbTsTraitDef *tdef = mb_ts_find_trait(s, trait_name);
    MbTsSubstEntry *subst;
    size_t subst_count;
    size_t i;

    if (tdef == NULL || tdef->supertrait_count == 0u) {
        return MB_SOLVE_OK;
    }
    subst = mb_ts_build_trait_subst(s, self_ty, trait_args, trait_arg_count, &subst_count);
    for (i = 0u; i < tdef->supertrait_count; i += 1u) {
        MbTsTraitRef sup = mb_ts_subst_trait_ref(s, &tdef->supertraits[i], subst, subst_count);
        MbSolveStatus st = mb_solve_obligation(s, &sup, NULL);
        if (st == MB_SOLVE_NO_IMPL) {
            return MB_SOLVE_SUPER_MISSING;
        }
        if (st != MB_SOLVE_OK) {
            return st;
        }
    }
    return MB_SOLVE_OK;
}

/* =========================================================================
 * ParamEnv Assumption Matching (With Transitive Supertrait Elaboration)
 * ========================================================================= */

static bool mb_ts_try_unify_trait_ref(
    MbTraitSolver *s,
    const MbTsTraitRef *a,
    const MbTsTraitRef *b
) {
    size_t i;
    if (!mb_str_eq(a->trait_name, b->trait_name) || a->trait_arg_count != b->trait_arg_count) {
        return false;
    }
    if (mb_ts_unify(s, a->self_ty, b->self_ty) != MB_UNIFY_OK) {
        return false;
    }
    for (i = 0u; i < a->trait_arg_count; i += 1u) {
        if (mb_ts_unify(s, a->trait_args[i], b->trait_args[i]) != MB_UNIFY_OK) {
            return false;
        }
    }
    return true;
}

static bool mb_ts_match_assumption_with_supers(
    MbTraitSolver *s,
    const MbTsTraitRef *assumed,
    const MbTsTraitRef *goal,
    uint32_t depth
) {
    const MbTsTraitDef *tdef;
    MbTsSubstEntry *subst;
    size_t subst_count;
    size_t i;

    if (depth > s->max_depth) {
        return false;
    }
    {
        MbTsSnapshot snap = mb_ts_snapshot(s);
        if (mb_ts_try_unify_trait_ref(s, assumed, goal)) {
            mb_ts_commit(s, snap);
            return true;
        }
        mb_ts_rollback(s, snap);
    }

    tdef = mb_ts_find_trait(s, assumed->trait_name);
    if (tdef == NULL || tdef->supertrait_count == 0u) {
        return false;
    }
    subst = mb_ts_build_trait_subst(
        s, assumed->self_ty, assumed->trait_args, assumed->trait_arg_count, &subst_count
    );
    for (i = 0u; i < tdef->supertrait_count; i += 1u) {
        MbTsTraitRef sup = mb_ts_subst_trait_ref(s, &tdef->supertraits[i], subst, subst_count);
        if (mb_ts_match_assumption_with_supers(s, &sup, goal, depth + 1u)) {
            return true;
        }
    }
    return false;
}

/* =========================================================================
 * Core Trait Obligation Solver (`mb_solve_obligation`)
 * ========================================================================= */

static MbSolveStatus mb_ts_try_trait_impl_for_goal(
    MbTraitSolver *s,
    const MbTsTraitImpl *impl,
    const MbTsTraitRef *goal
) {
    MbTsSubstEntry *subst;
    MbTyId inst_target;
    size_t i;
    MbUnifyStatus us;
    MbSolveStatus ws;

    if (!mb_str_eq(impl->trait_name, goal->trait_name) || impl->trait_arg_count != goal->trait_arg_count) {
        return MB_SOLVE_NO_IMPL;
    }

    subst = mb_ts_fresh_subst(s, impl->generics, impl->generic_count);
    inst_target = mb_ts_subst_type(s, impl->target_ty, subst, impl->generic_count);

    us = mb_ts_unify(s, inst_target, goal->self_ty);
    if (us == MB_UNIFY_ERR_CYCLE) {
        return MB_SOLVE_CYCLE;
    }
    if (us == MB_UNIFY_ERR_OVERFLOW) {
        return MB_SOLVE_OVERFLOW;
    }
    if (us != MB_UNIFY_OK) {
        return MB_SOLVE_NO_IMPL;
    }

    for (i = 0u; i < impl->trait_arg_count; i += 1u) {
        MbTyId inst_arg = mb_ts_subst_type(s, impl->trait_args[i], subst, impl->generic_count);
        us = mb_ts_unify(s, inst_arg, goal->trait_args[i]);
        if (us == MB_UNIFY_ERR_CYCLE) {
            return MB_SOLVE_CYCLE;
        }
        if (us == MB_UNIFY_ERR_OVERFLOW) {
            return MB_SOLVE_OVERFLOW;
        }
        if (us != MB_UNIFY_OK) {
            return MB_SOLVE_NO_IMPL;
        }
    }

    ws = mb_ts_check_where_preds(s, impl->where_preds, impl->where_count, subst, impl->generic_count);
    if (ws != MB_SOLVE_OK) {
        return ws;
    }

    ws = mb_ts_check_supertraits(s, goal->trait_name, goal->self_ty, goal->trait_args, goal->trait_arg_count);
    return ws;
}

MbSolveStatus mb_solve_obligation(
    MbTraitSolver *s,
    const MbTsTraitRef *obligation,
    MbTsObligationResult *out_res
) {
    MbTsObligationResult res;
    MbTsTraitRef norm_goal;
    MbTsImplRanking rank = {0};
    MbSolveStatus st;
    size_t i;
    size_t match_count = 0u;
    size_t ambiguous_count = 0u;
    bool hit_cycle = false;
    bool hit_overflow = false;
    bool hit_super_missing = false;
    size_t winning_impl_idx = 0u;
    size_t winning_assumption_idx = 0u;
    bool winner_is_assumption = false;

    memset(&res, 0, sizeof(res));
    res.matched_impl_id = -1;

    if (s == NULL || obligation == NULL ||
        (obligation->trait_arg_count != 0u && obligation->trait_args == NULL)) {
        res.status = MB_SOLVE_NO_IMPL;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    /* Normalize self_ty and trait_args before goal matching & cycle check */
    norm_goal.trait_name = obligation->trait_name;
    norm_goal.trait_arg_count = obligation->trait_arg_count;
    norm_goal.trait_args = NULL;

    st = mb_ts_normalize(s, obligation->self_ty, &norm_goal.self_ty);
    if (st != MB_SOLVE_OK) {
        res.status = st;
        if (out_res != NULL) {
            *out_res = res;
        }
        return st;
    }
    if (obligation->trait_arg_count > 0u) {
        norm_goal.trait_args = (MbTyId *)mb_arena_alloc_array(
            s->arena, obligation->trait_arg_count, sizeof(MbTyId), 4u
        );
        for (i = 0u; i < obligation->trait_arg_count; i += 1u) {
            st = mb_ts_normalize(s, obligation->trait_args[i], &norm_goal.trait_args[i]);
            if (st != MB_SOLVE_OK) {
                res.status = st;
                if (out_res != NULL) {
                    *out_res = res;
                }
                return st;
            }
        }
    }

    st = mb_ts_push_active_goal(
        s, false, norm_goal.self_ty, norm_goal.trait_name,
        norm_goal.trait_args, norm_goal.trait_arg_count, mb_str_empty()
    );
    if (st != MB_SOLVE_OK) {
        res.status = st;
        if (out_res != NULL) {
            *out_res = res;
        }
        return st;
    }

    /* 1. Probe ParamEnv assumptions (including supertrait elaboration) */
    for (i = 0u; i < s->assumption_count; i += 1u) {
        MbTsSnapshot snap;
        if (s->assumptions[i].kind != MB_PRED_TRAIT) {
            continue;
        }
        snap = mb_ts_snapshot(s);
        if (mb_ts_match_assumption_with_supers(s, &s->assumptions[i].trait_ref, &norm_goal, 0u)) {
            match_count += 1u;
            winning_assumption_idx = i;
            winner_is_assumption = true;
        }
        mb_ts_rollback(s, snap);
    }

    /* If an assumption matched uniquely, commit it (ParamEnv shadows global impl search) */
    if (match_count == 1u && winner_is_assumption) {
        (void)mb_ts_match_assumption_with_supers(
            s, &s->assumptions[winning_assumption_idx].trait_ref, &norm_goal, 0u
        );
        mb_ts_pop_active_goal(s);
        res.status = MB_SOLVE_OK;
        res.from_assumption = true;
        res.candidate_count = 1u;
        if (out_res != NULL) {
            *out_res = res;
        }
        return MB_SOLVE_OK;
    }
    if (match_count > 1u) {
        mb_ts_pop_active_goal(s);
        res.status = MB_SOLVE_AMBIGUOUS;
        res.candidate_count = match_count;
        if (out_res != NULL) {
            *out_res = res;
        }
        return MB_SOLVE_AMBIGUOUS;
    }

    /* 2. Probe matching impls with speculative rollback for ambiguity. */
    for (size_t link = mb_ts_impl_head(s, norm_goal.trait_name, norm_goal.trait_arg_count);
         link != 0u; link = s->impl_next[link - 1u]) {
        MbTsSnapshot snap;
        MbSolveStatus cs;
        i = link - 1u;
        snap = mb_ts_snapshot(s);
        cs = mb_ts_try_trait_impl_for_goal(s, &s->trait_impls[i], &norm_goal);
        if (cs == MB_SOLVE_OK) {
            mb_ts_rank_impl(s, snap, i, &rank, &winning_impl_idx, &match_count);
        }
        mb_ts_rollback(s, snap);

        if (cs == MB_SOLVE_AMBIGUOUS) {
            ambiguous_count += 1u;
        } else if (cs == MB_SOLVE_CYCLE) {
            hit_cycle = true;
        } else if (cs == MB_SOLVE_OVERFLOW) {
            hit_overflow = true;
        } else if (cs == MB_SOLVE_SUPER_MISSING) {
            hit_super_missing = true;
        }
    }

    if (match_count > 1u || (match_count >= 1u && ambiguous_count > 0u)
        || (match_count == 0u && ambiguous_count > 0u)) {
        mb_ts_pop_active_goal(s);
        res.status = MB_SOLVE_AMBIGUOUS;
        res.candidate_count = match_count + ambiguous_count;
        if (out_res != NULL) {
            *out_res = res;
        }
        return MB_SOLVE_AMBIGUOUS;
    }

    if (match_count == 1u) {
        /* Re-apply unique winning impl and commit its inference bindings */
        const MbTsTraitImpl *winner = &s->trait_impls[winning_impl_idx];
        MbTsSnapshot snap = mb_ts_snapshot(s);
        MbSolveStatus final_st = mb_ts_try_trait_impl_for_goal(s, winner, &norm_goal);
        if (final_st == MB_SOLVE_OK) {
            mb_ts_commit(s, snap);
            res.status = MB_SOLVE_OK;
            res.matched_impl_id = winner->impl_id;
            res.via_blanket = winner->is_blanket;
            res.candidate_count = 1u;
        } else {
            mb_ts_rollback(s, snap);
            res.status = final_st;
        }
        mb_ts_pop_active_goal(s);
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    mb_ts_pop_active_goal(s);
    if (hit_cycle) {
        res.status = MB_SOLVE_CYCLE;
    } else if (hit_overflow) {
        res.status = MB_SOLVE_OVERFLOW;
    } else if (hit_super_missing) {
        res.status = MB_SOLVE_SUPER_MISSING;
    } else {
        res.status = MB_SOLVE_NO_IMPL;
    }
    if (out_res != NULL) {
        *out_res = res;
    }
    return res.status;
}

/* =========================================================================
 * Associated Type Projection (`mb_project_assoc`)
 * ========================================================================= */

void mb_ts_add_slice_index_impls(MbTraitSolver *s) {
    static const char *const range_names[] = {
        "Range__usize", "RangeInclusive__usize", "RangeFrom__usize",
        "RangeTo__usize", "RangeToInclusive__usize", "MbRangeFull"
    };
    MbTsGenericParam elem = {0};
    MbTsAssocBinding output = {0};
    MbTsTraitImpl impl = {0};
    MbTyId slice;
    MbTyId str = mb_ts_ty_prim(s, MB_PRIM_STR);
    elem.name = mb_str_from_cstr("T");
    output.name = mb_str_from_cstr("Output");
    output.ty = mb_ts_ty_param(s, 0u, elem.name);
    slice = mb_ts_ty_slice(s, output.ty);
    impl.impl_id = -1;
    impl.generics = &elem;
    impl.generic_count = 1u;
    impl.trait_name = mb_str_from_cstr("SliceIndex");
    impl.trait_args = &slice;
    impl.trait_arg_count = 1u;
    impl.target_ty = mb_ts_ty_prim(s, MB_PRIM_USIZE);
    impl.assocs = &output;
    impl.assoc_count = 1u;
    (void)mb_ts_add_trait_impl(s, &impl);
    output.ty = slice;
    for (size_t i = 0u; i < sizeof(range_names) / sizeof(range_names[0]); i += 1u) {
        impl.target_ty = mb_ts_ty_adt(s, mb_str_from_cstr(range_names[i]), NULL, 0u);
        (void)mb_ts_add_trait_impl(s, &impl);
    }
    impl.generics = NULL;
    impl.generic_count = 0u;
    impl.trait_args = &str;
    output.ty = str;
    for (size_t i = 0u; i < sizeof(range_names) / sizeof(range_names[0]); i += 1u) {
        impl.target_ty = mb_ts_ty_adt(s, mb_str_from_cstr(range_names[i]), NULL, 0u);
        (void)mb_ts_add_trait_impl(s, &impl);
    }
}

static MbTyId mb_ts_find_assoc_in_impl(
    const MbTraitSolver *s,
    const MbTsTraitImpl *impl,
    MbStr assoc_name,
    bool *out_from_trait_default
) {
    size_t i;
    const MbTsTraitDef *tdef;
    *out_from_trait_default = false;
    for (i = 0u; i < impl->assoc_count; i += 1u) {
        if (mb_str_eq(impl->assocs[i].name, assoc_name)) {
            return impl->assocs[i].ty;
        }
    }
    tdef = mb_ts_find_trait(s, impl->trait_name);
    if (tdef != NULL) {
        for (i = 0u; i < tdef->default_assoc_count; i += 1u) {
            if (mb_str_eq(tdef->default_assocs[i].name, assoc_name)) {
                *out_from_trait_default = true;
                return tdef->default_assocs[i].ty;
            }
        }
    }
    return MB_TY_ID_NONE;
}

static MbSolveStatus mb_ts_try_project_via_impl(
    MbTraitSolver *s,
    const MbTsTraitImpl *impl,
    MbTyId self_ty,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name,
    MbTyId *out_raw_assoc
) {
    MbTsSubstEntry *subst;
    MbTyId inst_target;
    MbTyId raw_assoc;
    bool from_default = false;
    size_t i;
    MbUnifyStatus us;
    MbSolveStatus ws;

    if (impl->trait_arg_count != trait_arg_count) {
        return MB_SOLVE_NO_IMPL;
    }

    raw_assoc = mb_ts_find_assoc_in_impl(s, impl, assoc_name, &from_default);
    if (raw_assoc == MB_TY_ID_NONE) {
        return MB_SOLVE_NO_IMPL;
    }

    subst = mb_ts_fresh_subst(s, impl->generics, impl->generic_count);
    inst_target = mb_ts_subst_type(s, impl->target_ty, subst, impl->generic_count);

    us = mb_ts_unify(s, inst_target, self_ty);
    if (us == MB_UNIFY_ERR_CYCLE) {
        return MB_SOLVE_CYCLE;
    }
    if (us == MB_UNIFY_ERR_OVERFLOW) {
        return MB_SOLVE_OVERFLOW;
    }
    if (us != MB_UNIFY_OK) {
        return MB_SOLVE_NO_IMPL;
    }

    for (i = 0u; i < impl->trait_arg_count; i += 1u) {
        MbTyId inst_arg = mb_ts_subst_type(s, impl->trait_args[i], subst, impl->generic_count);
        us = mb_ts_unify(s, inst_arg, trait_args[i]);
        if (us == MB_UNIFY_ERR_CYCLE) {
            return MB_SOLVE_CYCLE;
        }
        if (us == MB_UNIFY_ERR_OVERFLOW) {
            return MB_SOLVE_OVERFLOW;
        }
        if (us != MB_UNIFY_OK) {
            return MB_SOLVE_NO_IMPL;
        }
    }

    ws = mb_ts_check_where_preds(s, impl->where_preds, impl->where_count, subst, impl->generic_count);
    if (ws != MB_SOLVE_OK) {
        return ws;
    }

    ws = mb_ts_check_supertraits(s, impl->trait_name, self_ty, trait_args, trait_arg_count);
    if (ws != MB_SOLVE_OK) {
        return ws;
    }

    if (from_default) {
        size_t tsub_count = 0u;
        MbTsSubstEntry *tsub = mb_ts_build_trait_subst(s, self_ty, trait_args, trait_arg_count, &tsub_count);
        *out_raw_assoc = mb_ts_subst_type(s, raw_assoc, tsub, tsub_count);
    } else {
        *out_raw_assoc = mb_ts_subst_type(s, raw_assoc, subst, impl->generic_count);
    }
    return MB_SOLVE_OK;
}

MbSolveStatus mb_project_assoc(
    MbTraitSolver *s,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name,
    MbTsProjResult *out_res
) {
    MbTsProjResult res;
    MbTyId norm_self;
    MbTsImplRanking rank = {0};
    MbTyId *norm_args = NULL;
    MbSolveStatus st;
    size_t i;
    size_t match_count = 0u;
    size_t ambiguous_count = 0u;
    bool hit_cycle = false;
    bool hit_overflow = false;
    bool hit_super_missing = false;
    size_t winning_impl_idx = 0u;
    size_t winning_assumption_idx = 0u;
    size_t assumption_matches = 0u;

    memset(&res, 0, sizeof(res));
    res.resolved_ty = MB_TY_ID_NONE;
    res.matched_impl_id = -1;

    if (s == NULL || (trait_arg_count != 0u && trait_args == NULL)) {
        res.status = MB_SOLVE_NO_IMPL;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    /* Normalize self_ty and trait_args first */
    st = mb_ts_normalize(s, self_ty, &norm_self);
    if (st != MB_SOLVE_OK) {
        res.status = st;
        if (out_res != NULL) {
            *out_res = res;
        }
        return st;
    }
    if (trait_arg_count > 0u) {
        norm_args = (MbTyId *)mb_arena_alloc_array(s->arena, trait_arg_count, sizeof(MbTyId), 4u);
        for (i = 0u; i < trait_arg_count; i += 1u) {
            st = mb_ts_normalize(s, trait_args[i], &norm_args[i]);
            if (st != MB_SOLVE_OK) {
                res.status = st;
                if (out_res != NULL) {
                    *out_res = res;
                }
                return st;
            }
        }
    }

    st = mb_ts_push_active_goal(
        s, true, norm_self, trait_name, norm_args, trait_arg_count, assoc_name
    );
    if (st != MB_SOLVE_OK) {
        res.status = st;
        if (out_res != NULL) {
            *out_res = res;
        }
        return st;
    }

    /* 1. Check ParamEnv MB_PRED_ASSOC_EQ assumptions first */
    for (i = 0u; i < s->assumption_count; i += 1u) {
        const MbTsType *pt;
        MbTsType pt_copy;
        MbTsSnapshot snap;
        bool ok = true;
        size_t k;
        if (s->assumptions[i].kind != MB_PRED_ASSOC_EQ) {
            continue;
        }
        pt = mb_ts_get_type(s, mb_ts_resolve_shallow(s, s->assumptions[i].proj_ty));
        if (pt == NULL || pt->kind != MB_TS_TY_PROJ) {
            continue;
        }
        pt_copy = *pt;
        if (!mb_str_eq(pt_copy.name, trait_name) || !mb_str_eq(pt_copy.assoc_name, assoc_name)
            || pt_copy.arg_count != trait_arg_count) {
            continue;
        }
        snap = mb_ts_snapshot(s);
        if (mb_ts_unify(s, pt_copy.inner, norm_self) != MB_UNIFY_OK) {
            ok = false;
        }
        for (k = 0u; ok && k < trait_arg_count; k += 1u) {
            if (mb_ts_unify(s, pt_copy.args[k], norm_args[k]) != MB_UNIFY_OK) {
                ok = false;
            }
        }
        mb_ts_rollback(s, snap);
        if (ok) {
            assumption_matches += 1u;
            winning_assumption_idx = i;
        }
    }

    if (assumption_matches == 1u) {
        MbTyId norm_eq;
        const MbTsWherePred *pred = &s->assumptions[winning_assumption_idx];
        MbTsType pt_copy = *mb_ts_get_type(s, mb_ts_resolve_shallow(s, pred->proj_ty));
        size_t k;
        (void)mb_ts_unify(s, pt_copy.inner, norm_self);
        for (k = 0u; k < trait_arg_count; k += 1u) {
            (void)mb_ts_unify(s, pt_copy.args[k], norm_args[k]);
        }
        st = mb_ts_normalize(s, pred->eq_ty, &norm_eq);
        mb_ts_pop_active_goal(s);
        res.status = st;
        res.resolved_ty = (st == MB_SOLVE_OK) ? mb_ts_deep_resolve(s, norm_eq) : MB_TY_ID_NONE;
        res.candidate_count = 1u;
        if (out_res != NULL) {
            *out_res = res;
        }
        return st;
    }
    if (assumption_matches > 1u) {
        mb_ts_pop_active_goal(s);
        res.status = MB_SOLVE_AMBIGUOUS;
        res.candidate_count = assumption_matches;
        if (out_res != NULL) {
            *out_res = res;
        }
        return MB_SOLVE_AMBIGUOUS;
    }

    /* 2. Probe all matching trait impls */
    for (size_t link = mb_ts_impl_head(s, trait_name, trait_arg_count);
         link != 0u; link = s->impl_next[link - 1u]) {
        MbTsSnapshot snap;
        MbTyId raw_assoc = MB_TY_ID_NONE;
        MbSolveStatus cs;
        i = link - 1u;
        snap = mb_ts_snapshot(s);
        cs = mb_ts_try_project_via_impl(
            s, &s->trait_impls[i], norm_self, norm_args, trait_arg_count, assoc_name, &raw_assoc
        );
        if (cs == MB_SOLVE_OK) {
            mb_ts_rank_impl(s, snap, i, &rank, &winning_impl_idx, &match_count);
        }
        mb_ts_rollback(s, snap);

        if (cs == MB_SOLVE_AMBIGUOUS) {
            ambiguous_count += 1u;
        } else if (cs == MB_SOLVE_CYCLE) {
            hit_cycle = true;
        } else if (cs == MB_SOLVE_OVERFLOW) {
            hit_overflow = true;
        } else if (cs == MB_SOLVE_SUPER_MISSING) {
            hit_super_missing = true;
        }
    }

    if (match_count > 1u || (match_count >= 1u && ambiguous_count > 0u)
        || (match_count == 0u && ambiguous_count > 0u)) {
        mb_ts_pop_active_goal(s);
        res.status = MB_SOLVE_AMBIGUOUS;
        res.candidate_count = match_count + ambiguous_count;
        if (out_res != NULL) {
            *out_res = res;
        }
        return MB_SOLVE_AMBIGUOUS;
    }

    if (match_count == 1u) {
        const MbTsTraitImpl *winner = &s->trait_impls[winning_impl_idx];
        MbTsSnapshot snap = mb_ts_snapshot(s);
        MbTyId raw_assoc = MB_TY_ID_NONE;
        MbTyId norm_assoc = MB_TY_ID_NONE;
        MbSolveStatus final_st = mb_ts_try_project_via_impl(
            s, winner, norm_self, norm_args, trait_arg_count, assoc_name, &raw_assoc
        );
        if (final_st == MB_SOLVE_OK) {
            final_st = mb_ts_normalize(s, raw_assoc, &norm_assoc);
        }
        if (final_st == MB_SOLVE_OK) {
            mb_ts_commit(s, snap);
            res.status = MB_SOLVE_OK;
            res.resolved_ty = mb_ts_deep_resolve(s, norm_assoc);
            res.matched_impl_id = winner->impl_id;
            res.candidate_count = 1u;
        } else {
            mb_ts_rollback(s, snap);
            res.status = final_st;
        }
        mb_ts_pop_active_goal(s);
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    mb_ts_pop_active_goal(s);
    if (hit_cycle) {
        res.status = MB_SOLVE_CYCLE;
    } else if (hit_overflow) {
        res.status = MB_SOLVE_OVERFLOW;
    } else if (hit_super_missing) {
        res.status = MB_SOLVE_SUPER_MISSING;
    } else {
        res.status = MB_SOLVE_NO_IMPL;
    }
    if (out_res != NULL) {
        *out_res = res;
    }
    return res.status;
}

/* =========================================================================
 * Method Resolution + Auto-Ref / Auto-Deref Chain (`mb_resolve_method_call`)
 * ========================================================================= */

typedef struct MbTsDerefStep {
    MbTyId ty;
    uint32_t deref_steps;
    bool unsized_array;
    bool can_borrow_mutably;
} MbTsDerefStep;

static bool mb_ts_trait_in_scope(const MbTsMethodQuery *q, MbStr trait_name) {
    size_t i;
    if (q->all_traits_in_scope) {
        return true;
    }
    for (i = 0u; i < q->in_scope_trait_count; i += 1u) {
        if (mb_str_eq(q->in_scope_traits[i], trait_name)) {
            return true;
        }
    }
    return false;
}

/*
 * Check if a method's `self_kind` matches receiver type `step_ty` at adjustment `adj`.
 * Returns the target type that the impl's `target_ty` must unify with, or MB_TY_ID_NONE.
 */
static MbTyId mb_ts_adj_target_ty(
    MbTraitSolver *s,
    MbTyId step_ty,
    MbAutoRefKind adj,
    MbSelfKind self_kind
) {
    if (self_kind == MB_SELF_NONE) {
        return MB_TY_ID_NONE;
    }
    if (adj == MB_AUTOREF_NONE) {
        return (self_kind == MB_SELF_VAL) ? step_ty : MB_TY_ID_NONE;
    }
    if (adj == MB_AUTOREF_REF) {
        if (self_kind == MB_SELF_REF) {
            return step_ty;
        }
        if (self_kind == MB_SELF_VAL) {
            return mb_ts_ty_ref(s, false, step_ty);
        }
        return MB_TY_ID_NONE;
    }
    /* MB_AUTOREF_REF_MUT */
    if (self_kind == MB_SELF_REF_MUT) {
        return step_ty;
    }
    if (self_kind == MB_SELF_VAL) {
        return mb_ts_ty_ref(s, true, step_ty);
    }
    return MB_TY_ID_NONE;
}

static MbTsSubstEntry *mb_ts_combine_subst(
    MbTraitSolver *s,
    const MbTsSubstEntry *outer,
    size_t outer_count,
    const MbTsGenericParam *inner_generics,
    size_t inner_count,
    size_t *out_total
) {
    if (inner_count > SIZE_MAX - outer_count) { mb_ts_oom("combined substitution"); }
    size_t total = outer_count + inner_count;
    MbTsSubstEntry *comb;
    size_t i;
    if (total == 0u) {
        *out_total = 0u;
        return NULL;
    }
    comb = (MbTsSubstEntry *)mb_arena_alloc_array(s->arena, total, sizeof(MbTsSubstEntry), 8u);
    for (i = 0u; i < outer_count; i += 1u) {
        comb[i] = outer[i];
    }
    for (i = 0u; i < inner_count; i += 1u) {
        comb[outer_count + i].param_idx = inner_generics[i].idx;
        comb[outer_count + i].is_const = inner_generics[i].is_const;
        comb[outer_count + i].replacement = mb_ts_ty_var(
            s, inner_generics[i].is_const ? MB_TVK_CONST : MB_TVK_GENERAL, NULL
        );
    }
    *out_total = total;
    return comb;
}

static MbMethodStatus mb_ts_finalize_method_call(
    MbTraitSolver *s,
    const MbTsMethodSig *method,
    const MbTsSubstEntry *impl_subst,
    size_t impl_subst_count,
    const MbTyId *explicit_type_args,
    size_t explicit_type_arg_count,
    const MbTyId *arg_tys,
    size_t arg_count,
    MbTyId expected_ret_ty,
    MbTsMethodResult *res
) {
    size_t total_subst_count = 0u;
    MbTsSubstEntry *subst;
    size_t i;
    MbTyId inst_ret;
    MbTyId norm_ret;
    MbSolveStatus ws;
    MbUnifyStatus us;

    if (arg_count != method->param_count || (arg_count != 0u && arg_tys == NULL) ||
        (explicit_type_arg_count != 0u && explicit_type_args == NULL)) {
        res->status = MB_METHOD_ERR_ARG_COUNT;
        return MB_METHOD_ERR_ARG_COUNT;
    }
    if (explicit_type_arg_count > method->generic_count) {
        res->status = MB_METHOD_ERR_ARG_COUNT;
        return MB_METHOD_ERR_ARG_COUNT;
    }

    subst = mb_ts_combine_subst(
        s, impl_subst, impl_subst_count, method->generics, method->generic_count, &total_subst_count
    );

    /* Unify explicit turbofish args for method generics */
    for (i = 0u; i < explicit_type_arg_count; i += 1u) {
        us = mb_ts_unify(s, subst[impl_subst_count + i].replacement, explicit_type_args[i]);
        if (us != MB_UNIFY_OK) {
            res->failed_unify_status = us;
            res->status = MB_METHOD_ERR_ARG_TYPE;
            return MB_METHOD_ERR_ARG_TYPE;
        }
    }

    /* Unify explicit arguments with method parameter types */
    for (i = 0u; i < arg_count; i += 1u) {
        MbTyId inst_param = mb_ts_subst_type(s, method->param_tys[i], subst, total_subst_count);
        us = mb_ts_unify(s, inst_param, arg_tys[i]);
        if (us != MB_UNIFY_OK) {
            res->failed_unify_status = us;
            res->status = MB_METHOD_ERR_ARG_TYPE;
            return MB_METHOD_ERR_ARG_TYPE;
        }
    }

    /* Optional expected return type constraint */
    inst_ret = mb_ts_subst_type(s, method->ret_ty, subst, total_subst_count);
    if (expected_ret_ty != MB_TY_ID_NONE) {
        us = mb_ts_unify(s, inst_ret, expected_ret_ty);
        if (us != MB_UNIFY_OK) {
            res->failed_unify_status = us;
            res->status = MB_METHOD_ERR_ARG_TYPE;
            return MB_METHOD_ERR_ARG_TYPE;
        }
    }

    /* Solve method-level where predicates */
    ws = mb_ts_check_where_preds(s, method->where_preds, method->where_count, subst, total_subst_count);
    if (ws != MB_SOLVE_OK) {
        res->failed_obligation_status = ws;
        res->status = (ws == MB_SOLVE_AMBIGUOUS) ? MB_METHOD_ERR_AMBIGUOUS
            : ((ws == MB_SOLVE_OVERFLOW) ? MB_METHOD_ERR_OVERFLOW : MB_METHOD_ERR_OBLIGATION);
        return res->status;
    }

    /* Normalize return type */
    ws = mb_ts_normalize(s, inst_ret, &norm_ret);
    if (ws != MB_SOLVE_OK) {
        res->failed_obligation_status = ws;
        res->status = (ws == MB_SOLVE_AMBIGUOUS) ? MB_METHOD_ERR_AMBIGUOUS
            : ((ws == MB_SOLVE_OVERFLOW) ? MB_METHOD_ERR_OVERFLOW : MB_METHOD_ERR_OBLIGATION);
        return res->status;
    }

    res->ret_ty = mb_ts_deep_resolve(s, norm_ret);
    res->ast_fn_idx = method->ast_fn_idx;
    res->resolved_self_kind = method->self_kind;
    res->status = MB_METHOD_OK;
    return MB_METHOD_OK;
}

typedef struct MbTsMethodLink {
    size_t impl_idx;
    size_t next;
} MbTsMethodLink;

/* Reverse insertion keeps registration order. Each bucket lists an impl once,
 * even for overrides, duplicate names or collisions. The probe still checks
 * exact names and visits methods within an impl in declaration order. */
static size_t mb_ts_method_head(MbTraitSolver *s, MbTsMethodIndex *index, MbStr name) {
    if (index->heads == NULL) {
        bool inherent = index == &s->inherent_methods;
        size_t count = inherent ? s->inherent_impl_count : s->trait_impl_count;
        size_t len = 0u;
        size_t cap = 0u;
        if (count == 0u) { return 0u; }
        if (count > SIZE_MAX / 4u / sizeof(size_t)) { mb_ts_oom("method buckets"); }
        index->bucket_count = count * 4u;
        index->heads = calloc(index->bucket_count, sizeof(size_t));
        if (index->heads == NULL) { mb_ts_oom("method buckets"); }
        for (size_t i = count; i-- > 0u;) {
            const MbTsMethodSig *methods;
            size_t n;
            const MbTsTraitDef *def = NULL;
            if (inherent) {
                methods = s->inherent_impls[i].methods;
                n = s->inherent_impls[i].method_count;
            } else {
                methods = s->trait_impls[i].methods;
                n = s->trait_impls[i].method_count;
                def = mb_ts_find_trait(s, s->trait_impls[i].trait_name);
            }
            size_t total = n + (def == NULL ? 0u : def->method_count);
            for (size_t m = 0u; m < total; m += 1u) {
                MbStr key = m < n ? methods[m].name : def->methods[m - n].name;
                size_t *head = &index->heads[mb_ts_name_hash(key) % index->bucket_count];
                if (*head != 0u && index->links[*head - 1u].impl_idx == i) { continue; }
                index->links = mb_ts_grow_array(index->links, &cap, len + 1u,
                                                sizeof(*index->links), "method links");
                index->links[len++] = (MbTsMethodLink){ i, *head };
                *head = len;
            }
        }
    }
    return index->heads[mb_ts_name_hash(name) % index->bucket_count];
}

static bool mb_ts_find_method_for_trait_impl(
    const MbTraitSolver *s,
    const MbTsTraitImpl *impl,
    MbStr method_name,
    const MbTsMethodSig **out_method,
    size_t *out_method_idx,
    bool *out_from_trait_def
) {
    size_t i;
    const MbTsTraitDef *tdef;
    for (i = 0u; i < impl->method_count; i += 1u) {
        if (mb_str_eq(impl->methods[i].name, method_name)) {
            *out_method = &impl->methods[i];
            *out_method_idx = i;
            *out_from_trait_def = false;
            return true;
        }
    }
    tdef = mb_ts_find_trait(s, impl->trait_name);
    if (tdef != NULL) {
        for (i = 0u; i < tdef->method_count; i += 1u) {
            if (mb_str_eq(tdef->methods[i].name, method_name)) {
                *out_method = &tdef->methods[i];
                *out_method_idx = i;
                *out_from_trait_def = true;
                return true;
            }
        }
    }
    return false;
}

typedef struct MbTsTraitMethodCand {
    bool from_assumption;
    size_t impl_or_assumption_idx;
    size_t method_idx;
    bool method_from_trait_def;
    MbTsTraitRef assumed_ref;
} MbTsTraitMethodCand;

static MbSolveStatus mb_ts_probe_trait_impl_method(
    MbTraitSolver *s,
    const MbTsTraitImpl *impl,
    const MbTsMethodSig *method,
    bool from_trait_def,
    MbTyId req_target_ty,
    MbTyId expected_ret_ty,
    MbTsSubstEntry **out_subst,
    size_t *out_subst_count
) {
    MbTsSubstEntry *impl_subst;
    MbTyId inst_target;
    MbTyId *inst_targs = NULL;
    MbTsSubstEntry *method_outer_subst;
    size_t method_outer_count;
    size_t i;
    MbUnifyStatus us;
    MbSolveStatus ws;

    impl_subst = mb_ts_fresh_subst(s, impl->generics, impl->generic_count);
    inst_target = mb_ts_subst_type(s, impl->target_ty, impl_subst, impl->generic_count);

    us = mb_ts_unify(s, inst_target, req_target_ty);
    if (us != MB_UNIFY_OK) {
        return MB_SOLVE_NO_IMPL;
    }

    if (impl->trait_arg_count > 0u) {
        inst_targs = (MbTyId *)mb_arena_alloc_array(s->arena, impl->trait_arg_count, sizeof(MbTyId), 4u);
        for (i = 0u; i < impl->trait_arg_count; i += 1u) {
            inst_targs[i] = mb_ts_subst_type(s, impl->trait_args[i], impl_subst, impl->generic_count);
        }
    }

    if (from_trait_def) {
        method_outer_subst = mb_ts_build_trait_subst(
            s, inst_target, inst_targs, impl->trait_arg_count, &method_outer_count
        );
    } else {
        method_outer_subst = impl_subst;
        method_outer_count = impl->generic_count;
    }

    /*
     * If caller supplied expected_ret_ty (e.g. `let y: u64 = x.into()`),
     * unify it with the return type before proving impl where-clauses so
     * trait parameters like `U` in `impl<T, U: From<T>> Into<U> for T` are constrained!
     */
    if (expected_ret_ty != MB_TY_ID_NONE && method->generic_count == 0u) {
        MbTyId preview_ret = mb_ts_subst_type(s, method->ret_ty, method_outer_subst, method_outer_count);
        /* Only pre-unify if return type is not a projection depending on unchecked bounds */
        const MbTsType *rt = mb_ts_get_type(s, mb_ts_resolve_shallow(s, preview_ret));
        if (rt != NULL && rt->kind != MB_TS_TY_PROJ) {
            if (mb_ts_unify(s, preview_ret, expected_ret_ty) != MB_UNIFY_OK) {
                return MB_SOLVE_NO_IMPL;
            }
        }
    }

    ws = mb_ts_check_where_preds(s, impl->where_preds, impl->where_count, impl_subst, impl->generic_count);
    if (ws != MB_SOLVE_OK) {
        return ws;
    }

    ws = mb_ts_check_supertraits(s, impl->trait_name, inst_target, inst_targs, impl->trait_arg_count);
    if (ws != MB_SOLVE_OK) {
        return ws;
    }

    if (out_subst != NULL) {
        *out_subst = method_outer_subst;
    }
    if (out_subst_count != NULL) {
        *out_subst_count = method_outer_count;
    }
    return MB_SOLVE_OK;
}

/* Elaborate ParamEnv assumption (and its supertraits) for in-scope trait method matches */
static void mb_ts_probe_assumption_methods(
    MbTraitSolver *s,
    const MbTsMethodQuery *query,
    const MbTsTraitRef *assumed,
    MbTyId step_ty,
    MbAutoRefKind adj,
    uint32_t depth,
    size_t assumption_idx,
    size_t *match_count,
    MbTsTraitMethodCand *winner
) {
    const MbTsTraitDef *tdef;
    MbTsSubstEntry *subst;
    size_t subst_count;
    size_t i;

    if (depth > s->max_depth) {
        return;
    }
    tdef = mb_ts_find_trait(s, assumed->trait_name);
    if (tdef == NULL) {
        return;
    }

    if (mb_ts_trait_in_scope(query, assumed->trait_name)) {
        for (i = 0u; i < tdef->method_count; i += 1u) {
            MbTyId req_target;
            MbTsSnapshot snap;
            if (!mb_str_eq(tdef->methods[i].name, query->method_name)) {
                continue;
            }
            req_target = mb_ts_adj_target_ty(s, step_ty, adj, tdef->methods[i].self_kind);
            if (req_target == MB_TY_ID_NONE) {
                continue;
            }
            snap = mb_ts_snapshot(s);
            if (mb_ts_unify(s, assumed->self_ty, req_target) == MB_UNIFY_OK) {
                *match_count += 1u;
                winner->from_assumption = true;
                winner->impl_or_assumption_idx = assumption_idx;
                winner->method_idx = i;
                winner->method_from_trait_def = true;
                winner->assumed_ref = *assumed;
            }
            mb_ts_rollback(s, snap);
        }
    }

    if (tdef->supertrait_count == 0u) {
        return;
    }
    subst = mb_ts_build_trait_subst(
        s, assumed->self_ty, assumed->trait_args, assumed->trait_arg_count, &subst_count
    );
    for (i = 0u; i < tdef->supertrait_count; i += 1u) {
        MbTsTraitRef sup = mb_ts_subst_trait_ref(s, &tdef->supertraits[i], subst, subst_count);
        mb_ts_probe_assumption_methods(
            s, query, &sup, step_ty, adj, depth + 1u, assumption_idx, match_count, winner
        );
    }
}

MbMethodStatus mb_resolve_method_call(
    MbTraitSolver *s,
    const MbTsMethodQuery *query,
    MbTsMethodResult *out_res
) {
    MbTsMethodResult res;
    MbTsDerefStep steps[MB_TS_MAX_DEREF_STEPS + 2u];
    size_t step_count = 0u;
    bool hit_deref_cycle = false;
    bool hit_deref_overflow = false;
    bool can_borrow_mutably = true;
    MbTyId cur;
    size_t i;
    size_t j;
    MbAutoRefKind adj_order[3];

    memset(&res, 0, sizeof(res));
    res.impl_id = -1;
    res.ast_fn_idx = -1;
    res.matched_recv_ty = MB_TY_ID_NONE;
    res.ret_ty = MB_TY_ID_NONE;

    if (s == NULL || query == NULL ||
        (!query->all_traits_in_scope && query->in_scope_trait_count != 0u && query->in_scope_traits == NULL)) {
        res.status = MB_METHOD_ERR_NOT_FOUND;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    adj_order[0] = MB_AUTOREF_NONE;
    adj_order[1] = MB_AUTOREF_REF;
    adj_order[2] = MB_AUTOREF_REF_MUT;

    /* ---------------------------------------------------------------------
     * Step 1: Build Cycle-Guarded Auto-Deref + Unsized Array Coercion Chain
     * --------------------------------------------------------------------- */
    cur = mb_ts_deep_resolve(s, query->recv_ty);
    while (step_count < MB_TS_MAX_DEREF_STEPS) {
        const MbTsType *ct;
        bool seen = false;
        MbTyId next = MB_TY_ID_NONE;

        for (i = 0u; i < step_count; i += 1u) {
            if (mb_ts_type_eq(s, steps[i].ty, cur)) {
                seen = true;
                break;
            }
        }
        if (seen) {
            hit_deref_cycle = true;
            break;
        }

        steps[step_count].ty = cur;
        steps[step_count].deref_steps = (uint32_t)step_count;
        steps[step_count].unsized_array = false;
        steps[step_count].can_borrow_mutably = can_borrow_mutably;
        res.deref_chain[step_count] = cur;
        step_count += 1u;

        ct = mb_ts_get_type(s, mb_ts_resolve_shallow(s, cur));
        if (ct == NULL) {
            break;
        }
        if (ct->kind == MB_TS_TY_REF) {
            /* Built-in reference deref: &T / &mut T -> T */
            can_borrow_mutably = can_borrow_mutably && ct->is_mut;
            next = mb_ts_deep_resolve(s, ct->inner);
        } else {
            /* Trait Deref::Target projection */
            MbTsSnapshot dsnap = mb_ts_snapshot(s);
            MbTsProjResult pr;
            MbSolveStatus ds = mb_project_assoc(
                s, cur, mb_str_from_cstr("Deref"), NULL, 0u, mb_str_from_cstr("Target"), &pr
            );
            if (ds == MB_SOLVE_OK && pr.resolved_ty != MB_TY_ID_NONE) {
                mb_ts_commit(s, dsnap);
                next = mb_ts_deep_resolve(s, pr.resolved_ty);
                if (can_borrow_mutably) {
                    MbTsTraitRef mut_goal = { cur, mb_str_from_cstr("DerefMut"), NULL, 0u };
                    MbTsSnapshot mut_snap = mb_ts_snapshot(s);
                    can_borrow_mutably = mb_solve_obligation(s, &mut_goal, NULL) == MB_SOLVE_OK;
                    mb_ts_rollback(s, mut_snap);
                }
            } else {
                mb_ts_rollback(s, dsnap);
                if (ds == MB_SOLVE_CYCLE) {
                    hit_deref_cycle = true;
                } else if (ds == MB_SOLVE_OVERFLOW) {
                    hit_deref_overflow = true;
                }
                break;
            }
        }
        cur = next;
    }

    if (step_count == MB_TS_MAX_DEREF_STEPS) {
        hit_deref_overflow = true;
    }

    /* Final unsized coercion step: [T; N] -> [T] (covers both [T; N] and &[T; N]) */
    if (!hit_deref_cycle && !hit_deref_overflow && step_count > 0u) {
        MbTyId last_ty = steps[step_count - 1u].ty;
        const MbTsType *lt = mb_ts_get_type(s, mb_ts_resolve_shallow(s, last_ty));
        if (lt != NULL && lt->kind == MB_TS_TY_ARRAY) {
            MbTyId slice_ty = mb_ts_ty_slice(s, lt->inner);
            steps[step_count].ty = slice_ty;
            steps[step_count].deref_steps = steps[step_count - 1u].deref_steps;
            steps[step_count].unsized_array = true;
            steps[step_count].can_borrow_mutably = steps[step_count - 1u].can_borrow_mutably;
            res.deref_chain[step_count] = slice_ty;
            step_count += 1u;
        }
    }
    res.deref_chain_len = step_count;
    size_t inherent_head = mb_ts_method_head(s, &s->inherent_methods, query->method_name);
    size_t trait_head = mb_ts_method_head(s, &s->trait_methods, query->method_name);

    /* ---------------------------------------------------------------------
     * Step 2: Exact Rust Probe Order (rustc probe.rs `pick_all_method`):
     *   For each deref step S_i:
     *     For each autoref in [ByVal, &S_i, &mut S_i] (unsize step skips ByVal):
     *       Group 0: Inherent methods on (S_i, adj)
     *       Group 1: In-scope trait, ParamEnv & blanket methods on (S_i, adj)
     * --------------------------------------------------------------------- */
    for (i = 0u; i < step_count; i += 1u) {
        size_t a;
        for (a = 0u; a < 3u; a += 1u) {
            MbAutoRefKind adj = adj_order[a];

            /* Unsized coercion ([T; N] -> [T]) only probes autoref (&[T], &mut [T]) */
            if ((steps[i].unsized_array && adj == MB_AUTOREF_NONE) ||
                (adj == MB_AUTOREF_REF_MUT && !steps[i].can_borrow_mutably)) {
                continue;
            }

            /* ---- Group 0: Inherent methods ---- */
            {
                size_t match_count = 0u;
                size_t win_impl_idx = 0u;
                size_t win_meth_idx = 0u;

                for (size_t k = inherent_head; k != 0u; k = s->inherent_methods.links[k - 1u].next) {
                    j = s->inherent_methods.links[k - 1u].impl_idx;
                    const MbTsInherentImpl *imp = &s->inherent_impls[j];
                    size_t m;
                    for (m = 0u; m < imp->method_count; m += 1u) {
                        MbTyId req_target;
                        MbTsSnapshot snap;
                        MbTsSubstEntry *subst;
                        MbTyId inst_target;
                        if (!mb_str_eq(imp->methods[m].name, query->method_name)) {
                            continue;
                        }
                        req_target = mb_ts_adj_target_ty(s, steps[i].ty, adj, imp->methods[m].self_kind);
                        if (req_target == MB_TY_ID_NONE) {
                            continue;
                        }
                        snap = mb_ts_snapshot(s);
                        subst = mb_ts_fresh_subst(s, imp->generics, imp->generic_count);
                        inst_target = mb_ts_subst_type(s, imp->target_ty, subst, imp->generic_count);
                        if (mb_ts_unify(s, inst_target, req_target) == MB_UNIFY_OK) {
                            MbSolveStatus ws = mb_ts_check_where_preds(
                                s, imp->where_preds, imp->where_count, subst, imp->generic_count
                            );
                            if (ws == MB_SOLVE_OK) {
                                match_count += 1u;
                                win_impl_idx = j;
                                win_meth_idx = m;
                            }
                        }
                        mb_ts_rollback(s, snap);
                    }
                }

                if (match_count > 1u) {
                    res.status = MB_METHOD_ERR_AMBIGUOUS;
                    if (out_res != NULL) {
                        *out_res = res;
                    }
                    return res.status;
                }
                if (match_count == 1u) {
                    const MbTsInherentImpl *imp = &s->inherent_impls[win_impl_idx];
                    const MbTsMethodSig *meth = &imp->methods[win_meth_idx];
                    MbTyId req_target = mb_ts_adj_target_ty(s, steps[i].ty, adj, meth->self_kind);
                    MbTsSnapshot snap = mb_ts_snapshot(s);
                    MbTsSubstEntry *subst = mb_ts_fresh_subst(s, imp->generics, imp->generic_count);
                    MbTyId inst_target = mb_ts_subst_type(s, imp->target_ty, subst, imp->generic_count);
                    MbMethodStatus ms;

                    (void)mb_ts_unify(s, inst_target, req_target);
                    (void)mb_ts_check_where_preds(s, imp->where_preds, imp->where_count, subst, imp->generic_count);

                    res.is_trait_method = false;
                    res.via_blanket = false;
                    res.impl_id = imp->impl_id;
                    res.method_idx = win_meth_idx;
                    res.deref_steps = steps[i].deref_steps;
                    res.unsized_array_coercion = steps[i].unsized_array;
                    res.autoref = adj;
                    res.matched_recv_ty = mb_ts_deep_resolve(s, steps[i].ty);

                    ms = mb_ts_finalize_method_call(
                        s, meth, subst, imp->generic_count,
                        query->explicit_type_args, query->explicit_type_arg_count,
                        query->arg_tys, query->arg_count,
                        query->expected_ret_ty, &res
                    );
                    if (ms == MB_METHOD_OK) {
                        res.matched_recv_ty = mb_ts_deep_resolve(s, steps[i].ty);
                        mb_ts_commit(s, snap);
                    } else {
                        mb_ts_rollback(s, snap);
                    }
                    if (out_res != NULL) {
                        *out_res = res;
                    }
                    return ms;
                }
            }

            /* ---- Group 1: In-scope trait, ParamEnv & blanket impl methods ---- */
            {
                size_t match_count = 0u;
                size_t ambiguous_count = 0u;
                MbTsTraitMethodCand winner;
                memset(&winner, 0, sizeof(winner));

                /* 1a. ParamEnv assumptions */
                for (j = 0u; j < s->assumption_count; j += 1u) {
                    if (s->assumptions[j].kind != MB_PRED_TRAIT) {
                        continue;
                    }
                    mb_ts_probe_assumption_methods(
                        s, query, &s->assumptions[j].trait_ref, steps[i].ty, adj, 0u, j,
                        &match_count, &winner
                    );
                }

                /* 1b. Global concrete, generic, and blanket trait impls */
                for (size_t k = trait_head; k != 0u; k = s->trait_methods.links[k - 1u].next) {
                    j = s->trait_methods.links[k - 1u].impl_idx;
                    const MbTsTraitImpl *imp = &s->trait_impls[j];
                    const MbTsMethodSig *meth = NULL;
                    size_t meth_idx = 0u;
                    bool from_trait_def = false;
                    MbTyId req_target;
                    MbTsSnapshot snap;
                    MbSolveStatus ps;

                    if (!mb_ts_trait_in_scope(query, imp->trait_name)) {
                        continue;
                    }
                    if (!mb_ts_find_method_for_trait_impl(
                            s, imp, query->method_name, &meth, &meth_idx, &from_trait_def)) {
                        continue;
                    }
                    req_target = mb_ts_adj_target_ty(s, steps[i].ty, adj, meth->self_kind);
                    if (req_target == MB_TY_ID_NONE) {
                        continue;
                    }

                    snap = mb_ts_snapshot(s);
                    ps = mb_ts_probe_trait_impl_method(
                        s, imp, meth, from_trait_def, req_target, query->expected_ret_ty, NULL, NULL
                    );
                    mb_ts_rollback(s, snap);

                    if (ps == MB_SOLVE_OK) {
                        if (match_count > 0u && !winner.from_assumption) {
                            const MbTsTraitImpl *prev = &s->trait_impls[winner.impl_or_assumption_idx];
                            if (mb_str_eq(imp->trait_name, prev->trait_name)) {
                                bool prev_default = winner.method_from_trait_def ||
                                                    prev->methods[winner.method_idx].is_default;
                                int priority = mb_ts_impl_priority(imp, from_trait_def || meth->is_default,
                                                                   prev, prev_default);
                                if (priority < 0) { continue; }
                                if (priority > 0 && match_count == 1u) { match_count = 0u; }
                            }
                        }
                        match_count += 1u;
                        winner.from_assumption = false;
                        winner.impl_or_assumption_idx = j;
                        winner.method_idx = meth_idx;
                        winner.method_from_trait_def = from_trait_def;
                    } else if (ps == MB_SOLVE_AMBIGUOUS) {
                        ambiguous_count += 1u;
                    }
                }

                if (match_count > 1u || ambiguous_count > 0u) {
                    res.status = MB_METHOD_ERR_AMBIGUOUS;
                    if (out_res != NULL) {
                        *out_res = res;
                    }
                    return res.status;
                }

                if (match_count == 1u) {
                    MbTsSnapshot snap = mb_ts_snapshot(s);
                    MbMethodStatus ms;

                    res.is_trait_method = true;
                    res.deref_steps = steps[i].deref_steps;
                    res.unsized_array_coercion = steps[i].unsized_array;
                    res.autoref = adj;
                    res.matched_recv_ty = mb_ts_deep_resolve(s, steps[i].ty);

                    if (winner.from_assumption) {
                        const MbTsTraitDef *tdef = mb_ts_find_trait(s, winner.assumed_ref.trait_name);
                        const MbTsMethodSig *meth = &tdef->methods[winner.method_idx];
                        MbTyId req_target = mb_ts_adj_target_ty(s, steps[i].ty, adj, meth->self_kind);
                        size_t outer_count = 0u;
                        MbTsSubstEntry *outer_subst;

                        (void)mb_ts_unify(s, winner.assumed_ref.self_ty, req_target);
                        outer_subst = mb_ts_build_trait_subst(
                            s, winner.assumed_ref.self_ty,
                            winner.assumed_ref.trait_args, winner.assumed_ref.trait_arg_count,
                            &outer_count
                        );
                        res.trait_name = winner.assumed_ref.trait_name;
                        res.impl_id = -1;
                        res.method_idx = winner.method_idx;
                        res.via_blanket = false;

                        ms = mb_ts_finalize_method_call(
                            s, meth, outer_subst, outer_count,
                            query->explicit_type_args, query->explicit_type_arg_count,
                            query->arg_tys, query->arg_count,
                            query->expected_ret_ty, &res
                        );
                    } else {
                        const MbTsTraitImpl *imp = &s->trait_impls[winner.impl_or_assumption_idx];
                        const MbTsTraitDef *tdef = mb_ts_find_trait(s, imp->trait_name);
                        const MbTsMethodSig *meth = winner.method_from_trait_def
                            ? &tdef->methods[winner.method_idx]
                            : &imp->methods[winner.method_idx];
                        MbTyId req_target = mb_ts_adj_target_ty(s, steps[i].ty, adj, meth->self_kind);
                        MbTsSubstEntry *outer_subst = NULL;
                        size_t outer_count = 0u;

                        (void)mb_ts_probe_trait_impl_method(
                            s, imp, meth, winner.method_from_trait_def, req_target,
                            query->expected_ret_ty, &outer_subst, &outer_count
                        );
                        res.trait_name = imp->trait_name;
                        res.impl_id = imp->impl_id;
                        res.method_idx = winner.method_idx;
                        res.via_blanket = imp->is_blanket;

                        ms = mb_ts_finalize_method_call(
                            s, meth, outer_subst, outer_count,
                            query->explicit_type_args, query->explicit_type_arg_count,
                            query->arg_tys, query->arg_count,
                            query->expected_ret_ty, &res
                        );
                    }

                    if (ms == MB_METHOD_OK) {
                        res.matched_recv_ty = mb_ts_deep_resolve(s, steps[i].ty);
                        mb_ts_commit(s, snap);
                    } else {
                        mb_ts_rollback(s, snap);
                    }
                    if (out_res != NULL) {
                        *out_res = res;
                    }
                    return ms;
                }
            }
        }
    }

    if (hit_deref_cycle) {
        res.status = MB_METHOD_ERR_DEREF_CYCLE;
    } else if (hit_deref_overflow) {
        res.status = MB_METHOD_ERR_OVERFLOW;
    } else {
        res.status = MB_METHOD_ERR_NOT_FOUND;
    }
    if (out_res != NULL) {
        *out_res = res;
    }
    return res.status;
}

/* =========================================================================
 * Inherent Associated Function Resolution (`Vec::new()`, `Option::Some(v)`)
 * ========================================================================= */

MbMethodStatus mb_resolve_assoc_fn(
    MbTraitSolver *s,
    MbTyId target_ty,
    MbStr fn_name,
    const MbTyId *explicit_type_args,
    size_t explicit_type_arg_count,
    const MbTyId *arg_tys,
    size_t arg_count,
    MbTyId expected_ret_ty,
    MbTsMethodResult *out_res
) {
    MbTsMethodResult res;
    size_t j;
    size_t match_count = 0u;
    size_t win_impl_idx = 0u;
    size_t win_meth_idx = 0u;

    memset(&res, 0, sizeof(res));
    res.impl_id = -1;
    res.ast_fn_idx = -1;
    res.matched_recv_ty = MB_TY_ID_NONE;
    res.ret_ty = MB_TY_ID_NONE;

    if (s == NULL) {
        res.status = MB_METHOD_ERR_NOT_FOUND;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    for (size_t k = mb_ts_method_head(s, &s->inherent_methods, fn_name); k != 0u;
         k = s->inherent_methods.links[k - 1u].next) {
        j = s->inherent_methods.links[k - 1u].impl_idx;
        const MbTsInherentImpl *imp = &s->inherent_impls[j];
        size_t m;
        for (m = 0u; m < imp->method_count; m += 1u) {
            MbTsSnapshot snap;
            MbTsSubstEntry *subst;
            MbTyId inst_target;
            if (imp->methods[m].self_kind != MB_SELF_NONE) {
                continue;
            }
            if (!mb_str_eq(imp->methods[m].name, fn_name)) {
                continue;
            }
            snap = mb_ts_snapshot(s);
            subst = mb_ts_fresh_subst(s, imp->generics, imp->generic_count);
            inst_target = mb_ts_subst_type(s, imp->target_ty, subst, imp->generic_count);
            if (mb_ts_unify(s, inst_target, target_ty) == MB_UNIFY_OK) {
                MbSolveStatus ws = mb_ts_check_where_preds(
                    s, imp->where_preds, imp->where_count, subst, imp->generic_count
                );
                if (ws == MB_SOLVE_OK) {
                    match_count += 1u;
                    win_impl_idx = j;
                    win_meth_idx = m;
                }
            }
            mb_ts_rollback(s, snap);
        }
    }

    if (match_count > 1u) {
        res.status = MB_METHOD_ERR_AMBIGUOUS;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }
    if (match_count == 0u) {
        res.status = MB_METHOD_ERR_NOT_FOUND;
        if (out_res != NULL) {
            *out_res = res;
        }
        return res.status;
    }

    {
        const MbTsInherentImpl *imp = &s->inherent_impls[win_impl_idx];
        const MbTsMethodSig *meth = &imp->methods[win_meth_idx];
        MbTsSnapshot snap = mb_ts_snapshot(s);
        MbTsSubstEntry *subst = mb_ts_fresh_subst(s, imp->generics, imp->generic_count);
        MbTyId inst_target = mb_ts_subst_type(s, imp->target_ty, subst, imp->generic_count);
        MbMethodStatus ms;

        (void)mb_ts_unify(s, inst_target, target_ty);
        (void)mb_ts_check_where_preds(s, imp->where_preds, imp->where_count, subst, imp->generic_count);

        res.impl_id = imp->impl_id;
        res.method_idx = win_meth_idx;
        res.matched_recv_ty = mb_ts_deep_resolve(s, target_ty);

        ms = mb_ts_finalize_method_call(
            s, meth, subst, imp->generic_count,
            explicit_type_args, explicit_type_arg_count,
            arg_tys, arg_count,
            expected_ret_ty, &res
        );
        if (ms == MB_METHOD_OK) {
            res.matched_recv_ty = mb_ts_deep_resolve(s, target_ty);
            mb_ts_commit(s, snap);
        } else {
            mb_ts_rollback(s, snap);
        }
        if (out_res != NULL) {
            *out_res = res;
        }
        return ms;
    }
}

/* =========================================================================
 * AST Integration (`ast.h` <-> `MbTyId`)
 * ========================================================================= */

MbTyId mb_ts_from_ast_type(
    MbTraitSolver *s,
    const MbType *ast_ty,
    const MbTsGenericParam *scope_params,
    size_t scope_param_count
) {
    size_t i;
    if (s == NULL || ast_ty == NULL || (scope_param_count != 0u && scope_params == NULL) ||
        (ast_ty->type_arg_count != 0u && ast_ty->type_args == NULL) ||
        (ast_ty->projection_trait_arg_count != 0u && ast_ty->projection_trait_args == NULL)) {
        return MB_TY_ID_NONE;
    }

    switch (ast_ty->kind) {
        case MB_TY_INFER:
            return mb_ts_ty_var(s, MB_TVK_GENERAL, NULL);

        case MB_TY_PRIM:
            return mb_ts_ty_prim(s, ast_ty->prim);

        case MB_TY_CONST_VAL:
            return mb_ts_ty_const_val(s, ast_ty->const_is_bool ? MB_PRIM_BOOL : ast_ty->prim, ast_ty->array_len);

        case MB_TY_TYPE_PARAM:
            for (i = 0u; i < scope_param_count; i += 1u) {
                if (mb_str_eq(scope_params[i].name, ast_ty->name)) {
                    if (scope_params[i].is_const) {
                        return mb_ts_ty_const_param(s, scope_params[i].idx, scope_params[i].name);
                    }
                    return mb_ts_ty_param(s, scope_params[i].idx, scope_params[i].name);
                }
            }
            return mb_ts_ty_param(s, 0u, ast_ty->name);

        case MB_TY_NAMED: {
            MbTyId *args = NULL;
            if (ast_ty->type_arg_count > 0u) {
                args = (MbTyId *)mb_arena_alloc_array(s->arena, ast_ty->type_arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < ast_ty->type_arg_count; i += 1u) {
                    args[i] = mb_ts_from_ast_type(s, ast_ty->type_args[i], scope_params, scope_param_count);
                }
            }
            return mb_ts_ty_adt(s, ast_ty->name, args, ast_ty->type_arg_count);
        }

        case MB_TY_REF:
            return mb_ts_ty_ref(
                s, ast_ty->is_mut,
                mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count)
            );

        case MB_TY_RAW_PTR:
            return mb_ts_ty_raw_ptr(
                s, ast_ty->is_mut,
                mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count)
            );

        case MB_TY_SLICE:
            return mb_ts_ty_slice(
                s, mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count)
            );

        case MB_TY_ARRAY: {
            MbTyId elem = mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count);
            MbTyId len_ty;
            if (ast_ty->array_len_const.len > 0u) {
                bool found = false;
                len_ty = MB_TY_ID_NONE;
                for (i = 0u; i < scope_param_count; i += 1u) {
                    if (scope_params[i].is_const && mb_str_eq(scope_params[i].name, ast_ty->array_len_const)) {
                        len_ty = mb_ts_ty_const_param(s, scope_params[i].idx, scope_params[i].name);
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    len_ty = mb_ts_ty_const_param(s, 0u, ast_ty->array_len_const);
                }
            } else {
                len_ty = mb_ts_ty_const_val(s, MB_PRIM_USIZE, ast_ty->array_len);
            }
            return mb_ts_ty_array(s, elem, len_ty);
        }

        case MB_TY_TUPLE: {
            MbTyId *elems = NULL;
            if (ast_ty->type_arg_count > 0u) {
                elems = (MbTyId *)mb_arena_alloc_array(s->arena, ast_ty->type_arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < ast_ty->type_arg_count; i += 1u) {
                    elems[i] = mb_ts_from_ast_type(s, ast_ty->type_args[i], scope_params, scope_param_count);
                }
            }
            return mb_ts_ty_tuple(s, elems, ast_ty->type_arg_count);
        }

        case MB_TY_FN_PTR: {
            MbTyId *params = NULL;
            MbTyId ret = mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count);
            if (ast_ty->type_arg_count > 0u) {
                params = (MbTyId *)mb_arena_alloc_array(s->arena, ast_ty->type_arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < ast_ty->type_arg_count; i += 1u) {
                    params[i] = mb_ts_from_ast_type(s, ast_ty->type_args[i], scope_params, scope_param_count);
                }
            }
            return mb_ts_ty_fn_ptr(s, params, ast_ty->type_arg_count, ret);
        }

        case MB_TY_ASSOC_PROJ: {
            MbTyId self_ty = mb_ts_from_ast_type(s, ast_ty->inner, scope_params, scope_param_count);
            MbStr trait_name = (ast_ty->path_seg_count > 0u && ast_ty->path_segs != NULL)
                ? ast_ty->path_segs[ast_ty->path_seg_count - 1u]
                : mb_str_empty();
            MbTyId *targs = NULL;
            if (ast_ty->projection_trait_arg_count > 0u) {
                targs = (MbTyId *)mb_arena_alloc_array(s->arena, ast_ty->projection_trait_arg_count, sizeof(MbTyId), 4u);
                for (i = 0u; i < ast_ty->projection_trait_arg_count; i += 1u) {
                    targs[i] = mb_ts_from_ast_type(s, ast_ty->projection_trait_args[i], scope_params, scope_param_count);
                }
            }
            return mb_ts_ty_proj(s, self_ty, trait_name, targs, ast_ty->projection_trait_arg_count, ast_ty->name);
        }

        case MB_TY_IMPL_TRAIT:
        case MB_TY_DYN_TRAIT:
            return mb_ts_ty_adt(s, ast_ty->name, NULL, 0u);
    }
    return MB_TY_ID_NONE;
}

MbType *mb_ts_to_ast_type(MbTraitSolver *s, MbArena *arena, MbTyId ty) {
    MbTyId resolved;
    const MbTsType *t;
    MbType *out;
    size_t i;

    if (s == NULL || arena == NULL || ty == MB_TY_ID_NONE) {
        return NULL;
    }
    resolved = mb_ts_resolve_shallow(s, ty);
    t = mb_ts_get_type(s, resolved);
    if (t == NULL) {
        return NULL;
    }

    out = (MbType *)mb_arena_alloc(arena, sizeof(MbType), 8u);
    out->resolved_sym_idx = -1;
    out->closure_id = -1;
    out->dyn_trait_idx = -1;

    switch (t->kind) {
        case MB_TS_TY_PRIM:
            out->kind = MB_TY_PRIM;
            out->prim = t->prim;
            return out;

        case MB_TS_TY_PARAM:
            out->kind = MB_TY_TYPE_PARAM;
            out->name = mb_arena_copy_str(arena, t->name);
            return out;

        case MB_TS_TY_VAR: {
            MbStrBuf sb;
            mb_strbuf_init(&sb);
            mb_strbuf_push_char(&sb, '?');
            mb_strbuf_push_u64(&sb, (uint64_t)mb_ts_find_var(s, t->var));
            out->kind = MB_TY_TYPE_PARAM;
            out->name = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return out;
        }

        case MB_TS_TY_CONST_VAL:
            /* Preserve the parser's literal representation through projection. */
            out->kind = MB_TY_CONST_VAL;
            out->prim = t->prim;
            out->const_is_bool = t->prim == MB_PRIM_BOOL;
            out->array_len = t->const_u64;
            return out;

        case MB_TS_TY_CONST_PARAM:
            out->kind = MB_TY_TYPE_PARAM;
            out->name = mb_arena_copy_str(arena, t->name);
            return out;

        case MB_TS_TY_REF:
            out->kind = MB_TY_REF;
            out->is_mut = t->is_mut;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            return out;

        case MB_TS_TY_RAW_PTR:
            out->kind = MB_TY_RAW_PTR;
            out->is_mut = t->is_mut;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            return out;

        case MB_TS_TY_SLICE:
            out->kind = MB_TY_SLICE;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            return out;

        case MB_TS_TY_ARRAY: {
            const MbTsType *lt = mb_ts_get_type(s, mb_ts_resolve_shallow(s, t->array_len));
            out->kind = MB_TY_ARRAY;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            if (lt != NULL && lt->kind == MB_TS_TY_CONST_VAL) {
                out->array_len = lt->const_u64;
            } else if (lt != NULL && lt->kind == MB_TS_TY_CONST_PARAM) {
                out->array_len_const = mb_arena_copy_str(arena, lt->name);
            }
            return out;
        }

        case MB_TS_TY_TUPLE:
            out->kind = MB_TY_TUPLE;
            out->type_arg_count = t->arg_count;
            if (t->arg_count > 0u) {
                out->type_args = (MbType **)mb_arena_alloc_array(arena, t->arg_count, sizeof(MbType *), 8u);
                for (i = 0u; i < t->arg_count; i += 1u) {
                    out->type_args[i] = mb_ts_to_ast_type(s, arena, t->args[i]);
                }
            }
            return out;

        case MB_TS_TY_ADT:
            out->kind = MB_TY_NAMED;
            out->name = mb_arena_copy_str(arena, t->name);
            out->type_arg_count = t->arg_count;
            if (t->arg_count > 0u) {
                out->type_args = (MbType **)mb_arena_alloc_array(arena, t->arg_count, sizeof(MbType *), 8u);
                for (i = 0u; i < t->arg_count; i += 1u) {
                    out->type_args[i] = mb_ts_to_ast_type(s, arena, t->args[i]);
                }
            }
            return out;

        case MB_TS_TY_FN_PTR:
            out->kind = MB_TY_FN_PTR;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            out->type_arg_count = t->arg_count;
            if (t->arg_count > 0u) {
                out->type_args = (MbType **)mb_arena_alloc_array(arena, t->arg_count, sizeof(MbType *), 8u);
                for (i = 0u; i < t->arg_count; i += 1u) {
                    out->type_args[i] = mb_ts_to_ast_type(s, arena, t->args[i]);
                }
            }
            return out;

        case MB_TS_TY_PROJ:
            out->kind = MB_TY_ASSOC_PROJ;
            out->inner = mb_ts_to_ast_type(s, arena, t->inner);
            out->name = mb_arena_copy_str(arena, t->assoc_name);
            out->path_segs = (MbStr *)mb_arena_alloc_array(arena, 1u, sizeof(MbStr), 8u);
            out->path_segs[0] = mb_arena_copy_str(arena, t->name);
            out->path_seg_count = 1u;
            out->projection_trait_arg_count = t->arg_count;
            if (t->arg_count > 0u) {
                out->projection_trait_args = (MbType **)mb_arena_alloc_array(arena, t->arg_count, sizeof(MbType *), 8u);
                for (i = 0u; i < t->arg_count; i += 1u) {
                    out->projection_trait_args[i] = mb_ts_to_ast_type(s, arena, t->args[i]);
                }
            }
            return out;
    }
    return out;
}

/* =========================================================================
 * Formatting & Diagnostics
 * ========================================================================= */

static void mb_ts_format_type_inner(MbTraitSolver *s, MbTyId ty, MbStrBuf *out, uint32_t depth) {
    const MbTsType *t;
    size_t i;

    if (depth > s->max_depth * 2u) {
        mb_strbuf_push_cstr(out, "<...>");
        return;
    }
    ty = mb_ts_resolve_shallow(s, ty);
    t = mb_ts_get_type(s, ty);
    if (t == NULL) {
        mb_strbuf_push_cstr(out, "<invalid>");
        return;
    }

    switch (t->kind) {
        case MB_TS_TY_PRIM:
            mb_strbuf_push_cstr(out, mb_ts_prim_name(t->prim));
            return;
        case MB_TS_TY_VAR: {
            MbTyVar root = mb_ts_find_var(s, t->var);
            if (root != MB_TY_VAR_NONE && s->vars[root].kind == MB_TVK_CONST) {
                mb_strbuf_push_cstr(out, "?c");
            } else if (root != MB_TY_VAR_NONE && s->vars[root].kind == MB_TVK_INT) {
                mb_strbuf_push_cstr(out, "?i");
            } else {
                mb_strbuf_push_char(out, '?');
            }
            mb_strbuf_push_u64(out, (uint64_t)root);
            return;
        }
        case MB_TS_TY_PARAM:
        case MB_TS_TY_CONST_PARAM:
            mb_strbuf_push_str(out, t->name);
            return;
        case MB_TS_TY_CONST_VAL:
            mb_strbuf_push_u64(out, t->const_u64);
            return;
        case MB_TS_TY_REF:
            mb_strbuf_push_cstr(out, t->is_mut ? "&mut " : "&");
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            return;
        case MB_TS_TY_RAW_PTR:
            mb_strbuf_push_cstr(out, t->is_mut ? "*mut " : "*const ");
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            return;
        case MB_TS_TY_SLICE:
            mb_strbuf_push_char(out, '[');
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            mb_strbuf_push_char(out, ']');
            return;
        case MB_TS_TY_ARRAY:
            mb_strbuf_push_char(out, '[');
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            mb_strbuf_push_cstr(out, "; ");
            mb_ts_format_type_inner(s, t->array_len, out, depth + 1u);
            mb_strbuf_push_char(out, ']');
            return;
        case MB_TS_TY_TUPLE:
            mb_strbuf_push_char(out, '(');
            for (i = 0u; i < t->arg_count; i += 1u) {
                if (i > 0u) {
                    mb_strbuf_push_cstr(out, ", ");
                }
                mb_ts_format_type_inner(s, t->args[i], out, depth + 1u);
            }
            if (t->arg_count == 1u) {
                mb_strbuf_push_char(out, ',');
            }
            mb_strbuf_push_char(out, ')');
            return;
        case MB_TS_TY_ADT:
            mb_strbuf_push_str(out, t->name);
            if (t->arg_count > 0u) {
                mb_strbuf_push_char(out, '<');
                for (i = 0u; i < t->arg_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(out, ", ");
                    }
                    mb_ts_format_type_inner(s, t->args[i], out, depth + 1u);
                }
                mb_strbuf_push_char(out, '>');
            }
            return;
        case MB_TS_TY_FN_PTR:
            mb_strbuf_push_cstr(out, "fn(");
            for (i = 0u; i < t->arg_count; i += 1u) {
                if (i > 0u) {
                    mb_strbuf_push_cstr(out, ", ");
                }
                mb_ts_format_type_inner(s, t->args[i], out, depth + 1u);
            }
            mb_strbuf_push_cstr(out, ") -> ");
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            return;
        case MB_TS_TY_PROJ:
            mb_strbuf_push_char(out, '<');
            mb_ts_format_type_inner(s, t->inner, out, depth + 1u);
            mb_strbuf_push_cstr(out, " as ");
            mb_strbuf_push_str(out, t->name);
            if (t->arg_count > 0u) {
                mb_strbuf_push_char(out, '<');
                for (i = 0u; i < t->arg_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(out, ", ");
                    }
                    mb_ts_format_type_inner(s, t->args[i], out, depth + 1u);
                }
                mb_strbuf_push_char(out, '>');
            }
            mb_strbuf_push_cstr(out, ">::");
            mb_strbuf_push_str(out, t->assoc_name);
            return;
    }
}

void mb_ts_format_type(MbTraitSolver *s, MbTyId ty, MbStrBuf *out) {
    if (s == NULL || out == NULL) {
        return;
    }
    mb_ts_format_type_inner(s, ty, out, 0u);
}

const char *mb_unify_status_name(MbUnifyStatus st) {
    switch (st) {
        case MB_UNIFY_OK:           return "OK";
        case MB_UNIFY_ERR_MISMATCH: return "ERR_MISMATCH";
        case MB_UNIFY_ERR_OCCURS:   return "ERR_OCCURS";
        case MB_UNIFY_ERR_KIND:     return "ERR_KIND";
        case MB_UNIFY_ERR_CYCLE:    return "ERR_CYCLE";
        case MB_UNIFY_ERR_OVERFLOW: return "ERR_OVERFLOW";
    }
    return "UNKNOWN";
}

const char *mb_solve_status_name(MbSolveStatus st) {
    switch (st) {
        case MB_SOLVE_OK:            return "OK";
        case MB_SOLVE_NO_IMPL:       return "NO_IMPL";
        case MB_SOLVE_AMBIGUOUS:     return "AMBIGUOUS";
        case MB_SOLVE_CYCLE:         return "CYCLE";
        case MB_SOLVE_OVERFLOW:      return "OVERFLOW";
        case MB_SOLVE_SUPER_MISSING: return "SUPER_MISSING";
    }
    return "UNKNOWN";
}

const char *mb_method_status_name(MbMethodStatus st) {
    switch (st) {
        case MB_METHOD_OK:              return "OK";
        case MB_METHOD_ERR_NOT_FOUND:   return "ERR_NOT_FOUND";
        case MB_METHOD_ERR_AMBIGUOUS:   return "ERR_AMBIGUOUS";
        case MB_METHOD_ERR_ARG_COUNT:   return "ERR_ARG_COUNT";
        case MB_METHOD_ERR_ARG_TYPE:    return "ERR_ARG_TYPE";
        case MB_METHOD_ERR_OBLIGATION:  return "ERR_OBLIGATION";
        case MB_METHOD_ERR_DEREF_CYCLE: return "ERR_DEREF_CYCLE";
        case MB_METHOD_ERR_OVERFLOW:    return "ERR_OVERFLOW";
    }
    return "UNKNOWN";
}
