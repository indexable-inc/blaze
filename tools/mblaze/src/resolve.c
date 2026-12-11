#include "resolve.h"
#include "clone.h"
#include "const_eval.h"
#include "core_prelude.h"
#include "trait_solver.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbLocal {
    MbStr name;
    MbStr c_name;
    MbType *ty;
    MbStmt *uninit_let; /* non-NULL while `let [mut] x;` type awaits first assignment */
    MbStmt *untyped_int_let; /* non-NULL while `let [mut] x = 0;` awaits concrete int type */
    size_t untyped_int_src_idx; /* index into r->locals + 1 if chained via `let b = a;`, else 0 */
    MbExpr *untyped_int_refs[16];
    size_t untyped_int_ref_count;
    bool is_mut;
    bool is_using;
    uint32_t depth;
} MbLocal;

typedef struct MbModScope {
    int32_t id;
    int32_t parent_id;
    int32_t crate_root_id; /* root mod_id for `crate::` resolution (0 for main crate, self id for --extern crate) */
    bool is_extern_crate;
    MbStr name;
    MbStr prefix; /* "" for root, "math__" for mod math, etc. */
    MbUseEntry *uses;
    size_t use_count;
} MbModScope;

typedef struct MbSymItem {
    MbItem *item;
    int32_t mod_id;
    MbStr local_name; /* unprefixed name within its module */
    MbStr c_name;     /* module-prefixed name */
} MbSymItem;

typedef struct MbImplRec {
    MbItem *item;
    int32_t mod_id;
    int32_t trait_idx; /* -1 for inherent impl */
} MbImplRec;

typedef struct MbFnRec {
    MbItem *item;
    int32_t mod_id;
    MbType *self_ty;       /* concrete Self type if method (or closure env struct) */
    MbType *outer_self_ty; /* enclosing impl Self type for closures inside impl blocks */
    bool body_resolved;
} MbFnRec;

typedef struct MbClosureRec {
    int32_t id;
    int32_t struct_idx;
    int32_t fn_idx;
    int32_t mod_id;
    MbType *outer_self_ty;
    MbExpr *expr;
    MbStr *cap_names;
    MbType **cap_tys;
    bool *cap_by_mut_ptr;
    size_t cap_count;
    bool synthesized;
} MbClosureRec;

/* Generic growable heap buffer for resolver tables (all freed on exit) */
typedef struct MbRVec {
    uint8_t *data;
    size_t len;
    size_t cap;
    size_t elem_size;
} MbRVec;

static void rvec_init(MbRVec *v, size_t elem_size) {
    v->data = NULL;
    v->len = 0u;
    v->cap = 0u;
    v->elem_size = elem_size;
}

static void rvec_free(MbRVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0u;
    v->cap = 0u;
}

static bool rvec_push(MbRVec *v, const void *elem) {
    if (v->len == v->cap) {
        size_t new_cap;
        uint8_t *nd;
        if (v->cap > SIZE_MAX / 2u) {
            return false;
        }
        new_cap = (v->cap == 0u) ? 16u : v->cap * 2u;
        if (v->elem_size > 0u && new_cap > SIZE_MAX / v->elem_size) {
            return false;
        }
        nd = (uint8_t *)realloc(v->data, new_cap * v->elem_size);
        if (nd == NULL) {
            return false;
        }
        v->data = nd;
        v->cap = new_cap;
    }
    memcpy(v->data + v->len * v->elem_size, elem, v->elem_size);
    v->len += 1u;
    return true;
}

typedef struct MbResolver {
    MbArena *arena;
    const char *filename;
    FILE *err_out;
    bool had_error;

    MbRVec mods;          /* MbModScope */
    MbRVec struct_tmpls;  /* MbSymItem */
    MbRVec enum_tmpls;    /* MbSymItem */
    MbRVec type_aliases;  /* MbSymItem */
    MbRVec traits;        /* MbSymItem */
    MbRVec fn_tmpls;      /* MbSymItem */
    MbRVec impls;         /* MbImplRec */

    MbRVec structs;       /* MbItem * (concrete) */
    MbRVec enums;         /* MbItem * (concrete) */
    MbRVec consts;        /* MbSymItem */
    MbRVec statics;       /* MbSymItem */
    MbRVec fns;           /* MbFnRec (concrete + monomorphized) */
    MbRVec closures;      /* MbClosureRec */
    MbRVec dyn_traits;    /* MbDynTraitRec */
    MbRVec dyn_impls;     /* MbDynImplRec */

    int32_t main_fn_idx;
    uint32_t anon_const_seq;
    uint32_t unify_depth;
    uint32_t shadow_seq;

    /* Per-function body resolution state */
    MbRVec locals;        /* MbLocal */
    uint32_t scope_depth;
    uint32_t loop_depth;
    MbType *loop_break_ty;
    MbExpr *deferred_ret_nones[16];
    size_t deferred_ret_none_count;
    MbType **cur_call_arg_tys;
    size_t cur_call_arg_count;
    int32_t cur_mod_id;
    MbItem *cur_fn;
    MbType *cur_self_ty;
    uint32_t mono_count;
    uint32_t trait_check_depth;

    /* Integrated ISO C99 compile-time const evaluator & trait/auto-deref solver */
    MbConstEnv const_env;
    MbTraitSolver ts;
    bool ts_populated;
} MbResolver;

static MbModScope *get_mod(MbResolver *r, int32_t id) {
    return &((MbModScope *)r->mods.data)[id];
}

static MbSymItem *get_struct_tmpl(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->struct_tmpls.data)[i];
}

static MbSymItem *get_enum_tmpl(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->enum_tmpls.data)[i];
}

static MbSymItem *get_alias(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->type_aliases.data)[i];
}

static MbSymItem *get_trait(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->traits.data)[i];
}

static MbSymItem *get_fn_tmpl(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->fn_tmpls.data)[i];
}

static MbImplRec *get_impl(MbResolver *r, size_t i) {
    return &((MbImplRec *)r->impls.data)[i];
}

static MbItem *get_struct(const MbResolver *r, size_t i) {
    return ((MbItem **)r->structs.data)[i];
}

static MbItem *get_enum(const MbResolver *r, size_t i) {
    return ((MbItem **)r->enums.data)[i];
}

static MbSymItem *get_const(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->consts.data)[i];
}

static MbSymItem *get_static(MbResolver *r, size_t i) {
    return &((MbSymItem *)r->statics.data)[i];
}

static MbFnRec *get_fn(MbResolver *r, size_t i) {
    return &((MbFnRec *)r->fns.data)[i];
}

static MbClosureRec *get_closure(MbResolver *r, size_t i) {
    return &((MbClosureRec *)r->closures.data)[i];
}

static MbDynTraitRec *get_dyn_trait(MbResolver *r, size_t i) {
    return &((MbDynTraitRec *)r->dyn_traits.data)[i];
}

static MbDynImplRec *get_dyn_impl(MbResolver *r, size_t i) {
    return &((MbDynImplRec *)r->dyn_impls.data)[i];
}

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
           p == MB_PRIM_I64 || p == MB_PRIM_I128 || p == MB_PRIM_ISIZE;
}

bool mb_prim_is_unsigned(MbPrimKind p) {
    return p == MB_PRIM_U8 || p == MB_PRIM_U16 || p == MB_PRIM_U32 ||
           p == MB_PRIM_U64 || p == MB_PRIM_U128 || p == MB_PRIM_USIZE;
}

bool mb_prim_is_int(MbPrimKind p) {
    return mb_prim_is_signed(p) || mb_prim_is_unsigned(p);
}

static bool mb_prim_is_float(MbPrimKind p) {
    return p == MB_PRIM_F32 || p == MB_PRIM_F64;
}

bool mb_type_is_unit(const MbType *ty) {
    return ty == NULL || (ty->kind == MB_TY_PRIM && ty->prim == MB_PRIM_UNIT);
}

static bool mb_type_is_never(const MbType *ty) {
    return ty != NULL && ty->kind == MB_TY_PRIM && ty->prim == MB_PRIM_NEVER;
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
            if (a->prim == b->prim) { return true; }
            if ((a->prim == MB_PRIM_CHAR && b->prim == MB_PRIM_U8) ||
                (a->prim == MB_PRIM_U8 && b->prim == MB_PRIM_CHAR)) { return true; }
            return false;
        case MB_TY_NAMED:
        case MB_TY_TYPE_PARAM:
        case MB_TY_DYN_TRAIT:
        case MB_TY_IMPL_TRAIT:
            return mb_str_eq(a->name, b->name);
        case MB_TY_CONST_VAL:
            return a->const_is_bool == b->const_is_bool && a->array_len == b->array_len;
        case MB_TY_ASSOC_PROJ:
            return mb_str_eq(a->name, b->name) && mb_type_eq(a->inner, b->inner);
        case MB_TY_REF:
        case MB_TY_RAW_PTR:
        case MB_TY_SLICE:
            return a->is_mut == b->is_mut && mb_type_eq(a->inner, b->inner);
        case MB_TY_ARRAY:
            return a->array_len == b->array_len && mb_type_eq(a->inner, b->inner);
        case MB_TY_TUPLE:
        case MB_TY_FN_PTR: {
            size_t i;
            if (a->type_arg_count != b->type_arg_count) {
                return false;
            }
            for (i = 0u; i < a->type_arg_count; i += 1u) {
                if (!mb_type_eq(a->type_args[i], b->type_args[i])) {
                    return false;
                }
            }
            if (a->kind == MB_TY_FN_PTR && !mb_type_eq(a->inner, b->inner)) {
                return false;
            }
            return true;
        }
    }
    return false;
}

static bool mb_type_compat(const MbType *expected, const MbType *actual) {
    if (mb_type_eq(expected, actual)) {
        return true;
    }
    if (mb_type_is_never(actual) || mb_type_is_never(expected)) {
        return true;
    }
    if (expected == NULL || actual == NULL) {
        return false;
    }
    if (expected->kind == MB_TY_IMPL_TRAIT) {
        return true;
    }
    if (expected->kind == MB_TY_REF && actual->kind == MB_TY_REF) {
        if (!expected->is_mut || actual->is_mut) {
            if (mb_type_eq(expected->inner, actual->inner)) {
                return true;
            }
            /* Coercion `&Concrete` -> `&dyn Trait` */
            if (expected->inner != NULL && expected->inner->kind == MB_TY_DYN_TRAIT) {
                return true;
            }
        }
    }
    if (expected->kind == MB_TY_SLICE && actual->kind == MB_TY_SLICE &&
        !expected->is_mut && actual->is_mut) {
        return mb_type_eq(expected->inner, actual->inner);
    }
    if (expected->kind == MB_TY_SLICE && actual->kind == MB_TY_REF &&
        actual->inner != NULL && actual->inner->kind == MB_TY_SLICE &&
        (!expected->is_mut || actual->inner->is_mut)) {
        return mb_type_eq(expected->inner, actual->inner->inner);
    }
    if (expected->kind == MB_TY_SLICE && actual->kind == MB_TY_REF &&
        actual->inner != NULL && actual->inner->kind == MB_TY_ARRAY &&
        (!expected->is_mut || actual->is_mut)) {
        return mb_type_eq(expected->inner, actual->inner->inner);
    }
    if (expected->kind == MB_TY_RAW_PTR && actual->kind == MB_TY_RAW_PTR &&
        !expected->is_mut && actual->is_mut) {
        return mb_type_eq(expected->inner, actual->inner);
    }
    return false;
}

static MbStr make_prefixed_name(MbArena *arena, MbStr prefix, MbStr name) {
    MbStrBuf sb;
    MbStr res;
    if (prefix.len == 0u) {
        return name;
    }
    mb_strbuf_init(&sb);
    mb_strbuf_push_str(&sb, prefix);
    mb_strbuf_push_str(&sb, name);
    res = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

static MbType *make_prim_ty(MbResolver *r, MbPrimKind prim, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_PRIM;
    t->prim = prim;
    t->span = sp;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    return t;
}

static MbType *make_named_ty(MbResolver *r, MbStr name, int32_t sym_idx, bool is_enum, bool is_bump, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_NAMED;
    t->name = name;
    t->span = sp;
    t->resolved_sym_idx = sym_idx;
    t->is_enum_ty = is_enum;
    if (!is_enum && sym_idx >= 0 && (size_t)sym_idx < r->structs.len) {
        t->is_dst_struct = get_struct(r, (size_t)sym_idx)->is_dst_struct;
    }
    t->is_builtin_bump = is_bump;
    t->closure_id = -1;
    return t;
}

static MbType *make_ref_ty(MbResolver *r, MbType *inner, bool is_mut, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_REF;
    t->is_mut = is_mut;
    t->inner = inner;
    t->span = sp;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    return t;
}

static MbType *make_raw_ptr_ty(MbResolver *r, MbType *inner, bool is_mut, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_RAW_PTR;
    t->is_mut = is_mut;
    t->inner = inner;
    t->span = sp;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    return t;
}

static MbType *make_slice_ty(MbResolver *r, MbType *elem, bool is_mut, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_SLICE;
    t->is_mut = is_mut;
    t->inner = elem;
    t->span = sp;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    return t;
}

static MbType *make_array_ty(MbResolver *r, MbType *elem, uint64_t len, MbSpan sp) {
    MbType *t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
    t->kind = MB_TY_ARRAY;
    t->inner = elem;
    t->array_len = len;
    t->span = sp;
    t->resolved_sym_idx = -1;
    t->closure_id = -1;
    return t;
}

static MbStr type_canonical_name(MbResolver *r, const MbType *ty) {
    MbStrBuf sb;
    MbStr res;
    if (ty == NULL) {
        return mb_str_from_cstr("unit");
    }
    if (ty->kind == MB_TY_NAMED || ty->kind == MB_TY_TUPLE) {
        return ty->name;
    }
    mb_strbuf_init(&sb);
    mb_mangle_type_into(&sb, ty);
    res = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

/* -------------------------------------------------------------------------
 * Lookup helpers
 * ------------------------------------------------------------------------- */

static int32_t find_child_mod(MbResolver *r, int32_t parent_id, MbStr name) {
    size_t i;
    for (i = 0u; i < r->mods.len; i += 1u) {
        MbModScope *m = get_mod(r, (int32_t)i);
        if (m->parent_id == parent_id && mb_str_eq(m->name, name)) {
            return m->id;
        }
    }
    return -1;
}

static int32_t find_concrete_struct(const MbResolver *r, MbStr name) {
    size_t i;
    for (i = 0u; i < r->structs.len; i += 1u) {
        if (mb_str_eq(get_struct(r, i)->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_concrete_enum(const MbResolver *r, MbStr name) {
    size_t i;
    for (i = 0u; i < r->enums.len; i += 1u) {
        if (mb_str_eq(get_enum(r, i)->name, name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_struct_tmpl_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->struct_tmpls.len; i += 1u) {
        MbSymItem *si = get_struct_tmpl(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_enum_tmpl_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->enum_tmpls.len; i += 1u) {
        MbSymItem *si = get_enum_tmpl(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_alias_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->type_aliases.len; i += 1u) {
        MbSymItem *si = get_alias(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_trait_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->traits.len; i += 1u) {
        MbSymItem *si = get_trait(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_const_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->consts.len; i += 1u) {
        MbSymItem *si = get_const(r, i);
        if (si->mod_id == mod_id && (mb_str_eq(si->local_name, local_name) || mb_str_eq(si->c_name, local_name))) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_static_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->statics.len; i += 1u) {
        MbSymItem *si = get_static(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_fn_tmpl_in(MbResolver *r, int32_t mod_id, MbStr local_name) {
    size_t i;
    for (i = 0u; i < r->fn_tmpls.len; i += 1u) {
        MbSymItem *si = get_fn_tmpl(r, i);
        if (si->mod_id == mod_id && mb_str_eq(si->local_name, local_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_concrete_free_fn(MbResolver *r, MbStr c_name) {
    size_t i;
    for (i = 0u; i < r->fns.len; i += 1u) {
        MbItem *fn = get_fn(r, i)->item;
        if (fn->impl_type.len == 0u && mb_str_eq(fn->name, c_name)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t find_concrete_method(MbResolver *r, MbStr impl_type_name, MbStr method_name) {
    size_t i;
    for (i = 0u; i < r->fns.len; i += 1u) {
        MbItem *fn = get_fn(r, i)->item;
        if (mb_str_eq(fn->impl_type, impl_type_name) && mb_str_eq(fn->name, method_name)) {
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

/* Resolve a module-qualified path from `from_mod`, expanding `crate`, `super`, `self`, and `use` */
typedef struct MbResolvedPath {
    int32_t mod_id;
    MbStr item_name;
    MbStr tail_name; /* non-empty if 2 trailing segments e.g. Enum::Variant or Type::method */
    bool has_tail;
} MbResolvedPath;

static bool resolve_mod_path_depth(
    MbResolver *r,
    int32_t from_mod,
    const MbStr *segs,
    size_t seg_count,
    uint32_t depth,
    MbResolvedPath *out
) {
    int32_t cur_mod = from_mod;
    size_t idx = 0u;

    memset(out, 0, sizeof(*out));
    if (seg_count == 0u || depth > 16u) {
        return false;
    }

    /* Check leading core / std / alloc prelude paths */
    if (mb_str_eq_cstr(segs[0], "core") || mb_str_eq_cstr(segs[0], "std") || mb_str_eq_cstr(segs[0], "alloc")) {
        if (seg_count >= 2u &&
            (mb_str_eq_cstr(segs[seg_count - 2u], "ptr") ||
             mb_str_eq_cstr(segs[seg_count - 2u], "mem") ||
             mb_str_eq_cstr(segs[seg_count - 2u], "fmt") ||
             mb_str_eq_cstr(segs[seg_count - 2u], "slice") ||
             (segs[seg_count - 2u].len > 0u &&
              segs[seg_count - 2u].ptr[0] >= 'A' && segs[seg_count - 2u].ptr[0] <= 'Z'))) {
            out->mod_id = 0;
            out->item_name = segs[seg_count - 2u];
            out->tail_name = segs[seg_count - 1u];
            out->has_tail = true;
            return true;
        }
        out->mod_id = 0;
        out->item_name = segs[seg_count - 1u];
        out->has_tail = false;
        return true;
    }

    /* Check leading crate / super / self */
    if (mb_str_eq_cstr(segs[0], "crate")) {
        cur_mod = get_mod(r, from_mod)->crate_root_id;
        idx = 1u;
    } else if (mb_str_eq_cstr(segs[0], "self")) {
        cur_mod = from_mod;
        idx = 1u;
    } else if (mb_str_eq_cstr(segs[0], "super")) {
        while (idx < seg_count && mb_str_eq_cstr(segs[idx], "super")) {
            MbModScope *ms = get_mod(r, cur_mod);
            if (ms->parent_id < 0) {
                return false;
            }
            cur_mod = ms->parent_id;
            idx += 1u;
        }
    } else {
        /* Check `use` imports in `from_mod` matching `segs[0]` */
        MbModScope *ms = get_mod(r, from_mod);
        size_t u;
        for (u = 0u; u < ms->use_count; u += 1u) {
            if (!ms->uses[u].is_glob && mb_str_eq(ms->uses[u].alias, segs[0])) {
                size_t merged_n = ms->uses[u].seg_count + (seg_count - 1u);
                MbStr *merged = (MbStr *)mb_arena_alloc_array(r->arena, merged_n, sizeof(MbStr), 8u);
                memcpy(merged, ms->uses[u].segs, ms->uses[u].seg_count * sizeof(MbStr));
                if (seg_count > 1u) {
                    memcpy(merged + ms->uses[u].seg_count, segs + 1u, (seg_count - 1u) * sizeof(MbStr));
                }
                return resolve_mod_path_depth(r, from_mod, merged, merged_n, depth + 1u, out);
            }
        }
        /* Check glob `use foo::*;` imports only if `segs[0]` is not defined directly in `from_mod` */
        if (find_struct_tmpl_in(r, from_mod, segs[0]) < 0 &&
            find_enum_tmpl_in(r, from_mod, segs[0]) < 0 &&
            find_fn_tmpl_in(r, from_mod, segs[0]) < 0 &&
            find_const_in(r, from_mod, segs[0]) < 0 &&
            find_static_in(r, from_mod, segs[0]) < 0 &&
            find_alias_in(r, from_mod, segs[0]) < 0 &&
            find_child_mod(r, from_mod, segs[0]) < 0) {
            for (u = 0u; u < ms->use_count; u += 1u) {
                if (ms->uses[u].is_glob && ms->uses[u].seg_count >= 2u) {
                    size_t prefix_n = ms->uses[u].seg_count - 1u;
                    size_t merged_n = prefix_n + seg_count;
                    MbStr *merged = (MbStr *)mb_arena_alloc_array(r->arena, merged_n, sizeof(MbStr), 8u);
                    MbResolvedPath try_rp;
                    memcpy(merged, ms->uses[u].segs, prefix_n * sizeof(MbStr));
                    memcpy(merged + prefix_n, segs, seg_count * sizeof(MbStr));
                    if (resolve_mod_path_depth(r, from_mod, merged, merged_n, depth + 1u, &try_rp)) {
                        if (try_rp.has_tail) {
                            int32_t eti = find_enum_tmpl_in(r, try_rp.mod_id, try_rp.item_name);
                            if (eti >= 0 && find_enum_variant(get_enum_tmpl(r, (size_t)eti)->item, try_rp.tail_name) >= 0) {
                                *out = try_rp;
                                return true;
                            }
                            if (find_struct_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                find_trait_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                find_alias_in(r, try_rp.mod_id, try_rp.item_name) >= 0) {
                                *out = try_rp;
                                return true;
                            }
                        } else if (find_struct_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_enum_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_fn_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_const_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_static_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_alias_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                                   find_trait_in(r, try_rp.mod_id, try_rp.item_name) >= 0) {
                            *out = try_rp;
                            return true;
                        }
                    }
                }
            }
        }
    }

    /* Check if leading segment names an `--extern` crate visible from every module */
    if (idx == 0u && seg_count >= 2u && find_child_mod(r, cur_mod, segs[0]) < 0) {
        int32_t ext_id = find_child_mod(r, 0, segs[0]);
        if (ext_id >= 0 && get_mod(r, ext_id)->is_extern_crate) {
            cur_mod = ext_id;
            idx = 1u;
        }
    }

    /* Walk child modules greedily while at least 1 segment remains after the module */
    while (idx + 1u < seg_count) {
        int32_t child = find_child_mod(r, cur_mod, segs[idx]);
        if (child < 0 && cur_mod == get_mod(r, cur_mod)->crate_root_id) {
            int32_t ext_id = find_child_mod(r, 0, segs[idx]);
            if (ext_id >= 0 && get_mod(r, ext_id)->is_extern_crate) {
                child = ext_id;
            }
        }
        if (child < 0) {
            break;
        }
        cur_mod = child;
        idx += 1u;
    }

    /* Follow `pub use` and `pub use ...::*` re-exports inside target module `cur_mod` */
    if (idx < seg_count && (cur_mod != from_mod || idx > 0u)) {
        MbModScope *target_ms = get_mod(r, cur_mod);
        size_t u;
        for (u = 0u; u < target_ms->use_count; u += 1u) {
            if (!target_ms->uses[u].is_glob && mb_str_eq(target_ms->uses[u].alias, segs[idx])) {
                size_t rem = seg_count - (idx + 1u);
                size_t merged_n = target_ms->uses[u].seg_count + rem;
                MbStr *merged = (MbStr *)mb_arena_alloc_array(r->arena, merged_n, sizeof(MbStr), 8u);
                memcpy(merged, target_ms->uses[u].segs, target_ms->uses[u].seg_count * sizeof(MbStr));
                if (rem > 0u) {
                    memcpy(merged + target_ms->uses[u].seg_count, segs + idx + 1u, rem * sizeof(MbStr));
                }
                return resolve_mod_path_depth(r, cur_mod, merged, merged_n, depth + 1u, out);
            }
        }
        /* Glob `pub use submod::*;` re-exports inside target module `cur_mod` */
        if (find_struct_tmpl_in(r, cur_mod, segs[idx]) < 0 &&
            find_enum_tmpl_in(r, cur_mod, segs[idx]) < 0 &&
            find_fn_tmpl_in(r, cur_mod, segs[idx]) < 0 &&
            find_const_in(r, cur_mod, segs[idx]) < 0 &&
            find_static_in(r, cur_mod, segs[idx]) < 0 &&
            find_alias_in(r, cur_mod, segs[idx]) < 0 &&
            find_trait_in(r, cur_mod, segs[idx]) < 0 &&
            find_child_mod(r, cur_mod, segs[idx]) < 0) {
            for (u = 0u; u < target_ms->use_count; u += 1u) {
                if (target_ms->uses[u].is_glob && target_ms->uses[u].seg_count >= 2u) {
                    size_t prefix_n = target_ms->uses[u].seg_count - 1u;
                    size_t rem_n = seg_count - idx;
                    size_t merged_n = prefix_n + rem_n;
                    MbStr *merged = (MbStr *)mb_arena_alloc_array(r->arena, merged_n, sizeof(MbStr), 8u);
                    MbResolvedPath try_rp;
                    memcpy(merged, target_ms->uses[u].segs, prefix_n * sizeof(MbStr));
                    memcpy(merged + prefix_n, segs + idx, rem_n * sizeof(MbStr));
                    if (resolve_mod_path_depth(r, cur_mod, merged, merged_n, depth + 1u, &try_rp)) {
                        if (find_struct_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_enum_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_fn_tmpl_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_const_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_static_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_alias_in(r, try_rp.mod_id, try_rp.item_name) >= 0 ||
                            find_trait_in(r, try_rp.mod_id, try_rp.item_name) >= 0) {
                            *out = try_rp;
                            return true;
                        }
                    }
                }
            }
        }
    }

    if (idx >= seg_count) {
        return false;
    }
    if (seg_count - idx == 1u) {
        out->mod_id = cur_mod;
        out->item_name = segs[idx];
        out->has_tail = false;
        return true;
    }
    if (seg_count - idx == 2u) {
        out->mod_id = cur_mod;
        out->item_name = segs[idx];
        out->tail_name = segs[idx + 1u];
        out->has_tail = true;
        return true;
    }
    return false;
}

static bool resolve_mod_path(
    MbResolver *r,
    int32_t from_mod,
    const MbStr *segs,
    size_t seg_count,
    MbResolvedPath *out
) {
    return resolve_mod_path_depth(r, from_mod, segs, seg_count, 0u, out);
}

/* -------------------------------------------------------------------------
 * Local scope management
 * ------------------------------------------------------------------------- */

static MbLocal *find_local_mut(MbResolver *r, MbStr name) {
    size_t i = r->locals.len;
    MbLocal *arr = (MbLocal *)r->locals.data;
    while (i > 0u) {
        i -= 1u;
        if (mb_str_eq(arr[i].name, name)) {
            return &arr[i];
        }
    }
    return NULL;
}

static const MbLocal *find_local(const MbResolver *r, MbStr name) {
    size_t i = r->locals.len;
    const MbLocal *arr = (const MbLocal *)r->locals.data;
    while (i > 0u) {
        i -= 1u;
        if (mb_str_eq(arr[i].name, name)) {
            return &arr[i];
        }
    }
    return NULL;
}

static bool is_c99_reserved_word(MbStr s) {
    static const char *const KWS[] = {
        "auto", "case", "char", "default", "do", "double", "float", "goto",
        "inline", "int", "long", "register", "restrict", "short", "signed",
        "sizeof", "switch", "typedef", "union", "unsigned", "void", "volatile"
    };
    size_t i;
    for (i = 0u; i < sizeof(KWS) / sizeof(KWS[0]); i += 1u) {
        if (mb_str_eq_cstr(s, KWS[i])) {
            return true;
        }
    }
    return false;
}

static bool push_local_cname(MbResolver *r, MbStr name, MbType *ty, bool is_mut, bool is_using, MbStr *out_cname) {
    MbLocal loc;
    MbStr cname = name;
    if (!mb_str_eq_cstr(name, "_") && find_local(r, name) != NULL) {
        MbStrBuf sb;
        mb_strbuf_init(&sb);
        mb_strbuf_push_str(&sb, name);
        mb_strbuf_push_cstr(&sb, "__s");
        mb_strbuf_push_u64(&sb, (uint64_t)r->shadow_seq);
        r->shadow_seq += 1u;
        cname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
    } else if (is_c99_reserved_word(name)) {
        MbStrBuf sb;
        mb_strbuf_init(&sb);
        mb_strbuf_push_cstr(&sb, "_mbk_");
        mb_strbuf_push_str(&sb, name);
        cname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
    }
    loc.name = name;
    loc.c_name = cname;
    loc.ty = ty;
    loc.uninit_let = NULL;
    loc.untyped_int_let = NULL;
    loc.untyped_int_src_idx = 0u;
    loc.untyped_int_ref_count = 0u;
    loc.is_mut = is_mut;
    loc.is_using = is_using;
    loc.depth = r->scope_depth;
    if (out_cname != NULL) {
        *out_cname = cname;
    }
    return rvec_push(&r->locals, &loc);
}

static bool push_local(MbResolver *r, MbStr name, MbType *ty, bool is_mut, bool is_using) {
    return push_local_cname(r, name, ty, is_mut, is_using, NULL);
}

static void pop_scope(MbResolver *r) {
    while (r->locals.len > 0u) {
        MbLocal *top = &((MbLocal *)r->locals.data)[r->locals.len - 1u];
        if (top->depth != r->scope_depth) {
            break;
        }
        r->locals.len -= 1u;
    }
    if (r->scope_depth > 0u) {
        r->scope_depth -= 1u;
    }
}

/* Forward declarations */
static bool resolve_type(MbResolver *r, MbType *ty, int32_t mod_id, MbType *self_ty);
static MbType *find_copy_from_slice_dst_el(MbResolver *r, const MbExpr *e, MbStr src_name) {
    size_t i;
    if (e == NULL) { return NULL; }
    if (e->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->name, "copy_from_slice") && e->arg_count == 1u) {
        const MbExpr *arg = e->args[0];
        if (arg->kind == MB_EXPR_UNARY && arg->lhs != NULL) { arg = arg->lhs; }
        if (arg->kind == MB_EXPR_INDEX && arg->lhs != NULL) { arg = arg->lhs; }
        if (arg->kind == MB_EXPR_IDENT && mb_str_eq(arg->name, src_name)) {
            const MbExpr *dst = e->lhs;
            if (dst->kind == MB_EXPR_INDEX && dst->lhs != NULL) { dst = dst->lhs; }
            if (dst->kind == MB_EXPR_IDENT) {
                const MbLocal *dl = find_local(r, dst->name);
                if (dl != NULL && dl->ty != NULL) {
                    if (dl->ty->kind == MB_TY_SLICE || dl->ty->kind == MB_TY_ARRAY) {
                        return dl->ty->inner;
                    }
                }
            }
        }
    }
    if (e->kind == MB_EXPR_BLOCK) {
        for (i = 0u; i < e->stmt_count; i += 1u) {
            MbType *t = NULL;
            if (e->stmts[i]->kind == MB_STMT_EXPR) {
                t = find_copy_from_slice_dst_el(r, e->stmts[i]->expr, src_name);
            } else if (e->stmts[i]->kind == MB_STMT_LET) {
                t = find_copy_from_slice_dst_el(r, e->stmts[i]->init, src_name);
            }
            if (t != NULL) { return t; }
        }
        return find_copy_from_slice_dst_el(r, e->tail, src_name);
    }
    if (e->kind == MB_EXPR_IF || e->kind == MB_EXPR_WHILE || e->kind == MB_EXPR_LOOP || e->kind == MB_EXPR_FOR) {
        MbType *t = find_copy_from_slice_dst_el(r, e->then_branch, src_name);
        if (t != NULL) { return t; }
        return find_copy_from_slice_dst_el(r, e->else_branch, src_name);
    }
    return NULL;
}

static bool expr_uses_ident_in_index(const MbExpr *e, MbStr name) {
    size_t i;
    if (e == NULL) { return false; }
    if (e->kind == MB_EXPR_INDEX) {
        if (e->rhs != NULL) {
            if (e->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->name, name)) { return true; }
            if (e->rhs->kind == MB_EXPR_BINARY &&
                ((e->rhs->lhs != NULL && e->rhs->lhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->lhs->name, name)) ||
                 (e->rhs->rhs != NULL && e->rhs->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->rhs->name, name)))) {
                return true;
            }
        }
        return expr_uses_ident_in_index(e->lhs, name) || expr_uses_ident_in_index(e->rhs, name);
    }
    if (e->kind == MB_EXPR_BLOCK) {
        for (i = 0u; i < e->stmt_count; i += 1u) {
            if (e->stmts[i]->kind == MB_STMT_LET && expr_uses_ident_in_index(e->stmts[i]->init, name)) { return true; }
            if (e->stmts[i]->kind == MB_STMT_EXPR && expr_uses_ident_in_index(e->stmts[i]->expr, name)) { return true; }
        }
        return expr_uses_ident_in_index(e->tail, name);
    }
    if (e->kind == MB_EXPR_BINARY || e->kind == MB_EXPR_UNARY || e->kind == MB_EXPR_CAST ||
        e->kind == MB_EXPR_METHOD_CALL || e->kind == MB_EXPR_FIELD || e->kind == MB_EXPR_RETURN) {
        if (expr_uses_ident_in_index(e->lhs, name) || expr_uses_ident_in_index(e->rhs, name)) { return true; }
        for (i = 0u; i < e->arg_count; i += 1u) {
            if (expr_uses_ident_in_index(e->args[i], name)) { return true; }
        }
    }
    if (e->kind == MB_EXPR_CALL || e->kind == MB_EXPR_TUPLE || e->kind == MB_EXPR_ARRAY_LIT) {
        for (i = 0u; i < e->arg_count; i += 1u) {
            if (expr_uses_ident_in_index(e->args[i], name)) { return true; }
        }
        for (i = 0u; i < e->elem_count; i += 1u) {
            if (expr_uses_ident_in_index(e->elems[i], name)) { return true; }
        }
    }
    if (e->kind == MB_EXPR_IF || e->kind == MB_EXPR_WHILE || e->kind == MB_EXPR_LOOP || e->kind == MB_EXPR_FOR) {
        return expr_uses_ident_in_index(e->cond, name) ||
               expr_uses_ident_in_index(e->then_branch, name) ||
               expr_uses_ident_in_index(e->else_branch, name);
    }
    if (e->kind == MB_EXPR_CLOSURE) {
        return expr_uses_ident_in_index(e->lhs, name);
    }
    if (e->kind == MB_EXPR_MATCH) {
        if (expr_uses_ident_in_index(e->cond, name)) { return true; }
        for (i = 0u; i < e->arm_count; i += 1u) {
            if (expr_uses_ident_in_index(e->arms[i].body, name)) { return true; }
        }
    }
    return false;
}

static bool expr_returns_ident(const MbExpr *e, MbStr name) {
    size_t i;
    if (e == NULL) { return false; }
    if (e->kind == MB_EXPR_RETURN && e->lhs != NULL &&
        e->lhs->kind == MB_EXPR_IDENT && mb_str_eq(e->lhs->name, name)) {
        return true;
    }
    if (e->kind == MB_EXPR_BLOCK) {
        for (i = 0u; i < e->stmt_count; i += 1u) {
            if (e->stmts[i]->kind == MB_STMT_EXPR && expr_returns_ident(e->stmts[i]->expr, name)) { return true; }
            if (e->stmts[i]->kind == MB_STMT_LET && expr_returns_ident(e->stmts[i]->init, name)) { return true; }
        }
        return expr_returns_ident(e->tail, name);
    }
    if (e->kind == MB_EXPR_IF) {
        return expr_returns_ident(e->then_branch, name) || expr_returns_ident(e->else_branch, name);
    }
    if (e->kind == MB_EXPR_WHILE || e->kind == MB_EXPR_LOOP || e->kind == MB_EXPR_FOR) {
        return expr_returns_ident(e->then_branch, name);
    }
    if (e->kind == MB_EXPR_MATCH) {
        for (i = 0u; i < e->arm_count; i += 1u) {
            if (expr_returns_ident(e->arms[i].body, name)) { return true; }
        }
    }
    return false;
}

static MbType *resolve_expr(MbResolver *r, MbExpr *e, MbType *expected);
static bool resolve_fn_body(MbResolver *r, size_t fn_idx);
static bool collect_mod_items(MbResolver *r, int32_t mod_id, MbItem *const *items, size_t item_count);

/* -------------------------------------------------------------------------
 * Demand-driven instantiation of Tuples, Structs, Enums, Functions, Traits
 * ------------------------------------------------------------------------- */

static int32_t ensure_simd_struct(MbResolver *r, MbType *el_ty, size_t lanes, MbSpan sp, MbStr *out_name) {
    MbStrBuf sb;
    MbStr name;
    int32_t existing;
    MbItem *st;
    MbFieldDecl *fld;

    if (lanes == 0u) { lanes = 1u; }
    mb_strbuf_init(&sb);
    mb_strbuf_push_cstr(&sb, "Simd__");
    mb_mangle_type_into(&sb, el_ty);
    mb_strbuf_push_cstr(&sb, "__");
    mb_strbuf_push_u64(&sb, (uint64_t)lanes);
    name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    if (out_name != NULL) { *out_name = name; }

    existing = find_concrete_struct(r, name);
    if (existing >= 0) { return existing; }

    st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    fld = (MbFieldDecl *)mb_arena_alloc(r->arena, sizeof(MbFieldDecl), 8u);
    fld->name = mb_str_from_cstr("lanes");
    fld->ty = make_array_ty(r, el_ty, lanes, sp);
    fld->span = sp;
    st->kind = MB_ITEM_STRUCT;
    st->span = sp;
    st->name = name;
    st->field_count = 1u;
    st->fields = fld;
    if (!rvec_push(&r->structs, &st)) {
        r_error(r, sp, "out of memory");
        return -1;
    }
    return (int32_t)(r->structs.len - 1u);
}

static bool is_simd_struct_ty(MbResolver *r, const MbType *ty, MbType **el_out, size_t *lanes_out) {
    const MbItem *st;
    if (ty == NULL || ty->kind != MB_TY_NAMED || ty->is_enum_ty || ty->resolved_sym_idx < 0) {
        return false;
    }
    st = get_struct(r, (size_t)ty->resolved_sym_idx);
    if (st->name.len > 6u && memcmp(st->name.ptr, "Simd__", 6u) == 0 &&
        st->field_count == 1u && st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_ARRAY) {
        if (el_out != NULL) { *el_out = st->fields[0].ty->inner; }
        if (lanes_out != NULL) { *lanes_out = st->fields[0].ty->array_len; }
        return true;
    }
    return false;
}

static int32_t ensure_tuple_struct(MbResolver *r, MbType *const *elems, size_t count, MbSpan sp, MbStr *out_name) {
    MbStrBuf sb;
    MbStr name;
    int32_t existing;
    MbItem *st;
    size_t i;

    mb_strbuf_init(&sb);
    mb_strbuf_push_cstr(&sb, "MbTuple");
    mb_strbuf_push_u64(&sb, (uint64_t)count);
    for (i = 0u; i < count; i += 1u) {
        mb_strbuf_push_cstr(&sb, "__");
        mb_mangle_type_into(&sb, elems[i]);
    }
    name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    if (out_name != NULL) {
        *out_name = name;
    }

    existing = find_concrete_struct(r, name);
    if (existing >= 0) {
        return existing;
    }

    st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    st->kind = MB_ITEM_STRUCT;
    st->span = sp;
    st->name = name;
    st->is_tuple_struct = true;
    st->field_count = count;
    st->fields = (MbFieldDecl *)mb_arena_alloc_array(r->arena, count, sizeof(MbFieldDecl), 8u);
    for (i = 0u; i < count; i += 1u) {
        MbStrBuf fn_sb;
        mb_strbuf_init(&fn_sb);
        mb_strbuf_push_char(&fn_sb, '_');
        mb_strbuf_push_u64(&fn_sb, (uint64_t)i);
        st->fields[i].name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&fn_sb));
        mb_strbuf_free(&fn_sb);
        st->fields[i].ty = elems[i];
        st->fields[i].span = sp;
    }
    if (!rvec_push(&r->structs, &st)) {
        r_error(r, sp, "out of memory");
        return -1;
    }
    return (int32_t)(r->structs.len - 1u);
}

static bool check_generic_bounds(
    MbResolver *r,
    const MbGenericParam *gparams,
    size_t gcount,
    MbType *const *targs,
    int32_t def_mod_id,
    MbSpan use_span
);

static bool eval_const_u64(MbResolver *r, const MbExpr *e, int32_t mod_id, uint64_t *out);

static MbType *apply_const_param_type(MbArena *arena, const MbGenericParam *gp, MbType *arg) {
    if (gp != NULL && gp->is_const && gp->const_ty != NULL && gp->const_ty->kind == MB_TY_PRIM &&
        arg != NULL && arg->kind == MB_TY_CONST_VAL) {
        MbType *cp = (MbType *)mb_arena_alloc(arena, sizeof(MbType), 8u);
        *cp = *arg;
        cp->prim = gp->const_ty->prim;
        return cp;
    }
    return arg;
}

static int32_t instantiate_struct(
    MbResolver *r,
    int32_t tmpl_idx,
    MbType *const *targs,
    size_t targ_count,
    MbSpan use_span,
    MbStr *out_name
) {
    MbSymItem *si = get_struct_tmpl(r, (size_t)tmpl_idx);
    MbItem *tmpl = si->item;
    MbStr inst_name;
    int32_t existing;
    MbItem *cloned;
    size_t i;

    if (targ_count < tmpl->generic_count) {
        /* Fill omitted trailing defaulted generic params (e.g. `struct Map<K, V, A = Global>`) */
        bool all_defaulted = true;
        MbType **filled = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
        for (i = 0u; i < targ_count; i += 1u) {
            filled[i] = targs[i];
        }
        for (i = targ_count; i < tmpl->generic_count; i += 1u) {
            if (!tmpl->generics[i].is_const && tmpl->generics[i].default_ty != NULL) {
                MbStr *pnames = (MbStr *)mb_arena_alloc_array(r->arena, i > 0u ? i : 1u, sizeof(MbStr), 8u);
                MbSubst sub;
                size_t k;
                MbType *dt;
                for (k = 0u; k < i; k += 1u) { pnames[k] = tmpl->generics[k].name; }
                sub.names = pnames;
                sub.tys = filled;
                sub.count = i;
                dt = mb_clone_type_subst(r->arena, tmpl->generics[i].default_ty, (i > 0u) ? &sub : NULL);
                if (!resolve_type(r, dt, si->mod_id, NULL)) { return -1; }
                filled[i] = dt;
            } else if (tmpl->generics[i].is_const && tmpl->generics[i].default_const_expr != NULL) {
                uint64_t cv = 0u;
                MbType *ct = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                if (!eval_const_u64(r, tmpl->generics[i].default_const_expr, si->mod_id, &cv)) {
                    all_defaulted = false;
                    break;
                }
                ct->kind = MB_TY_CONST_VAL;
                ct->array_len = cv;
                ct->span = use_span;
                ct->resolved_sym_idx = -1;
                ct->closure_id = -1;
                ct->dyn_trait_idx = -1;
                filled[i] = ct;
            } else {
                all_defaulted = false;
                break;
            }
        }
        if (all_defaulted) {
            targs = filled;
            targ_count = tmpl->generic_count;
        }
    }
    if (targ_count != tmpl->generic_count) {
        r_error_sym(r, use_span, "wrong number of type arguments for struct", si->local_name);
        return -1;
    }
    if (!check_generic_bounds(r, tmpl->generics, tmpl->generic_count, targs, si->mod_id, use_span)) {
        return -1;
    }

    inst_name = mb_mangle_inst_name(r->arena, si->c_name, targs, targ_count);
    if (out_name != NULL) {
        *out_name = inst_name;
    }
    existing = find_concrete_struct(r, inst_name);
    if (existing >= 0) {
        return existing;
    }

    if (r->mono_count >= 4096u) {
        r_error(r, use_span, "monomorphization limit exceeded");
        return -1;
    }
    r->mono_count += 1u;

    {
        MbStr *pnames = NULL;
        MbSubst subst;
        if (targ_count > 0u) {
            MbType **ctargs = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            pnames = (MbStr *)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbStr), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                pnames[i] = tmpl->generics[i].name;
                ctargs[i] = apply_const_param_type(r->arena, &tmpl->generics[i], targs[i]);
            }
            subst.tys = ctargs;
        } else {
            subst.tys = targs;
        }
        subst.names = pnames;
        subst.count = targ_count;
        cloned = mb_clone_item_subst(r->arena, tmpl, (targ_count > 0u) ? &subst : NULL);
        cloned->name = inst_name;
        if (targ_count > 0u) {
            cloned->inst_type_args = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                cloned->inst_type_args[i] = targs[i];
            }
            cloned->inst_type_arg_count = targ_count;
        }
    }

    /* Register before resolving fields so recursive pointer fields work */
    if (!rvec_push(&r->structs, &cloned)) {
        r_error(r, use_span, "out of memory");
        return -1;
    }
    existing = (int32_t)(r->structs.len - 1u);

    for (i = 0u; i < cloned->field_count; i += 1u) {
        size_t k;
        for (k = 0u; k < i; k += 1u) {
            if (mb_str_eq(cloned->fields[k].name, cloned->fields[i].name)) {
                r_error_sym2(r, cloned->fields[i].span, "duplicate field", cloned->fields[i].name,
                             "in struct", cloned->name);
                return -1;
            }
        }
        if (!resolve_type(r, cloned->fields[i].ty, si->mod_id, NULL)) {
            return -1;
        }
    }
    if (cloned->field_count == 1u && cloned->fields[0].ty != NULL &&
        (cloned->fields[0].ty->is_unsized_slice || cloned->fields[0].ty->is_dst_struct)) {
        cloned->is_dst_struct = true;
    }
    return existing;
}

static int32_t instantiate_enum(
    MbResolver *r,
    int32_t tmpl_idx,
    MbType *const *targs,
    size_t targ_count,
    MbSpan use_span,
    MbStr *out_name
) {
    MbSymItem *si = get_enum_tmpl(r, (size_t)tmpl_idx);
    MbItem *tmpl = si->item;
    MbStr inst_name;
    int32_t existing;
    MbItem *cloned;
    size_t i;

    if (targ_count != tmpl->generic_count) {
        r_error_sym(r, use_span, "wrong number of type arguments for enum", si->local_name);
        return -1;
    }
    if (!check_generic_bounds(r, tmpl->generics, tmpl->generic_count, targs, si->mod_id, use_span)) {
        return -1;
    }

    inst_name = mb_mangle_inst_name(r->arena, si->c_name, targs, targ_count);
    if (out_name != NULL) {
        *out_name = inst_name;
    }
    existing = find_concrete_enum(r, inst_name);
    if (existing >= 0) {
        return existing;
    }

    if (r->mono_count >= 4096u) {
        r_error(r, use_span, "monomorphization limit exceeded");
        return -1;
    }
    r->mono_count += 1u;

    {
        MbStr *pnames = NULL;
        MbSubst subst;
        if (targ_count > 0u) {
            MbType **ctargs = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            pnames = (MbStr *)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbStr), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                pnames[i] = tmpl->generics[i].name;
                ctargs[i] = apply_const_param_type(r->arena, &tmpl->generics[i], targs[i]);
            }
            subst.tys = ctargs;
        } else {
            subst.tys = targs;
        }
        subst.names = pnames;
        subst.count = targ_count;
        cloned = mb_clone_item_subst(r->arena, tmpl, (targ_count > 0u) ? &subst : NULL);
        cloned->name = inst_name;
        if (targ_count > 0u) {
            cloned->inst_type_args = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                cloned->inst_type_args[i] = targs[i];
            }
            cloned->inst_type_arg_count = targ_count;
        }
        cloned->is_option_enum = tmpl->is_option_enum;
        cloned->is_result_enum = tmpl->is_result_enum;
    }

    if (!rvec_push(&r->enums, &cloned)) {
        r_error(r, use_span, "out of memory");
        return -1;
    }
    existing = (int32_t)(r->enums.len - 1u);

    /* Specialize prelude `Cow<B>` for unsized `str` (`Owned(MbString)`) and `[T]` (`Owned(Vec<T>)`) */
    if (si->mod_id == 0 && mb_str_eq_cstr(si->local_name, "Cow") &&
        targ_count == 1u && cloned->variant_count == 2u) {
        MbType *bt = targs[0];
        if (bt->kind == MB_TY_PRIM && bt->prim == MB_PRIM_STR) {
            int32_t mbs = find_concrete_struct(r, mb_str_from_cstr("MbString"));
            cloned->variants[0].tuple_tys[0] = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, use_span), false, use_span);
            if (mbs >= 0) {
                cloned->variants[1].tuple_tys[0] = make_named_ty(r, mb_str_from_cstr("MbString"), mbs, false, false, use_span);
            }
        } else if (bt->kind == MB_TY_SLICE && bt->inner != NULL) {
            int32_t vti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("Vec"));
            cloned->variants[0].tuple_tys[0] = bt;
            if (vti >= 0) {
                MbStr vname;
                int32_t vsi = instantiate_struct(r, vti, &bt->inner, 1u, use_span, &vname);
                if (vsi >= 0) {
                    cloned->variants[1].tuple_tys[0] = make_named_ty(r, vname, vsi, false, false, use_span);
                }
            }
        }
    }

    for (i = 0u; i < cloned->variant_count; i += 1u) {
        MbVariantDecl *vd = &cloned->variants[i];
        size_t k;
        for (k = 0u; k < i; k += 1u) {
            if (mb_str_eq(cloned->variants[k].name, vd->name)) {
                r_error_sym2(r, vd->span, "duplicate variant", vd->name, "in enum", cloned->name);
                return -1;
            }
        }
        if (vd->kind == MB_VAR_TUPLE) {
            for (k = 0u; k < vd->tuple_count; k += 1u) {
                if (!resolve_type(r, vd->tuple_tys[k], si->mod_id, NULL)) {
                    return -1;
                }
            }
        } else if (vd->kind == MB_VAR_STRUCT) {
            for (k = 0u; k < vd->field_count; k += 1u) {
                if (!resolve_type(r, vd->fields[k].ty, si->mod_id, NULL)) {
                    return -1;
                }
            }
        }
    }
    return existing;
}

/* Unify a template type pattern (containing generic param names) against a concrete type */
static bool unify_type_pattern(
    MbResolver *r,
    const MbType *pat,
    MbType *concrete,
    const MbGenericParam *gparams,
    size_t gcount,
    MbType **bindings,
    int32_t pat_mod_id
) {
    size_t i;
    if (r->unify_depth >= 64u) {
        return false;
    }
    if (pat == NULL || concrete == NULL) {
        return false;
    }

    /* Check if `pat` is a generic type parameter */
    if ((pat->kind == MB_TY_TYPE_PARAM) ||
        (pat->kind == MB_TY_IMPL_TRAIT && pat->name.len > 0u) ||
        (pat->kind == MB_TY_NAMED && pat->path_seg_count <= 1u && pat->type_arg_count == 0u)) {
        for (i = 0u; i < gcount; i += 1u) {
            if (mb_str_eq(gparams[i].name, pat->name)) {
                if (bindings[i] == NULL) {
                    bindings[i] = concrete;
                    return true;
                }
                return mb_type_compat(bindings[i], concrete) || mb_type_compat(concrete, bindings[i]);
            }
        }
    }

    if (pat->kind == MB_TY_PRIM && concrete->kind == MB_TY_PRIM) {
        return pat->prim == concrete->prim;
    }

    if (pat->kind == MB_TY_NAMED && mb_str_eq_cstr(pat->name, "Simd") && pat->type_arg_count == 2u) {
        MbType *cel = NULL;
        size_t cn = 0u;
        if (is_simd_struct_ty(r, concrete, &cel, &cn)) {
            MbType *cv = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
            memset(cv, 0, sizeof(*cv));
            cv->kind = MB_TY_CONST_VAL;
            cv->prim = MB_PRIM_USIZE;
            cv->array_len = cn;
            cv->resolved_sym_idx = -1;
            cv->closure_id = -1;
            cv->dyn_trait_idx = -1;
            return unify_type_pattern(r, pat->type_args[0], cel, gparams, gcount, bindings, pat_mod_id) &&
                   unify_type_pattern(r, pat->type_args[1], cv, gparams, gcount, bindings, pat_mod_id);
        }
    }

    if (pat->kind == MB_TY_REF && concrete->kind == MB_TY_REF) {
        if (pat->is_mut && !concrete->is_mut) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_REF && concrete->kind == MB_TY_SLICE) {
        if (pat->is_mut && !concrete->is_mut) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_RAW_PTR && concrete->kind == MB_TY_RAW_PTR) {
        if (pat->is_mut && !concrete->is_mut) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_SLICE && concrete->kind == MB_TY_SLICE) {
        if (pat->is_mut && !concrete->is_mut) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_SLICE && concrete->kind == MB_TY_ARRAY) {
        return unify_type_pattern(r, pat->inner, concrete->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_SLICE && concrete->kind == MB_TY_REF &&
        concrete->inner != NULL && concrete->inner->kind == MB_TY_ARRAY) {
        if (pat->is_mut && !concrete->is_mut) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete->inner->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_ARRAY && concrete->kind == MB_TY_ARRAY) {
        if (pat->array_len_const.len > 0u) {
            bool matched_cg = false;
            for (i = 0u; i < gcount; i += 1u) {
                if (gparams[i].is_const && mb_str_eq(gparams[i].name, pat->array_len_const)) {
                    if (bindings[i] == NULL) {
                        MbType *cv = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        cv->kind = MB_TY_CONST_VAL;
                        cv->span = concrete->span;
                        cv->array_len = concrete->array_len;
                        cv->resolved_sym_idx = -1;
                        cv->closure_id = -1;
                        cv->dyn_trait_idx = -1;
                        bindings[i] = cv;
                    } else if (bindings[i]->kind != MB_TY_CONST_VAL ||
                               bindings[i]->array_len != concrete->array_len) {
                        return false;
                    }
                    matched_cg = true;
                    break;
                }
            }
            if (!matched_cg && pat->array_len != concrete->array_len) {
                return false;
            }
        } else if (pat->array_len != concrete->array_len) {
            return false;
        }
        return unify_type_pattern(r, pat->inner, concrete->inner, gparams, gcount, bindings, pat_mod_id);
    }

    if (pat->kind == MB_TY_TUPLE && concrete->kind == MB_TY_TUPLE) {
        if (pat->type_arg_count != concrete->type_arg_count) {
            return false;
        }
        for (i = 0u; i < pat->type_arg_count; i += 1u) {
            if (!unify_type_pattern(r, pat->type_args[i], concrete->type_args[i],
                                    gparams, gcount, bindings, pat_mod_id)) {
                return false;
            }
        }
        return true;
    }

    if (pat->kind == MB_TY_NAMED && concrete->kind == MB_TY_NAMED) {
        MbResolvedPath rp;
        MbStr base_c_name = pat->name;
        if (pat->path_seg_count > 0u &&
            resolve_mod_path(r, pat_mod_id, pat->path_segs, pat->path_seg_count, &rp) &&
            !rp.has_tail) {
            base_c_name = make_prefixed_name(r->arena, get_mod(r, rp.mod_id)->prefix, rp.item_name);
        }
        if (pat->type_arg_count == 0u) {
            return mb_str_eq(base_c_name, concrete->name) || mb_str_eq(pat->name, concrete->name);
        }
        /* Match mangled concrete name prefix `Base__...` (checking both module-prefixed
         * `base_c_name` and unprefixed prelude `pat->name`, e.g. `Result`/`Option` inside
         * an `--extern` crate) and unify against template fields/variants. */
        if ((concrete->name.len > base_c_name.len + 2u &&
             memcmp(concrete->name.ptr, base_c_name.ptr, base_c_name.len) == 0 &&
             concrete->name.ptr[base_c_name.len] == '_' &&
             concrete->name.ptr[base_c_name.len + 1u] == '_') ||
            (concrete->name.len > pat->name.len + 2u &&
             memcmp(concrete->name.ptr, pat->name.ptr, pat->name.len) == 0 &&
             concrete->name.ptr[pat->name.len] == '_' &&
             concrete->name.ptr[pat->name.len + 1u] == '_')) {
            /* Match concrete struct/enum fields or variants against generic template */
            if (!concrete->is_enum_ty && concrete->resolved_sym_idx >= 0) {
                int32_t ti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                if (ti < 0) { ti = find_struct_tmpl_in(r, 0, pat->name); }
                if (ti >= 0) {
                    MbItem *tmpl = get_struct_tmpl(r, (size_t)ti)->item;
                    MbItem *conc = get_struct(r, (size_t)concrete->resolved_sym_idx);
                    if (conc->inst_type_arg_count == pat->type_arg_count && conc->inst_type_arg_count > 0u) {
                        for (i = 0u; i < pat->type_arg_count; i += 1u) {
                            if (!unify_type_pattern(r, pat->type_args[i], conc->inst_type_args[i],
                                                    gparams, gcount, bindings, pat_mod_id)) {
                                return false;
                            }
                        }
                        return true;
                    }
                    if (tmpl->generic_count == pat->type_arg_count && tmpl->field_count == conc->field_count) {
                        MbType **sub_b = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                        for (i = 0u; i < tmpl->field_count; i += 1u) {
                            (void)unify_type_pattern(r, tmpl->fields[i].ty, conc->fields[i].ty,
                                                     tmpl->generics, tmpl->generic_count, sub_b, pat_mod_id);
                        }
                        for (i = 0u; i < pat->type_arg_count; i += 1u) {
                            if (sub_b[i] == NULL ||
                                !unify_type_pattern(r, pat->type_args[i], sub_b[i],
                                                    gparams, gcount, bindings, pat_mod_id)) {
                                return false;
                            }
                        }
                        return true;
                    }
                }
            } else if (concrete->is_enum_ty && concrete->resolved_sym_idx >= 0) {
                int32_t ti = find_enum_tmpl_in(r, rp.mod_id, rp.item_name);
                if (ti < 0) { ti = find_enum_tmpl_in(r, 0, pat->name); }
                if (ti >= 0) {
                    MbItem *tmpl = get_enum_tmpl(r, (size_t)ti)->item;
                    MbItem *conc = get_enum(r, (size_t)concrete->resolved_sym_idx);
                    if (conc->inst_type_arg_count == pat->type_arg_count && conc->inst_type_arg_count > 0u) {
                        r->unify_depth += 1u;
                        for (i = 0u; i < pat->type_arg_count; i += 1u) {
                            if (!unify_type_pattern(r, pat->type_args[i], conc->inst_type_args[i],
                                                    gparams, gcount, bindings, pat_mod_id)) {
                                r->unify_depth -= 1u;
                                return false;
                            }
                        }
                        r->unify_depth -= 1u;
                        return true;
                    }
                    if (tmpl->generic_count == pat->type_arg_count && tmpl->variant_count == conc->variant_count) {
                        MbType **sub_b = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                        r->unify_depth += 1u;
                        for (i = 0u; i < tmpl->variant_count; i += 1u) {
                            size_t k;
                            if (tmpl->variants[i].kind == MB_VAR_TUPLE) {
                                for (k = 0u; k < tmpl->variants[i].tuple_count; k += 1u) {
                                    (void)unify_type_pattern(r, tmpl->variants[i].tuple_tys[k],
                                                             conc->variants[i].tuple_tys[k],
                                                             tmpl->generics, tmpl->generic_count, sub_b, pat_mod_id);
                                }
                            } else if (tmpl->variants[i].kind == MB_VAR_STRUCT) {
                                for (k = 0u; k < tmpl->variants[i].field_count; k += 1u) {
                                    (void)unify_type_pattern(r, tmpl->variants[i].fields[k].ty,
                                                             conc->variants[i].fields[k].ty,
                                                             tmpl->generics, tmpl->generic_count, sub_b, pat_mod_id);
                                }
                            }
                        }
                        for (i = 0u; i < pat->type_arg_count; i += 1u) {
                            if (sub_b[i] == NULL ||
                                !unify_type_pattern(r, pat->type_args[i], sub_b[i],
                                                    gparams, gcount, bindings, pat_mod_id)) {
                                r->unify_depth -= 1u;
                                return false;
                            }
                        }
                        r->unify_depth -= 1u;
                        return true;
                    }
                }
            }
        }
    }

    return false;
}

static bool is_builtin_marker_trait(MbStr name) {
    return mb_str_eq_cstr(name, "Copy") || mb_str_eq_cstr(name, "Clone") ||
           mb_str_eq_cstr(name, "PartialEq") || mb_str_eq_cstr(name, "Eq") ||
           mb_str_eq_cstr(name, "PartialOrd") || mb_str_eq_cstr(name, "Ord") ||
           mb_str_eq_cstr(name, "Hash") || mb_str_eq_cstr(name, "Default") ||
           mb_str_eq_cstr(name, "Debug") || mb_str_eq_cstr(name, "Display") ||
           mb_str_eq_cstr(name, "Send") || mb_str_eq_cstr(name, "Sync") ||
           mb_str_eq_cstr(name, "Sized") || mb_str_eq_cstr(name, "Error") ||
           mb_str_eq_cstr(name, "Borrow") || mb_str_eq_cstr(name, "Allocator") ||
           mb_str_eq_cstr(name, "Fn") || mb_str_eq_cstr(name, "FnMut") ||
           mb_str_eq_cstr(name, "FnOnce") || mb_str_eq_cstr(name, "AsRef") ||
           mb_str_eq_cstr(name, "AsMut") || mb_str_eq_cstr(name, "Unpin") ||
           mb_str_eq_cstr(name, "AllocatorClone") || mb_str_eq_cstr(name, "StaticAllocator");
}

static bool check_generic_bounds_opt(
    MbResolver *r,
    const MbGenericParam *gparams,
    size_t gcount,
    MbType *const *targs,
    int32_t def_mod_id,
    MbSpan use_span,
    bool silent
);

static bool type_implements_trait(MbResolver *r, MbType *concrete_ty, int32_t trait_idx) {
    size_t i;
    bool res = false;
    if (concrete_ty != NULL && concrete_ty->kind == MB_TY_DYN_TRAIT && concrete_ty->dyn_trait_idx >= 0 &&
        trait_idx >= 0 && (size_t)trait_idx < r->traits.len) {
        MbDynTraitRec *dt = get_dyn_trait(r, (size_t)concrete_ty->dyn_trait_idx);
        if (dt->trait_item == get_trait(r, (size_t)trait_idx)->item) {
            return true;
        }
    }
    if (trait_idx >= 0 && (size_t)trait_idx < r->traits.len) {
        MbStr tname = get_trait(r, (size_t)trait_idx)->local_name;
        if (is_builtin_marker_trait(tname)) {
            return true;
        }
        if ((mb_str_eq_cstr(tname, "IntoIterator") || mb_str_eq_cstr(tname, "Iterator") ||
             mb_str_eq_cstr(tname, "ExactSizeIterator") || mb_str_eq_cstr(tname, "DoubleEndedIterator") ||
             mb_str_eq_cstr(tname, "FusedIterator")) && concrete_ty != NULL) {
            if (mb_str_eq_cstr(tname, "IntoIterator") &&
                (concrete_ty->kind == MB_TY_SLICE || concrete_ty->kind == MB_TY_ARRAY ||
                 (concrete_ty->kind == MB_TY_REF && concrete_ty->inner != NULL &&
                  (concrete_ty->inner->kind == MB_TY_SLICE || concrete_ty->inner->kind == MB_TY_ARRAY)))) {
                return true;
            }
            if (concrete_ty->kind == MB_TY_NAMED && !concrete_ty->is_enum_ty) {
                MbStr sn = concrete_ty->name;
                if ((sn.len > 6u && memcmp(sn.ptr, "Iter__", 6u) == 0) ||
                    (sn.len > 9u && memcmp(sn.ptr, "IterMut__", 9u) == 0) ||
                    (sn.len > 12u && memcmp(sn.ptr, "CopiedIter__", 12u) == 0) ||
                    (sn.len > 9u && memcmp(sn.ptr, "RevIter__", 9u) == 0) ||
                    (sn.len > 9u && memcmp(sn.ptr, "MapIter__", 9u) == 0) ||
                    (sn.len > 12u && memcmp(sn.ptr, "FilterIter__", 12u) == 0) ||
                    (sn.len > 15u && memcmp(sn.ptr, "FilterAdapter__", 15u) == 0) ||
                    (sn.len > 12u && memcmp(sn.ptr, "SliceSplit__", 12u) == 0) ||
                    (sn.len > 9u && memcmp(sn.ptr, "ZipIter__", 9u) == 0) ||
                    (sn.len > 7u && memcmp(sn.ptr, "Range__", 7u) == 0) ||
                    (sn.len > 8u && memcmp(sn.ptr, "Chunks__", 8u) == 0) ||
                    (sn.len > 13u && memcmp(sn.ptr, "ChunksExact__", 13u) == 0) ||
                    mb_str_eq_cstr(sn, "MbChars") || mb_str_eq_cstr(sn, "MbCharIndices") ||
                    mb_str_eq_cstr(sn, "MbLines") || mb_str_eq_cstr(sn, "MbStrSplitIter") ||
                    mb_str_eq_cstr(sn, "MbUtf8Chunks")) {
                    return true;
                }
            }
        }
    }
    if (r->trait_check_depth >= 12u) {
        return false;
    }
    r->trait_check_depth += 1u;
    for (i = 0u; i < r->impls.len; i += 1u) {
        MbImplRec *ir = get_impl(r, i);
        MbItem *imp = ir->item;
        if (ir->trait_idx != trait_idx) {
            continue;
        }
        if (imp->generic_count == 0u) {
            MbType *resolved_target = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
            if (resolve_type(r, resolved_target, ir->mod_id, NULL) &&
                mb_type_eq(resolved_target, concrete_ty)) {
                res = true;
                break;
            }
        } else {
            MbType **bindings = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
            if (unify_type_pattern(r, imp->impl_target_ty, concrete_ty,
                                   imp->generics, imp->generic_count, bindings, ir->mod_id)) {
                size_t k;
                bool all_bound = true;
                for (k = 0u; k < imp->generic_count; k += 1u) {
                    if (bindings[k] == NULL) {
                        /* Trait-level universally quantified param (e.g. `impl<P: Copy + Eq> Planted<P> for NoPlant`) */
                        bindings[k] = make_prim_ty(r, MB_PRIM_UNIT, imp->span);
                    }
                }
                if (all_bound &&
                    check_generic_bounds_opt(r, imp->generics, imp->generic_count, bindings, ir->mod_id, imp->span, true)) {
                    res = true;
                    break;
                }
            }
        }
    }
    r->trait_check_depth -= 1u;
    return res;
}

static int32_t ensure_dyn_trait(MbResolver *r, int32_t trait_idx) {
    MbSymItem *tsi = get_trait(r, (size_t)trait_idx);
    size_t i;
    MbDynTraitRec rec;
    for (i = 0u; i < r->dyn_traits.len; i += 1u) {
        if (mb_str_eq(get_dyn_trait(r, i)->name, tsi->c_name)) {
            return (int32_t)i;
        }
    }
    rec.name = tsi->c_name;
    rec.trait_item = tsi->item;
    if (!rvec_push(&r->dyn_traits, &rec)) {
        return -1;
    }
    return (int32_t)(r->dyn_traits.len - 1u);
}

static int32_t find_or_instantiate_method(
    MbResolver *r,
    MbType *target_ty,
    MbStr method_name,
    MbType *const *method_targs,
    size_t method_targ_count,
    MbSpan use_span
);

static int32_t ensure_dyn_impl(MbResolver *r, int32_t dyn_trait_idx, MbType *concrete_ty, MbSpan sp) {
    MbDynTraitRec *dt = get_dyn_trait(r, (size_t)dyn_trait_idx);
    MbItem *tr = dt->trait_item;
    MbStr c_name = type_canonical_name(r, concrete_ty);
    size_t i;
    MbDynImplRec rec;
    for (i = 0u; i < r->dyn_impls.len; i += 1u) {
        MbDynImplRec *existing = get_dyn_impl(r, i);
        if (existing->dyn_trait_idx == dyn_trait_idx && mb_str_eq(existing->concrete_c_name, c_name)) {
            return (int32_t)i;
        }
    }
    memset(&rec, 0, sizeof(rec));
    rec.dyn_trait_idx = dyn_trait_idx;
    rec.concrete_ty = concrete_ty;
    rec.concrete_c_name = c_name;
    rec.method_count = tr->method_count;
    if (tr->method_count > 0u) {
        rec.method_fn_idxs = (int32_t *)mb_arena_alloc_array(r->arena, tr->method_count, sizeof(int32_t), 8u);
        for (i = 0u; i < tr->method_count; i += 1u) {
            int32_t fi = find_or_instantiate_method(r, concrete_ty, tr->methods[i]->name, NULL, 0u, sp);
            rec.method_fn_idxs[i] = fi;
        }
    }
    if (!rvec_push(&r->dyn_impls, &rec)) {
        return -1;
    }
    return (int32_t)(r->dyn_impls.len - 1u);
}

/* Resolve associated type `BaseTy::AssocName[<gat_args>]` or `<BaseTy as Trait>::AssocName` */
static MbType *resolve_assoc_type_gat(
    MbResolver *r,
    MbType *base_ty,
    MbStr opt_trait_name,
    MbStr assoc_name,
    MbType *const *gat_args,
    size_t gat_arg_count,
    int32_t mod_id,
    MbSpan sp
) {
    size_t i;
    (void)mod_id;
    for (i = 0u; i < r->impls.len; i += 1u) {
        MbImplRec *ir = get_impl(r, i);
        MbItem *imp = ir->item;
        MbType **bindings = NULL;
        size_t j;
        if (imp->assoc_type_count == 0u) {
            continue;
        }
        if (opt_trait_name.len > 0u && ir->trait_idx >= 0) {
            MbSymItem *tsi = get_trait(r, (size_t)ir->trait_idx);
            if (!mb_str_eq(tsi->local_name, opt_trait_name) && !mb_str_eq(tsi->c_name, opt_trait_name)) {
                continue;
            }
        }
        if (imp->generic_count == 0u) {
            MbType *rt = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
            if (!resolve_type(r, rt, ir->mod_id, NULL) || !mb_type_eq(rt, base_ty)) {
                continue;
            }
        } else {
            bindings = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
            if (!unify_type_pattern(r, imp->impl_target_ty, base_ty,
                                    imp->generics, imp->generic_count, bindings, ir->mod_id)) {
                continue;
            }
            {
                bool all_bound = true;
                for (j = 0u; j < imp->generic_count; j += 1u) {
                    if (bindings[j] == NULL) { all_bound = false; break; }
                }
                if (!all_bound) { continue; }
            }
        }
        for (j = 0u; j < imp->assoc_type_count; j += 1u) {
            if (mb_str_eq(imp->assoc_types[j].name, assoc_name) && imp->assoc_types[j].ty != NULL) {
                size_t gc = (gat_arg_count == imp->assoc_types[j].generic_count) ? gat_arg_count : 0u;
                size_t total_s = imp->generic_count + gc + 1u;
                MbStr *snames = (MbStr *)mb_arena_alloc_array(r->arena, total_s, sizeof(MbStr), 8u);
                MbType **stys = (MbType **)mb_arena_alloc_array(r->arena, total_s, sizeof(MbType *), 8u);
                MbSubst subst;
                MbType *res_ty;
                size_t k;
                for (k = 0u; k < imp->generic_count; k += 1u) {
                    snames[k] = imp->generics[k].name;
                    stys[k] = bindings[k];
                }
                for (k = 0u; k < gc; k += 1u) {
                    snames[imp->generic_count + k] = imp->assoc_types[j].generics[k].name;
                    stys[imp->generic_count + k] = gat_args[k];
                }
                snames[imp->generic_count + gc] = mb_str_from_cstr("Self");
                stys[imp->generic_count + gc] = base_ty;
                subst.names = snames;
                subst.tys = stys;
                subst.count = total_s;
                res_ty = mb_clone_type_subst(r->arena, imp->assoc_types[j].ty, &subst);
                if (!resolve_type(r, res_ty, ir->mod_id, base_ty)) {
                    return NULL;
                }
                return res_ty;
            }
        }
    }
    /* Fallback to integrated Hindley-Milner / blanket / supertrait projection in trait_solver.c */
    if (r->ts_populated && base_ty != NULL) {
        MbTyId base_id = mb_ts_from_ast_type(&r->ts, base_ty, NULL, 0u);
        MbTsProjResult pres;
        if (base_id != MB_TY_ID_NONE &&
            mb_project_assoc(&r->ts, base_id, opt_trait_name, NULL, 0u, assoc_name, &pres) == MB_SOLVE_OK &&
            pres.resolved_ty != MB_TY_ID_NONE) {
            MbType *ast_res = mb_ts_to_ast_type(&r->ts, r->arena, pres.resolved_ty);
            if (ast_res != NULL && resolve_type(r, ast_res, r->cur_mod_id, base_ty)) {
                return ast_res;
            }
        }
    }
    r_error_sym(r, sp, "cannot resolve associated type", assoc_name);
    return NULL;
}

static MbType *resolve_assoc_type(
    MbResolver *r,
    MbType *base_ty,
    MbStr opt_trait_name,
    MbStr assoc_name,
    int32_t mod_id,
    MbSpan sp
) {
    return resolve_assoc_type_gat(r, base_ty, opt_trait_name, assoc_name, NULL, 0u, mod_id, sp);
}

static bool check_generic_bounds_opt(
    MbResolver *r,
    const MbGenericParam *gparams,
    size_t gcount,
    MbType *const *targs,
    int32_t def_mod_id,
    MbSpan use_span,
    bool silent
) {
    size_t i;
    for (i = 0u; i < gcount; i += 1u) {
        size_t b;
        for (b = 0u; b < gparams[i].bound_count; b += 1u) {
            MbResolvedPath rp;
            int32_t ti = -1;
            if (resolve_mod_path(r, def_mod_id, gparams[i].bounds[b].segs, gparams[i].bounds[b].seg_count, &rp) &&
                !rp.has_tail) {
                ti = find_trait_in(r, rp.mod_id, rp.item_name);
                if (ti < 0) { ti = find_trait_in(r, 0, rp.item_name); }
            }
            if (ti < 0) {
                MbStr bname = gparams[i].bounds[b].segs[gparams[i].bounds[b].seg_count - 1u];
                /* Allow standard marker bounds (Copy, Clone, Sized, Send, Sync) gracefully */
                if (mb_str_eq_cstr(bname, "Copy") || mb_str_eq_cstr(bname, "Clone") ||
                    mb_str_eq_cstr(bname, "Sized") || mb_str_eq_cstr(bname, "Send") ||
                    mb_str_eq_cstr(bname, "Sync") || mb_str_eq_cstr(bname, "PartialEq") ||
                    mb_str_eq_cstr(bname, "Eq") || mb_str_eq_cstr(bname, "Debug") ||
                    mb_str_eq_cstr(bname, "Display") || mb_str_eq_cstr(bname, "Write") ||
                    mb_str_eq_cstr(bname, "Default") || mb_str_eq_cstr(bname, "Ord") ||
                    mb_str_eq_cstr(bname, "PartialOrd") || mb_str_eq_cstr(bname, "Hash")) {
                    continue;
                }
                if (!silent) {
                    r_error_sym(r, gparams[i].bounds[b].span, "unknown trait bound", bname);
                }
                return false;
            }
            if (!type_implements_trait(r, targs[i], ti)) {
                if (!silent) {
                    r_error_sym2(r, use_span, "type", type_canonical_name(r, targs[i]),
                                 "does not implement trait", get_trait(r, (size_t)ti)->local_name);
                }
                return false;
            }
        }
    }
    return true;
}

static bool check_generic_bounds(
    MbResolver *r,
    const MbGenericParam *gparams,
    size_t gcount,
    MbType *const *targs,
    int32_t def_mod_id,
    MbSpan use_span
) {
    return check_generic_bounds_opt(r, gparams, gcount, targs, def_mod_id, use_span, false);
}

static int32_t instantiate_free_fn(
    MbResolver *r,
    int32_t tmpl_idx,
    MbType *const *targs,
    size_t targ_count,
    MbSpan use_span
) {
    MbSymItem *si = get_fn_tmpl(r, (size_t)tmpl_idx);
    MbItem *tmpl = si->item;
    MbStr inst_name;
    int32_t existing;
    MbItem *cloned;
    MbFnRec rec;
    size_t i;

    if (targ_count != tmpl->generic_count) {
        r_error_sym(r, use_span, "wrong number of type arguments for function", si->local_name);
        return -1;
    }
    if (!check_generic_bounds(r, tmpl->generics, tmpl->generic_count, targs, si->mod_id, use_span)) {
        return -1;
    }

    inst_name = tmpl->is_extern_c ? tmpl->name
                                  : mb_mangle_inst_name(r->arena, si->c_name, targs, targ_count);
    existing = find_concrete_free_fn(r, inst_name);
    if (existing >= 0) {
        return existing;
    }

    if (r->mono_count >= 4096u) {
        r_error(r, use_span, "monomorphization limit exceeded");
        return -1;
    }
    r->mono_count += 1u;

    {
        MbStr *pnames = NULL;
        MbSubst subst;
        if (targ_count > 0u) {
            MbType **ctargs = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            pnames = (MbStr *)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbStr), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                pnames[i] = tmpl->generics[i].name;
                ctargs[i] = apply_const_param_type(r->arena, &tmpl->generics[i], targs[i]);
            }
            subst.tys = ctargs;
        } else {
            subst.tys = targs;
        }
        subst.names = pnames;
        subst.count = targ_count;
        cloned = mb_clone_item_subst(r->arena, tmpl, (targ_count > 0u) ? &subst : NULL);
        cloned->name = inst_name;
        if (targ_count > 0u) {
            cloned->inst_type_args = (MbType **)mb_arena_alloc_array(r->arena, targ_count, sizeof(MbType *), 8u);
            for (i = 0u; i < targ_count; i += 1u) {
                cloned->inst_type_args[i] = targs[i];
            }
            cloned->inst_type_arg_count = targ_count;
        }
        cloned->impl_type = mb_str_empty();
    }

    for (i = 0u; i < cloned->param_count; i += 1u) {
        if (!resolve_type(r, cloned->params[i].ty, si->mod_id, NULL)) {
            return -1;
        }
    }
    for (i = 0u; i < cloned->using_count; i += 1u) {
        if (!resolve_type(r, cloned->usings[i].ty, si->mod_id, NULL)) {
            return -1;
        }
    }
    if (cloned->ret_ty == NULL) {
        cloned->ret_ty = make_prim_ty(r, MB_PRIM_UNIT, cloned->span);
    } else if (!resolve_type(r, cloned->ret_ty, si->mod_id, NULL)) {
        return -1;
    }

    memset(&rec, 0, sizeof(rec));
    cloned->is_extern_crate = (get_mod(r, si->mod_id)->crate_root_id != 0);
    rec.item = cloned;
    rec.mod_id = si->mod_id;
    rec.self_ty = NULL;
    rec.body_resolved = false;
    if (!rvec_push(&r->fns, &rec)) {
        r_error(r, use_span, "out of memory");
        return -1;
    }
    return (int32_t)(r->fns.len - 1u);
}

/* Look up or demand-instantiate a method (inherent or trait, including trait default methods) */
static bool ret_ty_matches_hint(MbResolver *r, const MbType *cand_ret, const MbType *want_ret) {
    if (cand_ret == NULL || want_ret == NULL) {
        return true;
    }
    if (mb_type_eq(cand_ret, want_ret)) {
        return true;
    }
    if (cand_ret->kind == MB_TY_NAMED && cand_ret->is_enum_ty && cand_ret->resolved_sym_idx >= 0) {
        const MbItem *en = get_enum(r, (size_t)cand_ret->resolved_sym_idx);
        if (en->is_result_enum && en->variants[0].tuple_count == 1u &&
            mb_type_eq(en->variants[0].tuple_tys[0], want_ret)) {
            return true;
        }
        if (en->is_option_enum && en->variants[1].tuple_count == 1u &&
            mb_type_eq(en->variants[1].tuple_tys[0], want_ret)) {
            return true;
        }
    }
    return false;
}

static int32_t find_or_instantiate_method(
    MbResolver *r,
    MbType *target_ty,
    MbStr method_name,
    MbType *const *method_targs,
    size_t method_targ_count,
    MbSpan use_span
) {
    MbStr c_target = type_canonical_name(r, target_ty);
    MbStr c_mname = mb_mangle_inst_name(r->arena, method_name, method_targs, method_targ_count);
    int32_t existing = find_concrete_method(r, c_target, c_mname);
    size_t trait_match_count = 0u;
    int pass;

    /* Count how many trait impls on `target_ty` define `method_name` (e.g. `impl Narrow<u8/u32> for usize`) */
    {
        size_t ti;
        for (ti = 0u; ti < r->impls.len; ti += 1u) {
            MbImplRec *ir = get_impl(r, ti);
            MbItem *imp = ir->item;
            size_t mj;
            bool has_m = false;
            if (ir->trait_idx < 0 || imp->generic_count != 0u) {
                continue;
            }
            for (mj = 0u; mj < imp->method_count; mj += 1u) {
                if (mb_str_eq(imp->methods[mj]->name, method_name)) {
                    has_m = true;
                    break;
                }
            }
            if (!has_m) { continue; }
            {
                MbType *rt = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                if (resolve_type(r, rt, ir->mod_id, NULL) && mb_type_eq(rt, target_ty)) {
                    trait_match_count += 1u;
                    if (trait_match_count >= 2u) { break; }
                }
            }
        }
    }

    if (existing >= 0 && trait_match_count < 2u) {
        return existing;
    }

    /* Pass 0: inherent impls; Pass 1: trait impls (override + default methods) */
    for (pass = 0; pass < 2; pass += 1) {
        size_t i;
        for (i = 0u; i < r->impls.len; i += 1u) {
            MbImplRec *ir = get_impl(r, i);
            MbItem *imp = ir->item;
            MbType **bindings = NULL;
            MbItem *found_m = NULL;
            int32_t method_mod_id = ir->mod_id;
            bool has_extra_impl_targs = false;
            size_t j;

            if ((pass == 0 && ir->trait_idx >= 0) || (pass == 1 && ir->trait_idx < 0)) {
                continue;
            }

            if (imp->generic_count == 0u) {
                MbType *rt = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                if (!resolve_type(r, rt, ir->mod_id, NULL) || !mb_type_eq(rt, target_ty)) {
                    continue;
                }
            } else {
                bindings = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
                if (!unify_type_pattern(r, imp->impl_target_ty, target_ty,
                                        imp->generics, imp->generic_count, bindings, ir->mod_id)) {
                    continue;
                }
            }

            /* Search impl's own methods first */
            for (j = 0u; j < imp->method_count; j += 1u) {
                if (mb_str_eq(imp->methods[j]->name, method_name)) {
                    found_m = imp->methods[j];
                    break;
                }
            }

            /* If trait impl and not overridden, search trait's default methods */
            if (found_m == NULL && ir->trait_idx >= 0) {
                MbSymItem *tsi = get_trait(r, (size_t)ir->trait_idx);
                MbItem *tr = tsi->item;
                for (j = 0u; j < tr->method_count; j += 1u) {
                    if (mb_str_eq(tr->methods[j]->name, method_name) && tr->methods[j]->body != NULL) {
                        found_m = tr->methods[j];
                        method_mod_id = tsi->mod_id;
                        break;
                    }
                }
            }

            if (found_m == NULL) {
                continue;
            }

            if (imp->generic_count > 0u) {
                bool all_bound = true;
                for (j = 0u; j < imp->generic_count; j += 1u) {
                    if (bindings[j] == NULL) {
                        has_extra_impl_targs = true;
                        if (r->cur_call_arg_tys != NULL && r->cur_call_arg_count == found_m->param_count) {
                            size_t ai;
                            for (ai = 0u; ai < found_m->param_count; ai += 1u) {
                                if (r->cur_call_arg_tys[ai] != NULL) {
                                    (void)unify_type_pattern(r, found_m->params[ai].ty, r->cur_call_arg_tys[ai],
                                                             imp->generics, imp->generic_count, bindings, ir->mod_id);
                                }
                            }
                        }
                        if (bindings[j] == NULL) { all_bound = false; break; }
                    }
                }
                if (!all_bound) {
                    continue;
                }
                if (!check_generic_bounds_opt(r, imp->generics, imp->generic_count, bindings, ir->mod_id, use_span, true)) {
                    continue;
                }
            }

            if (method_targ_count != found_m->generic_count) {
                r_error_sym(r, use_span, "wrong number of type arguments for method", method_name);
                return -1;
            }
            if (method_targ_count > 0u &&
                !check_generic_bounds(r, found_m->generics, found_m->generic_count,
                                      method_targs, method_mod_id, use_span)) {
                return -1;
            }

            /* Build combined substitution: impl generics + method generics + Self -> target_ty */
            {
                size_t total_s = imp->generic_count + method_targ_count + 1u;
                MbStr *snames = (MbStr *)mb_arena_alloc_array(r->arena, total_s, sizeof(MbStr), 8u);
                MbType **stys = (MbType **)mb_arena_alloc_array(r->arena, total_s, sizeof(MbType *), 8u);
                size_t k = 0u;
                MbSubst subst;
                MbItem *cloned;
                MbFnRec rec;
                MbStr inst_mname = has_extra_impl_targs
                                       ? mb_mangle_inst_name(r->arena, c_mname, bindings, imp->generic_count)
                                       : c_mname;

                for (j = 0u; j < imp->generic_count; j += 1u) {
                    snames[k] = imp->generics[j].name;
                    stys[k] = apply_const_param_type(r->arena, &imp->generics[j], bindings[j]);
                    k += 1u;
                }
                for (j = 0u; j < method_targ_count; j += 1u) {
                    snames[k] = found_m->generics[j].name;
                    stys[k] = apply_const_param_type(r->arena, &found_m->generics[j], method_targs[j]);
                    k += 1u;
                }
                snames[k] = mb_str_from_cstr("Self");
                stys[k] = target_ty;
                k += 1u;

                subst.names = snames;
                subst.tys = stys;
                subst.count = k;

                /* Disambiguate overloaded trait methods (e.g. `impl Narrow<u8/u32> for usize`) by return type */
                if (pass == 1 && trait_match_count >= 2u && found_m->ret_ty != NULL) {
                    MbType *cand_ret = mb_clone_type_subst(r->arena, found_m->ret_ty, &subst);
                    MbType *want_ret = (r->cur_fn != NULL) ? r->cur_fn->ret_ty : NULL;
                    if (!resolve_type(r, cand_ret, method_mod_id, target_ty)) {
                        continue;
                    }
                    if (want_ret != NULL && !ret_ty_matches_hint(r, cand_ret, want_ret)) {
                        continue;
                    }
                    {
                        MbStrBuf msb;
                        int32_t ex2;
                        mb_strbuf_init(&msb);
                        mb_strbuf_push_str(&msb, c_mname);
                        mb_strbuf_push_cstr(&msb, "__r__");
                        mb_mangle_type_into(&msb, cand_ret);
                        inst_mname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&msb));
                        mb_strbuf_free(&msb);
                        ex2 = find_concrete_method(r, c_target, inst_mname);
                        if (ex2 >= 0) {
                            return ex2;
                        }
                    }
                }

                {
                    int32_t dup_ex = find_concrete_method(r, c_target, inst_mname);
                    if (dup_ex >= 0) {
                        return dup_ex;
                    }
                }

                if (r->mono_count >= 4096u) {
                    r_error(r, use_span, "monomorphization limit exceeded");
                    return -1;
                }
                r->mono_count += 1u;

                cloned = mb_clone_item_subst(r->arena, found_m, &subst);
                cloned->impl_type = c_target;
                cloned->name = inst_mname;
                cloned->impl_target_ty = target_ty;

                for (j = 0u; j < cloned->param_count; j += 1u) {
                    if (!resolve_type(r, cloned->params[j].ty, method_mod_id, target_ty)) {
                        return -1;
                    }
                }
                for (j = 0u; j < cloned->using_count; j += 1u) {
                    if (!resolve_type(r, cloned->usings[j].ty, method_mod_id, target_ty)) {
                        return -1;
                    }
                }
                if (cloned->ret_ty == NULL) {
                    cloned->ret_ty = make_prim_ty(r, MB_PRIM_UNIT, cloned->span);
                } else if (!resolve_type(r, cloned->ret_ty, method_mod_id, target_ty)) {
                    return -1;
                }

                memset(&rec, 0, sizeof(rec));
                cloned->is_extern_crate = (get_mod(r, method_mod_id)->crate_root_id != 0);
                rec.item = cloned;
                rec.mod_id = method_mod_id;
                rec.self_ty = target_ty;
                rec.body_resolved = false;
                if (!rvec_push(&r->fns, &rec)) {
                    r_error(r, use_span, "out of memory");
                    return -1;
                }
                return (int32_t)(r->fns.len - 1u);
            }
        }
    }

    return -1;
}

/* -------------------------------------------------------------------------
 * Type resolution (modules, aliases, tuples, generic structs & enums)
 * ------------------------------------------------------------------------- */

static bool eval_const_u64(MbResolver *r, const MbExpr *e, int32_t mod_id, uint64_t *out) {
    if (e == NULL) {
        return false;
    }
    if (e->kind == MB_EXPR_INT) {
        *out = e->int_val;
        return true;
    }
    if (e->kind == MB_EXPR_CHAR) {
        *out = (uint64_t)e->char_val;
        return true;
    }
    if (e->kind == MB_EXPR_IDENT) {
        int32_t ci = find_const_in(r, mod_id, e->name);
        if (ci < 0) {
            MbResolvedPath rp;
            if (resolve_mod_path(r, mod_id, &e->name, 1u, &rp) && !rp.has_tail) {
                ci = find_const_in(r, rp.mod_id, rp.item_name);
            }
        }
        if (ci < 0) { ci = find_const_in(r, 0, e->name); }
        if (ci >= 0) {
            MbSymItem *cs = get_const(r, (size_t)ci);
            if (cs->item->has_resolved_const_int) {
                *out = cs->item->resolved_const_u64;
                return true;
            }
            if (cs->item->const_val != NULL && cs->item->const_val != e) {
                uint64_t cv = 0u;
                if (eval_const_u64(r, cs->item->const_val, cs->mod_id, &cv)) {
                    cs->item->has_resolved_const_int = true;
                    cs->item->resolved_const_u64 = cv;
                    *out = cv;
                    return true;
                }
            }
        }
        return false;
    }
    if (e->kind == MB_EXPR_PATH && e->path_seg_count > 0u) {
        MbResolvedPath rp;
        if (resolve_mod_path(r, mod_id, e->path_segs, e->path_seg_count, &rp)) {
            int32_t ci = -1;
            if (!rp.has_tail) {
                ci = find_const_in(r, rp.mod_id, rp.item_name);
            } else {
                MbStrBuf csb;
                MbStr comb;
                mb_strbuf_init(&csb);
                mb_strbuf_push_str(&csb, rp.item_name);
                mb_strbuf_push_cstr(&csb, "__");
                mb_strbuf_push_str(&csb, rp.tail_name);
                comb = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
                mb_strbuf_free(&csb);
                ci = find_const_in(r, rp.mod_id, comb);
                if (ci < 0) {
                    ci = find_const_in(r, 0, comb);
                }
            }
            if (ci >= 0) {
                MbSymItem *cs = get_const(r, (size_t)ci);
                if (cs->item->has_resolved_const_int) {
                    *out = cs->item->resolved_const_u64;
                    return true;
                }
                if (cs->item->const_val != NULL && cs->item->const_val != e) {
                    uint64_t cv = 0u;
                    if (eval_const_u64(r, cs->item->const_val, cs->mod_id, &cv)) {
                        cs->item->has_resolved_const_int = true;
                        cs->item->resolved_const_u64 = cv;
                        *out = cv;
                        return true;
                    }
                }
            }
        }
        return false;
    }
    if (e->kind == MB_EXPR_CALL && e->arg_count == 0u && e->callee != NULL &&
        e->callee->type_arg_count == 1u &&
        ((e->callee->kind == MB_EXPR_IDENT &&
          (mb_str_eq_cstr(e->callee->name, "size_of") || mb_str_eq_cstr(e->callee->name, "align_of"))) ||
         (e->callee->kind == MB_EXPR_PATH && e->callee->path_seg_count >= 1u &&
          (mb_str_eq_cstr(e->callee->path_segs[e->callee->path_seg_count - 1u], "size_of") ||
           mb_str_eq_cstr(e->callee->path_segs[e->callee->path_seg_count - 1u], "align_of"))))) {
        const MbType *t = e->callee->type_args[0];
        if (t != NULL && t->kind == MB_TY_PRIM) {
            switch (t->prim) {
                case MB_PRIM_UNIT: *out = 0u; return true;
                case MB_PRIM_BOOL:
                case MB_PRIM_U8:
                case MB_PRIM_I8: *out = 1u; return true;
                case MB_PRIM_U16:
                case MB_PRIM_I16: *out = 2u; return true;
                case MB_PRIM_U32:
                case MB_PRIM_I32:
                case MB_PRIM_F32:
                case MB_PRIM_CHAR: *out = 4u; return true;
                case MB_PRIM_U64:
                case MB_PRIM_I64:
                case MB_PRIM_F64:
                case MB_PRIM_USIZE:
                case MB_PRIM_ISIZE: *out = 8u; return true;
                case MB_PRIM_U128:
                case MB_PRIM_I128: *out = 16u; return true;
                default: break;
            }
        } else if (t != NULL && (t->kind == MB_TY_RAW_PTR || t->kind == MB_TY_REF || t->kind == MB_TY_FN_PTR)) {
            *out = 8u;
            return true;
        }
        return false;
    }
    if (e->kind == MB_EXPR_CAST) {
        return eval_const_u64(r, e->lhs, mod_id, out);
    }
    if (e->kind == MB_EXPR_FIELD && e->lhs != NULL) {
        int32_t ci = -1;
        if (e->lhs->kind == MB_EXPR_IDENT) {
            ci = find_const_in(r, mod_id, e->lhs->name);
            if (ci < 0) {
                MbResolvedPath rp;
                if (resolve_mod_path(r, mod_id, &e->lhs->name, 1u, &rp) && !rp.has_tail) {
                    ci = find_const_in(r, rp.mod_id, rp.item_name);
                }
            }
            if (ci < 0) { ci = find_const_in(r, 0, e->lhs->name); }
        } else if (e->lhs->kind == MB_EXPR_PATH && e->lhs->path_seg_count > 0u) {
            MbResolvedPath rp;
            if (resolve_mod_path(r, mod_id, e->lhs->path_segs, e->lhs->path_seg_count, &rp)) {
                if (!rp.has_tail) {
                    ci = find_const_in(r, rp.mod_id, rp.item_name);
                } else {
                    MbStrBuf csb;
                    MbStr comb;
                    mb_strbuf_init(&csb);
                    mb_strbuf_push_str(&csb, rp.item_name);
                    mb_strbuf_push_cstr(&csb, "__");
                    mb_strbuf_push_str(&csb, rp.tail_name);
                    comb = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
                    mb_strbuf_free(&csb);
                    ci = find_const_in(r, rp.mod_id, comb);
                    if (ci < 0) { ci = find_const_in(r, 0, comb); }
                }
            }
        }
        if (ci >= 0) {
            MbSymItem *cs = get_const(r, (size_t)ci);
            const MbExpr *cv = cs->item->const_val;
            if (cv != NULL && cv->kind == MB_EXPR_STRUCT_LIT) {
                size_t fi;
                for (fi = 0u; fi < cv->field_count; fi += 1u) {
                    if (mb_str_eq(cv->fields[fi].name, e->name)) {
                        return eval_const_u64(r, cv->fields[fi].value, cs->mod_id, out);
                    }
                }
            }
        }
    }
    if (e->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->name, "div_ceil") && e->arg_count == 1u) {
        uint64_t l = 0u;
        uint64_t rv = 0u;
        if (eval_const_u64(r, e->lhs, mod_id, &l) && eval_const_u64(r, e->args[0], mod_id, &rv) && rv != 0u) {
            *out = (l / rv) + ((l % rv != 0u) ? 1u : 0u);
            return true;
        }
    }
    if (e->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
        if (e->lhs != NULL && e->lhs->resolved_ty != NULL) {
            if (e->lhs->resolved_ty->kind == MB_TY_ARRAY) {
                *out = e->lhs->resolved_ty->array_len;
                return true;
            }
            if (e->lhs->kind == MB_EXPR_STR) {
                *out = (uint64_t)e->lhs->str_val.len;
                return true;
            }
        }
        /* `CONST_SLICE.len()` where `const CONST_SLICE: &[T] = &[...]` or `"..."` */
        if (e->lhs != NULL && (e->lhs->kind == MB_EXPR_IDENT || e->lhs->kind == MB_EXPR_PATH)) {
            int32_t ci = -1;
            if (e->lhs->kind == MB_EXPR_IDENT) {
                ci = find_const_in(r, mod_id, e->lhs->name);
                if (ci < 0) {
                    MbResolvedPath rp;
                    if (resolve_mod_path(r, mod_id, &e->lhs->name, 1u, &rp) && !rp.has_tail) {
                        ci = find_const_in(r, rp.mod_id, rp.item_name);
                    }
                }
                if (ci < 0) { ci = find_const_in(r, 0, e->lhs->name); }
            } else if (e->lhs->path_seg_count > 0u) {
                MbResolvedPath rp;
                if (resolve_mod_path(r, mod_id, e->lhs->path_segs, e->lhs->path_seg_count, &rp) && !rp.has_tail) {
                    ci = find_const_in(r, rp.mod_id, rp.item_name);
                }
            }
            if (ci >= 0) {
                const MbExpr *cv = get_const(r, (size_t)ci)->item->const_val;
                if (cv != NULL && cv->kind == MB_EXPR_UNARY && cv->un_op == MB_UN_REF && cv->lhs != NULL) {
                    cv = cv->lhs;
                }
                if (cv != NULL && cv->kind == MB_EXPR_ARRAY_LIT) {
                    *out = cv->is_array_repeat ? cv->repeat_count : (uint64_t)cv->elem_count;
                    return true;
                }
                if (cv != NULL && (cv->kind == MB_EXPR_STR || cv->kind == MB_EXPR_BYTE_STR)) {
                    *out = (uint64_t)cv->str_val.len;
                    return true;
                }
            }
        }
    }
    if (e->kind == MB_EXPR_BLOCK && e->tail != NULL) {
        if (e->stmt_count == 0u) {
            return eval_const_u64(r, e->tail, mod_id, out);
        }
        /* `{ let bytes = <expr>.to_le_bytes(); uN::from_le_bytes([bytes[0], ...]) }` */
        if (e->stmt_count == 1u && e->stmts[0]->kind == MB_STMT_LET &&
            e->stmts[0]->init != NULL && e->stmts[0]->init->kind == MB_EXPR_METHOD_CALL &&
            (mb_str_eq_cstr(e->stmts[0]->init->name, "to_le_bytes") ||
             mb_str_eq_cstr(e->stmts[0]->init->name, "to_ne_bytes")) &&
            e->tail->kind == MB_EXPR_CALL &&
            (e->tail->rt_method == MB_RT_INT_FROM_LE_BYTES || e->tail->rt_method == MB_RT_INT_FROM_NE_BYTES)) {
            uint64_t inner_v = 0u;
            if (eval_const_u64(r, e->stmts[0]->init->lhs, mod_id, &inner_v)) {
                if (e->tail->resolved_ty != NULL && e->tail->resolved_ty->kind == MB_TY_PRIM &&
                    e->tail->resolved_ty->prim == MB_PRIM_U32) {
                    inner_v &= UINT64_C(0xFFFFFFFF);
                }
                *out = inner_v;
                return true;
            }
        }
        return false;
    }
    if (e->kind == MB_EXPR_BINARY) {
        uint64_t l = 0u;
        uint64_t rv = 0u;
        if (!eval_const_u64(r, e->lhs, mod_id, &l) || !eval_const_u64(r, e->rhs, mod_id, &rv)) {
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
            case MB_BIN_REM:
                if (rv == 0u) { return false; }
                *out = l % rv;
                return true;
            case MB_BIN_SHL:
                if (rv >= 64u) { return false; }
                *out = l << rv;
                return true;
            case MB_BIN_SHR:
                if (rv >= 64u) { return false; }
                *out = l >> rv;
                return true;
            case MB_BIN_BIT_OR:
                *out = l | rv;
                return true;
            case MB_BIN_BIT_AND:
                *out = l & rv;
                return true;
            case MB_BIN_BIT_XOR:
                *out = l ^ rv;
                return true;
            default:
                break;
        }
    }
    /* Delegate general const expressions (const fn calls, loops, struct/array layout, 128-bit) to const_eval.c */
    {
        MbConstVal cv;
        mb_const_env_clear_err(&r->const_env);
        if (mb_const_eval_expr(&r->const_env, e, &cv) && mb_cval_as_u64(&cv, out)) {
            return true;
        }
    }
    return false;
}

static bool type_has_impl_trait(const MbType *ty) {
    size_t i;
    if (ty == NULL) { return false; }
    if (ty->kind == MB_TY_IMPL_TRAIT) { return true; }
    if (ty->inner != NULL && type_has_impl_trait(ty->inner)) { return true; }
    for (i = 0u; i < ty->type_arg_count; i += 1u) {
        if (type_has_impl_trait(ty->type_args[i])) { return true; }
    }
    return false;
}

static bool resolve_type(MbResolver *r, MbType *ty, int32_t mod_id, MbType *self_ty) {
    size_t i;
    if (ty == NULL) {
        return true;
    }
    switch (ty->kind) {
        case MB_TY_PRIM:
            return true;
        case MB_TY_FN_PTR:
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (!resolve_type(r, ty->type_args[i], mod_id, self_ty)) { return false; }
            }
            if (ty->inner != NULL && !resolve_type(r, ty->inner, mod_id, self_ty)) { return false; }
            return true;
        case MB_TY_IMPL_TRAIT:
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (!resolve_type(r, ty->type_args[i], mod_id, self_ty)) { return false; }
            }
            if (ty->inner != NULL && !resolve_type(r, ty->inner, mod_id, self_ty)) { return false; }
            return true;
        case MB_TY_DYN_TRAIT: {
            MbResolvedPath rp;
            int32_t ti = -1;
            if (ty->dyn_trait_idx >= 0) { return true; }
            if (ty->path_seg_count > 0u &&
                resolve_mod_path(r, mod_id, ty->path_segs, ty->path_seg_count, &rp)) {
                MbStr tname = rp.has_tail ? rp.tail_name : rp.item_name;
                ti = find_trait_in(r, rp.mod_id, tname);
                if (ti < 0) { ti = find_trait_in(r, 0, tname); }
            } else {
                ti = find_trait_in(r, mod_id, ty->name);
                if (ti < 0 && resolve_mod_path(r, mod_id, &ty->name, 1u, &rp)) {
                    MbStr tname = rp.has_tail ? rp.tail_name : rp.item_name;
                    ti = find_trait_in(r, rp.mod_id, tname);
                }
                if (ti < 0) { ti = find_trait_in(r, 0, ty->name); }
            }
            if (ti < 0) {
                size_t k;
                for (k = 0u; k < r->traits.len; k += 1u) {
                    MbSymItem *tsi = get_trait(r, k);
                    if (mb_str_eq(tsi->local_name, ty->name) || mb_str_eq(tsi->c_name, ty->name)) {
                        ti = (int32_t)k;
                        break;
                    }
                }
            }
            if (ti < 0) {
                r_error_sym(r, ty->span, "unknown trait in 'dyn' type", ty->name);
                return false;
            }
            ty->dyn_trait_idx = ensure_dyn_trait(r, ti);
            ty->name = get_dyn_trait(r, (size_t)ty->dyn_trait_idx)->name;
            return ty->dyn_trait_idx >= 0;
        }
        case MB_TY_ASSOC_PROJ: {
            MbType *base = mb_clone_type_subst(r->arena, ty->inner, NULL);
            MbStr tr_name = (ty->path_seg_count > 0u) ? ty->path_segs[ty->path_seg_count - 1u] : mb_str_empty();
            MbType *res;
            if (!resolve_type(r, base, mod_id, self_ty)) {
                return false;
            }
            res = resolve_assoc_type(r, base, tr_name, ty->name, mod_id, ty->span);
            if (res == NULL) {
                return false;
            }
            *ty = *res;
            return true;
        }
        case MB_TY_TYPE_PARAM:
            r_error_sym(r, ty->span, "unresolved type parameter", ty->name);
            return false;
        case MB_TY_CONST_VAL:
            return true;
        case MB_TY_REF:
        case MB_TY_RAW_PTR:
        case MB_TY_SLICE:
            return resolve_type(r, ty->inner, mod_id, self_ty);
        case MB_TY_ARRAY:
            if (!resolve_type(r, ty->inner, mod_id, self_ty)) {
                return false;
            }
            if (ty->array_len_const.len > 0u) {
                int32_t ci = find_const_in(r, mod_id, ty->array_len_const);
                if (ci < 0) {
                    MbResolvedPath rp;
                    if (resolve_mod_path(r, mod_id, &ty->array_len_const, 1u, &rp) && !rp.has_tail) {
                        ci = find_const_in(r, rp.mod_id, rp.item_name);
                    }
                }
                if (ci < 0) { ci = find_const_in(r, r->cur_mod_id, ty->array_len_const); }
                if (ci < 0) { ci = find_const_in(r, get_mod(r, mod_id)->crate_root_id, ty->array_len_const); }
                if (ci < 0) { ci = find_const_in(r, get_mod(r, r->cur_mod_id)->crate_root_id, ty->array_len_const); }
                if (ci < 0) { ci = find_const_in(r, 0, ty->array_len_const); }
                if (ci >= 0 && !get_const(r, (size_t)ci)->item->has_resolved_const_int) {
                    MbSymItem *cs = get_const(r, (size_t)ci);
                    uint64_t cv = 0u;
                    if (eval_const_u64(r, cs->item->const_val, cs->mod_id, &cv)) {
                        cs->item->has_resolved_const_int = true;
                        cs->item->resolved_const_u64 = cv;
                    }
                }
                if (ci < 0 || !get_const(r, (size_t)ci)->item->has_resolved_const_int) {
                    r_error_sym(r, ty->span, "unknown or non-constant array length", ty->array_len_const);
                    return false;
                }
                ty->array_len = get_const(r, (size_t)ci)->item->resolved_const_u64;
                ty->array_len_const = mb_str_empty();
            } else if (ty->array_len_expr != NULL) {
                uint64_t cv = 0u;
                if (!eval_const_u64(r, ty->array_len_expr, mod_id, &cv)) {
                    r_error(r, ty->span, "cannot evaluate constant array length expression");
                    return false;
                }
                ty->array_len = cv;
                ty->array_len_expr = NULL;
            }
            return true;
        case MB_TY_TUPLE: {
            MbStr tname;
            int32_t si;
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (!resolve_type(r, ty->type_args[i], mod_id, self_ty)) {
                    return false;
                }
            }
            si = ensure_tuple_struct(r, ty->type_args, ty->type_arg_count, ty->span, &tname);
            if (si < 0) {
                return false;
            }
            ty->name = tname;
            ty->resolved_sym_idx = si;
            ty->is_enum_ty = false;
            return true;
        }
        case MB_TY_NAMED: {
            MbResolvedPath rp;
            int32_t target_mod = mod_id;
            MbStr item_name = ty->name;

            /* Already resolved to concrete struct/enum/closure/bump */
            if (ty->is_builtin_bump || ty->closure_id >= 0) {
                return true;
            }
            if (ty->resolved_sym_idx >= 0 && ty->type_arg_count == 0u) {
                return true;
            }

            if (mb_str_eq_cstr(ty->name, "Self") && ty->path_seg_count <= 1u) {
                if (self_ty == NULL) {
                    r_error(r, ty->span, "'Self' is only valid inside an 'impl' or 'trait' block");
                    return false;
                }
                *ty = *self_ty;
                return true;
            }

            /* Associated type shorthand `Self::Assoc` or `ConcreteTy::Assoc` */
            if (ty->path_seg_count == 2u) {
                if (mb_str_eq_cstr(ty->path_segs[0], "Self")) {
                    MbType *res;
                    if (self_ty == NULL) {
                        r_error(r, ty->span, "'Self::Assoc' requires an enclosing impl/trait");
                        return false;
                    }
                    res = resolve_assoc_type(r, self_ty, mb_str_empty(), ty->path_segs[1], mod_id, ty->span);
                    if (res == NULL) { return false; }
                    *ty = *res;
                    return true;
                }
                /* If first segment is a known concrete type or primitive (e.g. `T::Owned` or GAT `u32::Ptr<T>`) */
                if (!mb_str_eq_cstr(ty->path_segs[0], "core") &&
                    !mb_str_eq_cstr(ty->path_segs[0], "std") &&
                    !mb_str_eq_cstr(ty->path_segs[0], "crate") &&
                    !mb_str_eq_cstr(ty->path_segs[0], "super") &&
                    !mb_str_eq_cstr(ty->path_segs[0], "self") &&
                    !mb_str_eq_cstr(ty->path_segs[0], "fmt") &&
                    find_child_mod(r, mod_id, ty->path_segs[0]) < 0) {
                    MbType *probe = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbPrimKind ppk = MB_PRIM_NONE;
                    probe->span = ty->span;
                    probe->resolved_sym_idx = -1;
                    probe->closure_id = -1;
                    probe->dyn_trait_idx = -1;
                    if (mb_str_eq_cstr(ty->path_segs[0], "u8")) { ppk = MB_PRIM_U8; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "u16")) { ppk = MB_PRIM_U16; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "u32")) { ppk = MB_PRIM_U32; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "u64")) { ppk = MB_PRIM_U64; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "u128")) { ppk = MB_PRIM_U128; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "usize")) { ppk = MB_PRIM_USIZE; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "i8")) { ppk = MB_PRIM_I8; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "i16")) { ppk = MB_PRIM_I16; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "i32")) { ppk = MB_PRIM_I32; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "i64")) { ppk = MB_PRIM_I64; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "i128")) { ppk = MB_PRIM_I128; }
                    else if (mb_str_eq_cstr(ty->path_segs[0], "isize")) { ppk = MB_PRIM_ISIZE; }
                    if (ppk != MB_PRIM_NONE) {
                        probe->kind = MB_TY_PRIM;
                        probe->prim = ppk;
                    } else {
                        probe->kind = MB_TY_NAMED;
                        probe->name = ty->path_segs[0];
                    }
                    if (ppk != MB_PRIM_NONE ||
                        find_concrete_struct(r, ty->path_segs[0]) >= 0 ||
                        find_concrete_enum(r, ty->path_segs[0]) >= 0 ||
                        find_struct_tmpl_in(r, mod_id, ty->path_segs[0]) >= 0 ||
                        find_struct_tmpl_in(r, 0, ty->path_segs[0]) >= 0) {
                        for (i = 0u; i < ty->type_arg_count; i += 1u) {
                            if (!resolve_type(r, ty->type_args[i], mod_id, self_ty)) {
                                return false;
                            }
                        }
                        if (ppk != MB_PRIM_NONE || resolve_type(r, probe, mod_id, self_ty)) {
                            MbType *res = resolve_assoc_type_gat(r, probe, mb_str_empty(), ty->path_segs[1],
                                                                 ty->type_args, ty->type_arg_count, mod_id, ty->span);
                            if (res != NULL) {
                                *ty = *res;
                                return true;
                            }
                        }
                    }
                }
            }

            /* core::fmt::Result -> Result<(), ()> */
            if (ty->path_seg_count >= 2u &&
                mb_str_eq_cstr(ty->path_segs[ty->path_seg_count - 2u], "fmt") &&
                mb_str_eq_cstr(ty->path_segs[ty->path_seg_count - 1u], "Result") &&
                ty->type_arg_count == 0u) {
                int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, ty->span);
                MbType *args2[2];
                MbStr cname;
                int32_t idx;
                args2[0] = unit_t;
                args2[1] = unit_t;
                idx = instantiate_enum(r, eti, args2, 2u, ty->span, &cname);
                if (idx < 0) { return false; }
                ty->name = cname;
                ty->resolved_sym_idx = idx;
                ty->is_enum_ty = true;
                return true;
            }

            /* core::fmt::Formatter -> MbFmtFormatter */
            if (mb_str_eq_cstr(ty->name, "Formatter")) {
                int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbFmtFormatter"));
                if (cs >= 0) {
                    ty->name = mb_str_from_cstr("MbFmtFormatter");
                    ty->type_args = NULL;
                    ty->type_arg_count = 0u;
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    return true;
                }
            }

            if (mb_str_eq_cstr(ty->name, "MbBumpAlloc") && ty->path_seg_count <= 1u) {
                ty->is_builtin_bump = true;
                ty->resolved_sym_idx = -2;
                ty->is_enum_ty = false;
                return true;
            }

            /* Resolve all generic type arguments first */
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (!resolve_type(r, ty->type_args[i], mod_id, self_ty)) {
                    return false;
                }
            }

            /* Resolve module path + `use` imports */
            if (ty->path_seg_count > 0u) {
                if (resolve_mod_path(r, mod_id, ty->path_segs, ty->path_seg_count, &rp)) {
                    target_mod = rp.mod_id;
                    item_name = rp.has_tail ? rp.tail_name : rp.item_name;
                }
            } else {
                MbStr single[1];
                single[0] = ty->name;
                if (resolve_mod_path(r, mod_id, single, 1u, &rp) && !rp.has_tail) {
                    target_mod = rp.mod_id;
                    item_name = rp.item_name;
                }
            }

            /* Built-in `core::ffi::c_*` C99 FFI types */
            {
                MbPrimKind c_pk = MB_PRIM_NONE;
                if (mb_str_eq_cstr(item_name, "c_char") || mb_str_eq_cstr(item_name, "c_schar")) { c_pk = MB_PRIM_I8; }
                else if (mb_str_eq_cstr(item_name, "c_uchar")) { c_pk = MB_PRIM_U8; }
                else if (mb_str_eq_cstr(item_name, "c_short")) { c_pk = MB_PRIM_I16; }
                else if (mb_str_eq_cstr(item_name, "c_ushort")) { c_pk = MB_PRIM_U16; }
                else if (mb_str_eq_cstr(item_name, "c_int")) { c_pk = MB_PRIM_I32; }
                else if (mb_str_eq_cstr(item_name, "c_uint")) { c_pk = MB_PRIM_U32; }
                else if (mb_str_eq_cstr(item_name, "c_long") || mb_str_eq_cstr(item_name, "c_longlong")) { c_pk = MB_PRIM_I64; }
                else if (mb_str_eq_cstr(item_name, "c_ulong") || mb_str_eq_cstr(item_name, "c_ulonglong")) { c_pk = MB_PRIM_U64; }
                else if (mb_str_eq_cstr(item_name, "c_void")) { c_pk = MB_PRIM_U8; }
                if (c_pk != MB_PRIM_NONE) {
                    ty->kind = MB_TY_PRIM;
                    ty->prim = c_pk;
                    return true;
                }
            }
            if (mb_str_eq_cstr(item_name, "CStr")) {
                int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbCStr"));
                if (cs >= 0) {
                    ty->name = mb_str_from_cstr("MbCStr");
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    ty->is_dst_struct = true;
                    return true;
                }
            }

            /* Built-in `core` C99 runtime struct names (backed by core_prelude.h + mblaze_core.h) */
            if (mb_str_eq_cstr(item_name, "Simd") && ty->type_arg_count == 2u &&
                ty->type_args[1]->kind == MB_TY_CONST_VAL) {
                MbStr sname;
                int32_t ssi = ensure_simd_struct(r, ty->type_args[0], ty->type_args[1]->array_len, ty->span, &sname);
                if (ssi < 0) { return false; }
                ty->kind = MB_TY_NAMED;
                ty->name = sname;
                ty->is_enum_ty = false;
                ty->resolved_sym_idx = ssi;
                ty->type_args = NULL;
                ty->type_arg_count = 0u;
                return true;
            }
            if (find_struct_tmpl_in(r, target_mod, item_name) < 0 &&
                find_enum_tmpl_in(r, target_mod, item_name) < 0 &&
                find_alias_in(r, target_mod, item_name) < 0 &&
                (mb_str_eq_cstr(item_name, "Layout") || mb_str_eq_cstr(item_name, "Duration") ||
                mb_str_eq_cstr(item_name, "Ordering") || mb_str_eq_cstr(item_name, "Location") ||
                mb_str_eq_cstr(item_name, "Global") || mb_str_eq_cstr(item_name, "Infallible") ||
                mb_str_eq_cstr(item_name, "RangeFull") || mb_str_eq_cstr(item_name, "TryFromIntError") ||
                mb_str_eq_cstr(item_name, "TypeId") || mb_str_eq_cstr(item_name, "Utf8Error") ||
                mb_str_eq_cstr(item_name, "String") || mb_str_eq_cstr(item_name, "Utf8Chunks") ||
                mb_str_eq_cstr(item_name, "AtomicU8") || mb_str_eq_cstr(item_name, "AtomicU16") ||
                mb_str_eq_cstr(item_name, "AtomicU32") || mb_str_eq_cstr(item_name, "AtomicU64") ||
                mb_str_eq_cstr(item_name, "AtomicI32") || mb_str_eq_cstr(item_name, "AtomicI64") ||
                mb_str_eq_cstr(item_name, "AtomicUsize") || mb_str_eq_cstr(item_name, "AtomicIsize") ||
                mb_str_eq_cstr(item_name, "AtomicBool") ||
                mb_str_eq_cstr(item_name, "AtomicPtr") || mb_str_eq_cstr(item_name, "Chars"))) {
                MbStrBuf sb;
                MbStr mbname;
                int32_t cs;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "Mb");
                mb_strbuf_push_str(&sb, item_name);
                mbname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                cs = find_concrete_struct(r, mbname);
                if (cs >= 0) {
                    ty->name = mbname;
                    ty->type_args = NULL;
                    ty->type_arg_count = 0u;
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    return true;
                }
            }
            if (mb_str_eq_cstr(item_name, "Arguments") ||
                (mb_str_eq_cstr(item_name, "Error") && ty->path_seg_count >= 2u &&
                 mb_str_eq_cstr(ty->path_segs[ty->path_seg_count - 2u], "fmt"))) {
                MbStr mbname = mb_str_eq_cstr(item_name, "Arguments")
                                   ? mb_str_from_cstr("MbFmtArguments")
                                   : mb_str_from_cstr("MbFmtError");
                int32_t cs = find_concrete_struct(r, mbname);
                if (cs >= 0) {
                    ty->name = mbname;
                    ty->type_args = NULL;
                    ty->type_arg_count = 0u;
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    return true;
                }
            }

            /* 1. Type alias lookup */
            {
                int32_t ai = find_alias_in(r, target_mod, item_name);
                if (ai < 0 && ty->path_seg_count <= 1u) { ai = find_alias_in(r, 0, item_name); }
                if (ai >= 0) {
                    MbSymItem *asi = get_alias(r, (size_t)ai);
                    MbItem *al = asi->item;
                    MbType *expanded;
                    MbType **targs = ty->type_args;
                    size_t targ_count = ty->type_arg_count;
                    if (targ_count < al->generic_count) {
                        bool all_def = true;
                        MbType **filled = (MbType **)mb_arena_alloc_array(r->arena, al->generic_count, sizeof(MbType *), 8u);
                        for (i = 0u; i < targ_count; i += 1u) { filled[i] = targs[i]; }
                        for (i = targ_count; i < al->generic_count; i += 1u) {
                            if (!al->generics[i].is_const && al->generics[i].default_ty != NULL) {
                                MbType *dt = mb_clone_type_subst(r->arena, al->generics[i].default_ty, NULL);
                                if (!resolve_type(r, dt, asi->mod_id, self_ty)) { return false; }
                                filled[i] = dt;
                            } else if (al->generics[i].is_const && al->generics[i].default_const_expr != NULL) {
                                uint64_t cv = 0u;
                                MbType *ct = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                                if (!eval_const_u64(r, al->generics[i].default_const_expr, asi->mod_id, &cv)) {
                                    all_def = false;
                                    break;
                                }
                                ct->kind = MB_TY_CONST_VAL;
                                ct->array_len = cv;
                                ct->span = ty->span;
                                ct->resolved_sym_idx = -1;
                                ct->closure_id = -1;
                                ct->dyn_trait_idx = -1;
                                filled[i] = ct;
                            } else {
                                all_def = false;
                                break;
                            }
                        }
                        if (all_def) {
                            targs = filled;
                            targ_count = al->generic_count;
                        }
                    }
                    if (targ_count != al->generic_count) {
                        r_error_sym(r, ty->span, "wrong number of type arguments for type alias", item_name);
                        return false;
                    }
                    if (al->generic_count > 0u) {
                        MbStr *pnames = (MbStr *)mb_arena_alloc_array(r->arena, al->generic_count, sizeof(MbStr), 8u);
                        MbSubst subst;
                        for (i = 0u; i < al->generic_count; i += 1u) {
                            pnames[i] = al->generics[i].name;
                        }
                        subst.names = pnames;
                        subst.tys = targs;
                        subst.count = al->generic_count;
                        expanded = mb_clone_type_subst(r->arena, al->alias_ty, &subst);
                    } else {
                        expanded = mb_clone_type_subst(r->arena, al->alias_ty, NULL);
                    }
                    if (!resolve_type(r, expanded, asi->mod_id, self_ty)) {
                        return false;
                    }
                    *ty = *expanded;
                    return true;
                }
            }

            /* 2. Already concrete struct/enum in target module (e.g. monomorphized name after clone_subst).
             * Check module-prefixed name first and defer bare lookup until after module templates so
             * a root crate's `struct Hasher` never shadows an extern crate's `blaze_blake3__Hasher`. */
            if (ty->type_arg_count == 0u) {
                MbStr pref_name = make_prefixed_name(r->arena, get_mod(r, target_mod)->prefix, item_name);
                int32_t cs = find_concrete_struct(r, pref_name);
                if (cs < 0 && find_struct_tmpl_in(r, target_mod, item_name) < 0 &&
                    find_enum_tmpl_in(r, target_mod, item_name) < 0) {
                    cs = find_concrete_struct(r, item_name);
                    if (cs >= 0) { pref_name = item_name; }
                }
                if (cs >= 0) {
                    ty->name = pref_name;
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    ty->is_dst_struct = get_struct(r, (size_t)cs)->is_dst_struct;
                    return true;
                }
                {
                    MbStr epref = make_prefixed_name(r->arena, get_mod(r, target_mod)->prefix, item_name);
                    int32_t ce = find_concrete_enum(r, epref);
                    if (ce < 0 && find_struct_tmpl_in(r, target_mod, item_name) < 0 &&
                        find_enum_tmpl_in(r, target_mod, item_name) < 0) {
                        ce = find_concrete_enum(r, item_name);
                        if (ce >= 0) { epref = item_name; }
                    }
                    if (ce >= 0) {
                        ty->name = epref;
                        ty->resolved_sym_idx = ce;
                        ty->is_enum_ty = true;
                        return true;
                    }
                }
            }

            /* Defer generic types whose arguments contain opaque `impl Trait` (e.g. `Option<impl Iterator>`) */
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                if (type_has_impl_trait(ty->type_args[i])) {
                    return true;
                }
            }

            /* 3. Struct template lookup & demand instantiation */
            {
                int32_t sti = find_struct_tmpl_in(r, target_mod, item_name);
                if (sti < 0 && ty->path_seg_count <= 1u) { sti = find_struct_tmpl_in(r, 0, item_name); }
                if (sti >= 0) {
                    MbStr cname;
                    int32_t idx = instantiate_struct(r, sti, ty->type_args, ty->type_arg_count, ty->span, &cname);
                    if (idx < 0) {
                        return false;
                    }
                    ty->name = cname;
                    ty->type_args = NULL;
                    ty->type_arg_count = 0u;
                    ty->resolved_sym_idx = idx;
                    ty->is_enum_ty = false;
                    ty->is_dst_struct = get_struct(r, (size_t)idx)->is_dst_struct;
                    return true;
                }
            }

            /* 4. Enum template lookup & demand instantiation (including prelude Option/Result) */
            {
                int32_t eti = find_enum_tmpl_in(r, target_mod, item_name);
                if (eti < 0 && ty->path_seg_count <= 1u) { eti = find_enum_tmpl_in(r, 0, item_name); }
                if (eti >= 0) {
                    MbStr cname;
                    int32_t idx = instantiate_enum(r, eti, ty->type_args, ty->type_arg_count, ty->span, &cname);
                    if (idx < 0) {
                        return false;
                    }
                    ty->name = cname;
                    ty->type_args = NULL;
                    ty->type_arg_count = 0u;
                    ty->resolved_sym_idx = idx;
                    ty->is_enum_ty = true;
                    return true;
                }
            }

            /* 5. Named const used as a const generic argument (e.g. `Table<MAX_HUFF_TABLE_SIZE>`) */
            if (ty->type_arg_count == 0u) {
                int32_t ci = find_const_in(r, target_mod, item_name);
                if (ci < 0) { ci = find_const_in(r, mod_id, item_name); }
                if (ci < 0) { ci = find_const_in(r, r->cur_mod_id, item_name); }
                if (ci < 0) { ci = find_const_in(r, 0, item_name); }
                if (ci >= 0) {
                    MbSymItem *csi = get_const(r, (size_t)ci);
                    uint64_t cv = 0u;
                    if (eval_const_u64(r, csi->item->const_val, csi->mod_id, &cv)) {
                        ty->kind = MB_TY_CONST_VAL;
                        ty->array_len = cv;
                        ty->const_is_bool = (csi->item->const_ty != NULL &&
                                             csi->item->const_ty->kind == MB_TY_PRIM &&
                                             csi->item->const_ty->prim == MB_PRIM_BOOL);
                        ty->resolved_sym_idx = -1;
                        return true;
                    }
                }
            }

            /* 5b. std::path::PathBuf / std::ffi::OsString fallback when not shadowed by a crate struct */
            if (ty->type_arg_count == 0u &&
                (mb_str_eq_cstr(item_name, "PathBuf") || mb_str_eq_cstr(item_name, "OsString"))) {
                int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbString"));
                if (cs >= 0) {
                    ty->name = mb_str_from_cstr("MbString");
                    ty->resolved_sym_idx = cs;
                    ty->is_enum_ty = false;
                    return true;
                }
            }
            if (ty->type_arg_count == 0u &&
                (mb_str_eq_cstr(item_name, "Path") || mb_str_eq_cstr(item_name, "OsStr"))) {
                ty->kind = MB_TY_PRIM;
                ty->prim = MB_PRIM_STR;
                ty->resolved_sym_idx = -1;
                return true;
            }

            r_error_sym(r, ty->span, "unknown type", item_name);
            return false;
        }
    }
    return false;
}

/* -------------------------------------------------------------------------
 * `using` capability resolution
 * ------------------------------------------------------------------------- */

static bool resolve_using_for_call(MbResolver *r, MbExpr *call_expr, const MbItem *callee) {
    size_t i;
    const MbLocal *locals_arr = (const MbLocal *)r->locals.data;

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

        for (j = r->locals.len; j > 0u; ) {
            const MbLocal *loc;
            j -= 1u;
            loc = &locals_arr[j];
            if (loc->is_using && mb_str_eq(loc->name, req->name) && mb_type_compat(req->ty, loc->ty)) {
                matched = loc;
                take_addr = false;
                break;
            }
        }
        if (matched == NULL) {
            for (j = r->locals.len; j > 0u; ) {
                const MbLocal *loc;
                j -= 1u;
                loc = &locals_arr[j];
                if (loc->is_using && mb_type_compat(req->ty, loc->ty)) {
                    matched = loc;
                    take_addr = false;
                    break;
                }
            }
        }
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
        if (matched == NULL) {
            for (j = r->locals.len; j > 0u; ) {
                const MbLocal *loc;
                j -= 1u;
                loc = &locals_arr[j];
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

/* -------------------------------------------------------------------------
 * Closure capture collection & call-function synthesis
 * ------------------------------------------------------------------------- */

static bool name_in_list(const MbStr *names, size_t count, MbStr target) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (mb_str_eq(names[i], target)) {
            return true;
        }
    }
    return false;
}

static void collect_captures_expr(
    const MbResolver *r,
    const MbExpr *e,
    const MbStr *bound,
    size_t bound_count,
    MbRVec *caps
);

static void collect_captures_pat_names(const MbPat *p, MbRVec *extra_bound) {
    size_t i;
    if (p == NULL) {
        return;
    }
    if (p->kind == MB_PAT_IDENT) {
        (void)rvec_push(extra_bound, &p->name);
    } else if (p->kind == MB_PAT_BIND_AT) {
        (void)rvec_push(extra_bound, &p->name);
        collect_captures_pat_names(p->inner, extra_bound);
    } else if (p->kind == MB_PAT_REF) {
        collect_captures_pat_names(p->inner, extra_bound);
    } else if (p->kind == MB_PAT_TUPLE || p->kind == MB_PAT_ARRAY || p->kind == MB_PAT_OR) {
        for (i = 0u; i < p->sub_pat_count; i += 1u) {
            collect_captures_pat_names(p->sub_pats[i], extra_bound);
        }
    } else if (p->kind == MB_PAT_VARIANT || p->kind == MB_PAT_STRUCT) {
        for (i = 0u; i < p->sub_pat_count; i += 1u) {
            collect_captures_pat_names(p->sub_pats[i], extra_bound);
        }
        for (i = 0u; i < p->field_pat_count; i += 1u) {
            if (p->field_pats[i].pat != NULL) {
                collect_captures_pat_names(p->field_pats[i].pat, extra_bound);
            } else {
                (void)rvec_push(extra_bound, &p->field_pats[i].bind_name);
            }
        }
    }
}

static void collect_captures_expr(
    const MbResolver *r,
    const MbExpr *e,
    const MbStr *bound,
    size_t bound_count,
    MbRVec *caps
) {
    size_t i;
    if (e == NULL) {
        return;
    }
    switch (e->kind) {
        case MB_EXPR_IDENT:
            if (!name_in_list(bound, bound_count, e->name)) {
                const MbLocal *loc = find_local(r, e->name);
                if (loc != NULL) {
                    const MbStr *existing = (const MbStr *)caps->data;
                    if (!name_in_list(existing, caps->len, e->name)) {
                        (void)rvec_push(caps, &e->name);
                    }
                }
            }
            return;
        case MB_EXPR_BLOCK: {
            MbRVec inner_bound;
            rvec_init(&inner_bound, sizeof(MbStr));
            for (i = 0u; i < bound_count; i += 1u) {
                (void)rvec_push(&inner_bound, &bound[i]);
            }
            for (i = 0u; i < e->stmt_count; i += 1u) {
                const MbStmt *st = e->stmts[i];
                if (st->kind == MB_STMT_LET) {
                    collect_captures_expr(r, st->init, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                    if (st->pat != NULL) {
                        collect_captures_pat_names(st->pat, &inner_bound);
                    } else {
                        (void)rvec_push(&inner_bound, &st->name);
                    }
                } else {
                    collect_captures_expr(r, st->expr, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                }
            }
            collect_captures_expr(r, e->tail, (const MbStr *)inner_bound.data, inner_bound.len, caps);
            rvec_free(&inner_bound);
            return;
        }
        case MB_EXPR_CLOSURE: {
            MbRVec inner_bound;
            rvec_init(&inner_bound, sizeof(MbStr));
            for (i = 0u; i < bound_count; i += 1u) {
                (void)rvec_push(&inner_bound, &bound[i]);
            }
            for (i = 0u; i < e->closure_param_count; i += 1u) {
                (void)rvec_push(&inner_bound, &e->closure_params[i].name);
            }
            collect_captures_expr(r, e->lhs, (const MbStr *)inner_bound.data, inner_bound.len, caps);
            rvec_free(&inner_bound);
            return;
        }
        case MB_EXPR_FOR: {
            MbRVec inner_bound;
            collect_captures_expr(r, e->cond, bound, bound_count, caps);
            rvec_init(&inner_bound, sizeof(MbStr));
            for (i = 0u; i < bound_count; i += 1u) {
                (void)rvec_push(&inner_bound, &bound[i]);
            }
            collect_captures_pat_names(e->for_pat, &inner_bound);
            collect_captures_expr(r, e->then_branch, (const MbStr *)inner_bound.data, inner_bound.len, caps);
            rvec_free(&inner_bound);
            return;
        }
        case MB_EXPR_IF:
        case MB_EXPR_WHILE:
            if (e->let_pat != NULL) {
                MbRVec inner_bound;
                collect_captures_expr(r, e->let_scrut, bound, bound_count, caps);
                rvec_init(&inner_bound, sizeof(MbStr));
                for (i = 0u; i < bound_count; i += 1u) {
                    (void)rvec_push(&inner_bound, &bound[i]);
                }
                collect_captures_pat_names(e->let_pat, &inner_bound);
                collect_captures_expr(r, e->let_guard, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                collect_captures_expr(r, e->then_branch, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                rvec_free(&inner_bound);
                collect_captures_expr(r, e->else_branch, bound, bound_count, caps);
                return;
            }
            collect_captures_expr(r, e->cond, bound, bound_count, caps);
            collect_captures_expr(r, e->then_branch, bound, bound_count, caps);
            collect_captures_expr(r, e->else_branch, bound, bound_count, caps);
            return;
        case MB_EXPR_MATCH:
            collect_captures_expr(r, e->cond, bound, bound_count, caps);
            for (i = 0u; i < e->arm_count; i += 1u) {
                MbRVec inner_bound;
                size_t k;
                rvec_init(&inner_bound, sizeof(MbStr));
                for (k = 0u; k < bound_count; k += 1u) {
                    (void)rvec_push(&inner_bound, &bound[k]);
                }
                collect_captures_pat_names(e->arms[i].pat, &inner_bound);
                collect_captures_expr(r, e->arms[i].guard, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                collect_captures_expr(r, e->arms[i].body, (const MbStr *)inner_bound.data, inner_bound.len, caps);
                rvec_free(&inner_bound);
            }
            return;
        default:
            collect_captures_expr(r, e->lhs, bound, bound_count, caps);
            collect_captures_expr(r, e->rhs, bound, bound_count, caps);
            collect_captures_expr(r, e->callee, bound, bound_count, caps);
            collect_captures_expr(r, e->cond, bound, bound_count, caps);
            collect_captures_expr(r, e->then_branch, bound, bound_count, caps);
            collect_captures_expr(r, e->else_branch, bound, bound_count, caps);
            for (i = 0u; i < e->arg_count; i += 1u) {
                collect_captures_expr(r, e->args[i], bound, bound_count, caps);
            }
            for (i = 0u; i < e->field_count; i += 1u) {
                collect_captures_expr(r, e->fields[i].value, bound, bound_count, caps);
            }
            for (i = 0u; i < e->elem_count; i += 1u) {
                collect_captures_expr(r, e->elems[i], bound, bound_count, caps);
            }
            return;
    }
}

static bool expr_root_is_ident(const MbExpr *e, MbStr name) {
    while (e != NULL) {
        if (e->kind == MB_EXPR_IDENT) { return mb_str_eq(e->name, name); }
        if (e->kind == MB_EXPR_FIELD || e->kind == MB_EXPR_INDEX) { e = e->lhs; continue; }
        return false;
    }
    return false;
}

static bool expr_mutates_ident(const MbExpr *e, MbStr name) {
    size_t i;
    if (e == NULL) { return false; }
    if (e->kind == MB_EXPR_BINARY && e->bin_op >= MB_BIN_ASSIGN &&
        expr_root_is_ident(e->lhs, name)) {
        return true;
    }
    if (e->kind == MB_EXPR_UNARY && e->un_op == MB_UN_REF_MUT && expr_root_is_ident(e->lhs, name)) {
        return true;
    }
    if (expr_mutates_ident(e->lhs, name) || expr_mutates_ident(e->rhs, name) ||
        expr_mutates_ident(e->cond, name) || expr_mutates_ident(e->then_branch, name) ||
        expr_mutates_ident(e->else_branch, name) || expr_mutates_ident(e->tail, name) ||
        expr_mutates_ident(e->callee, name) || expr_mutates_ident(e->struct_base, name)) {
        return true;
    }
    for (i = 0u; i < e->arg_count; i += 1u) {
        if (expr_mutates_ident(e->args[i], name)) { return true; }
    }
    for (i = 0u; i < e->elem_count; i += 1u) {
        if (expr_mutates_ident(e->elems[i], name)) { return true; }
    }
    for (i = 0u; i < e->field_count; i += 1u) {
        if (expr_mutates_ident(e->fields[i].value, name)) { return true; }
    }
    for (i = 0u; i < e->arm_count; i += 1u) {
        if (expr_mutates_ident(e->arms[i].guard, name) ||
            expr_mutates_ident(e->arms[i].body, name)) { return true; }
    }
    for (i = 0u; i < e->stmt_count; i += 1u) {
        const MbStmt *s = e->stmts[i];
        if (s != NULL && (expr_mutates_ident(s->init, name) ||
                          expr_mutates_ident(s->expr, name) ||
                          expr_mutates_ident(s->else_branch, name))) {
            return true;
        }
    }
    return false;
}

static MbType *infer_closure_param_from_body(MbResolver *r, const MbExpr *e, MbStr pname) {
    size_t i;
    if (e == NULL) { return NULL; }
    if (e->kind == MB_EXPR_STRUCT_LIT) {
        MbStr sname = (e->path_seg_count > 0u) ? e->path_segs[e->path_seg_count - 1u] : e->name;
        int32_t conc_si = -1;
        if (mb_str_eq_cstr(sname, "Self") && r->cur_self_ty != NULL &&
            r->cur_self_ty->kind == MB_TY_NAMED && !r->cur_self_ty->is_enum_ty &&
            r->cur_self_ty->resolved_sym_idx >= 0) {
            conc_si = r->cur_self_ty->resolved_sym_idx;
        } else {
            conc_si = find_concrete_struct(r, sname);
        }
        if (conc_si >= 0) {
            const MbItem *st = get_struct(r, (size_t)conc_si);
            for (i = 0u; i < e->field_count; i += 1u) {
                if (e->fields[i].value != NULL && e->fields[i].value->kind == MB_EXPR_IDENT &&
                    mb_str_eq(e->fields[i].value->name, pname)) {
                    int32_t fi = find_struct_field(st, e->fields[i].name);
                    if (fi >= 0 && st->fields[fi].ty != NULL) {
                        return st->fields[fi].ty;
                    }
                }
            }
        }
        {
            int32_t sti = find_struct_tmpl_in(r, r->cur_mod_id, sname);
            if (sti < 0) { sti = find_struct_tmpl_in(r, 0, sname); }
            if (sti >= 0) {
                MbSymItem *ssi = get_struct_tmpl(r, (size_t)sti);
                const MbItem *st = ssi->item;
                for (i = 0u; i < e->field_count; i += 1u) {
                    if (e->fields[i].value != NULL && e->fields[i].value->kind == MB_EXPR_IDENT &&
                        mb_str_eq(e->fields[i].value->name, pname)) {
                        int32_t fi = find_struct_field(st, e->fields[i].name);
                        if (fi >= 0 && st->fields[fi].ty != NULL) {
                            MbType *ft = mb_clone_type_subst(r->arena, st->fields[fi].ty, NULL);
                            if (resolve_type(r, ft, ssi->mod_id, NULL)) { return ft; }
                        }
                    }
                }
            }
        }
    }
    if (e->kind == MB_EXPR_RETURN) {
        return infer_closure_param_from_body(r, e->lhs, pname);
    }
    if (e->kind == MB_EXPR_BLOCK) {
        for (i = 0u; i < e->stmt_count; i += 1u) {
            if (e->stmts[i]->kind == MB_STMT_EXPR) {
                MbType *t = infer_closure_param_from_body(r, e->stmts[i]->expr, pname);
                if (t != NULL) { return t; }
            }
        }
        if (e->tail != NULL) {
            MbType *t = infer_closure_param_from_body(r, e->tail, pname);
            if (t != NULL) { return t; }
        }
        return NULL;
    }
    if (e->kind == MB_EXPR_CALL || e->kind == MB_EXPR_METHOD_CALL) {
        for (i = 0u; i < e->arg_count; i += 1u) {
            MbType *t = infer_closure_param_from_body(r, e->args[i], pname);
            if (t != NULL) { return t; }
        }
    }
    if (e->kind == MB_EXPR_MATCH) {
        for (i = 0u; i < e->arm_count; i += 1u) {
            MbType *t = infer_closure_param_from_body(r, e->arms[i].body, pname);
            if (t != NULL) { return t; }
        }
    }
    if (e->kind == MB_EXPR_IF) {
        MbType *t = infer_closure_param_from_body(r, e->then_branch, pname);
        if (t != NULL) { return t; }
        return infer_closure_param_from_body(r, e->else_branch, pname);
    }
    return NULL;
}

static bool synthesize_closure_fn_ret(MbResolver *r, int32_t closure_id, MbType *const *arg_tys,
                                      size_t arg_count, MbType *ret_hint) {
    MbClosureRec *cl = get_closure(r, (size_t)closure_id);
    MbExpr *ce = cl->expr;
    MbItem *st = get_struct(r, (size_t)cl->struct_idx);
    MbItem *fn;
    MbExpr *wrap_blk;
    MbFnRec rec;
    size_t i;

    if (cl->synthesized) {
        return true;
    }
    if (arg_count != ce->closure_param_count) {
        r_error(r, ce->span, "closure called with wrong number of arguments");
        return false;
    }

    fn = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    fn->kind = MB_ITEM_FN;
    fn->span = ce->span;
    fn->impl_type = st->name;
    fn->name = mb_str_from_cstr("call");
    fn->self_kind = MB_SELF_REF_MUT;
    fn->is_closure_fn = true;
    fn->closure_id = closure_id;
    fn->param_count = ce->closure_param_count;
    fn->params = (MbParam *)mb_arena_alloc_array(r->arena, fn->param_count, sizeof(MbParam), 8u);
    for (i = 0u; i < fn->param_count; i += 1u) {
        fn->params[i] = ce->closure_params[i];
        if (fn->params[i].ty == NULL) {
            fn->params[i].ty = arg_tys[i];
        } else if (!resolve_type(r, fn->params[i].ty, cl->mod_id, NULL)) {
            return false;
        }
    }
    if (ce->closure_ret_ty != NULL) {
        fn->ret_ty = mb_clone_type_subst(r->arena, ce->closure_ret_ty, NULL);
        if (!resolve_type(r, fn->ret_ty, cl->mod_id, NULL)) {
            return false;
        }
    } else if (ret_hint != NULL) {
        fn->ret_ty = ret_hint;
    }

    /* Wrapper block holds cloned closure body; captures bind directly to `self->cap` in resolve_fn_body */
    wrap_blk = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
    wrap_blk->kind = MB_EXPR_BLOCK;
    wrap_blk->span = ce->span;
    wrap_blk->resolved_fn_idx = -1;
    wrap_blk->resolved_struct_idx = -1;
    wrap_blk->resolved_enum_idx = -1;
    wrap_blk->resolved_variant_idx = -1;
    wrap_blk->resolved_closure_id = -1;
    wrap_blk->resolved_closure_call_id = -1;
    wrap_blk->resolved_try_ret_enum_idx = -1;
    wrap_blk->stmt_count = 0u;
    wrap_blk->stmts = NULL;
    wrap_blk->tail = mb_clone_expr_subst(r->arena, ce->lhs, NULL);
    fn->body = wrap_blk;

    memset(&rec, 0, sizeof(rec));
    rec.item = fn;
    rec.mod_id = cl->mod_id;
    rec.self_ty = make_named_ty(r, st->name, cl->struct_idx, false, false, ce->span);
    rec.self_ty->closure_id = closure_id;
    rec.outer_self_ty = cl->outer_self_ty;
    rec.body_resolved = false;
    if (!rvec_push(&r->fns, &rec)) {
        r_error(r, ce->span, "out of memory");
        return false;
    }

    cl->fn_idx = (int32_t)(r->fns.len - 1u);
    cl->synthesized = true;

    /* Immediately resolve closure body (preserving caller's local/fn state!) so return type is known */
    {
        MbRVec saved_locals = r->locals;
        uint32_t saved_depth = r->scope_depth;
        uint32_t saved_loop = r->loop_depth;
        int32_t saved_mod = r->cur_mod_id;
        MbItem *saved_fn = r->cur_fn;
        MbType *saved_self = r->cur_self_ty;
        bool ok;

        rvec_init(&r->locals, sizeof(MbLocal));
        ok = resolve_fn_body(r, (size_t)cl->fn_idx);
        rvec_free(&r->locals);

        r->locals = saved_locals;
        r->scope_depth = saved_depth;
        r->loop_depth = saved_loop;
        r->cur_mod_id = saved_mod;
        r->cur_fn = saved_fn;
        r->cur_self_ty = saved_self;
        return ok;
    }
}

static bool synthesize_closure_fn(MbResolver *r, int32_t closure_id, MbType *const *arg_tys, size_t arg_count) {
    return synthesize_closure_fn_ret(r, closure_id, arg_tys, arg_count, NULL);
}

/* -------------------------------------------------------------------------
 * Lvalue mutability, print!, match, patterns, expressions
 * ------------------------------------------------------------------------- */

static bool is_lvalue_mutable(MbResolver *r, const MbExpr *e) {
    if (e == NULL) {
        return false;
    }
    switch (e->kind) {
        case MB_EXPR_IDENT: {
            const MbLocal *loc = find_local(r, e->name);
            if (loc != NULL) {
                return loc->is_mut;
            }
            {
                int32_t si = find_static_in(r, r->cur_mod_id, e->name);
                if (si < 0) { si = find_static_in(r, 0, e->name); }
                if (si >= 0) {
                    return get_static(r, (size_t)si)->item->is_mut;
                }
            }
            return false;
        }
        case MB_EXPR_FIELD:
        case MB_EXPR_TUPLE_INDEX:
            if (e->lhs->resolved_ty != NULL && e->lhs->resolved_ty->kind == MB_TY_REF) {
                return e->lhs->resolved_ty->is_mut;
            }
            return is_lvalue_mutable(r, e->lhs);
        case MB_EXPR_INDEX:
            if (e->lhs->resolved_ty != NULL &&
                (e->lhs->resolved_ty->kind == MB_TY_SLICE || e->lhs->resolved_ty->kind == MB_TY_REF)) {
                return e->lhs->resolved_ty->is_mut;
            }
            return is_lvalue_mutable(r, e->lhs);
        case MB_EXPR_UNARY:
            if (e->un_op == MB_UN_DEREF && e->lhs->resolved_ty != NULL &&
                (e->lhs->resolved_ty->kind == MB_TY_REF || e->lhs->resolved_ty->kind == MB_TY_RAW_PTR ||
                 e->lhs->resolved_ty->kind == MB_TY_SLICE)) {
                return e->lhs->resolved_ty->is_mut;
            }
            return false;
        case MB_EXPR_CALL:
        case MB_EXPR_METHOD_CALL:
        case MB_EXPR_STRUCT_LIT:
        case MB_EXPR_ARRAY_LIT:
        case MB_EXPR_TUPLE:
        case MB_EXPR_BLOCK:
        case MB_EXPR_IF:
        case MB_EXPR_MATCH:
        case MB_EXPR_CAST:
        case MB_EXPR_BINARY:
        case MB_EXPR_INT:
        case MB_EXPR_BOOL:
        case MB_EXPR_CHAR:
        case MB_EXPR_STR:
            return true;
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
            if (i + 1u < n && s[i + 1u] == '{') { i += 2u; continue; }
            if (i + 1u < n && s[i + 1u] == '}') { placeholders += 1u; i += 2u; continue; }
            r_error(r, e->span, "invalid '{' in print!/println! format string (use '{}' or '{{')");
            return false;
        }
        if (s[i] == '}') {
            if (i + 1u < n && s[i + 1u] == '}') { i += 2u; continue; }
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

static bool resolve_pat_rec(
    MbResolver *r,
    MbPat *pat,
    MbType *ty,
    bool do_push,
    bool *out_irrefutable
) {
    size_t i;
    if (out_irrefutable != NULL) {
        *out_irrefutable = false;
    }
    if (pat == NULL || ty == NULL) {
        return false;
    }
    pat->resolved_pat_ty = ty;

    /* Unqualified unit enum variant in pattern (e.g. `None`, `Absent`) */
    if (pat->kind == MB_PAT_IDENT && !pat->is_mut && !pat->is_ref) {
        MbType *deref_ty = (ty->kind == MB_TY_REF) ? ty->inner : ty;
        if (deref_ty != NULL && deref_ty->kind == MB_TY_NAMED &&
            mb_str_eq_cstr(deref_ty->name, "MbOrdering") &&
            (mb_str_eq_cstr(pat->name, "Less") || mb_str_eq_cstr(pat->name, "Equal") ||
             mb_str_eq_cstr(pat->name, "Greater"))) {
            MbStr *segs = (MbStr *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbStr), 8u);
            segs[0] = pat->name;
            pat->kind = MB_PAT_VARIANT;
            pat->path_segs = segs;
            pat->path_seg_count = 1u;
            pat->var_kind = MB_VAR_UNIT;
        } else if (deref_ty != NULL && deref_ty->kind == MB_TY_NAMED && deref_ty->is_enum_ty && deref_ty->resolved_sym_idx >= 0) {
            const MbItem *en = get_enum(r, (size_t)deref_ty->resolved_sym_idx);
            int32_t vi = find_enum_variant(en, pat->name);
            if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                MbStr *segs = (MbStr *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbStr), 8u);
                segs[0] = pat->name;
                pat->kind = MB_PAT_VARIANT;
                pat->path_segs = segs;
                pat->path_seg_count = 1u;
                pat->var_kind = MB_VAR_UNIT;
            }
        }
    }

    switch (pat->kind) {
        case MB_PAT_WILDCARD:
            if (out_irrefutable != NULL) { *out_irrefutable = true; }
            return true;

        case MB_PAT_IDENT: {
            if (!pat->is_mut && !pat->is_ref && ty != NULL && ty->kind == MB_TY_PRIM) {
                int32_t ci = find_const_in(r, r->cur_mod_id, pat->name);
                if (ci < 0) { ci = find_const_in(r, 0, pat->name); }
                if (ci >= 0) {
                    const MbItem *cit = get_const(r, (size_t)ci)->item;
                    if (cit->has_resolved_const_int) {
                        if (ty->prim == MB_PRIM_CHAR) {
                            pat->kind = MB_PAT_CHAR;
                            pat->char_val = (uint32_t)cit->resolved_const_u64;
                            return true;
                        }
                        if (mb_prim_is_int(ty->prim)) {
                            pat->kind = MB_PAT_INT;
                            pat->int_val = cit->resolved_const_u64;
                            pat->is_neg = false;
                            return true;
                        }
                    }
                }
            }
            MbType *bind_ty = pat->is_ref ? make_ref_ty(r, ty, pat->is_ref_mut, pat->span) : ty;
            pat->resolved_ident_ty = bind_ty;
            if (out_irrefutable != NULL) { *out_irrefutable = true; }
            if (do_push) {
                return push_local_cname(r, pat->name, bind_ty, pat->is_mut && !pat->is_ref, false, &pat->resolved_c_name);
            }
            pat->resolved_c_name = pat->name;
            return true;
        }

        case MB_PAT_BIND_AT: {
            MbType *bind_ty = pat->is_ref ? make_ref_ty(r, ty, pat->is_ref_mut, pat->span) : ty;
            pat->resolved_ident_ty = bind_ty;
            if (do_push && !push_local_cname(r, pat->name, bind_ty, pat->is_mut && !pat->is_ref, false, &pat->resolved_c_name)) {
                return false;
            }
            return resolve_pat_rec(r, pat->inner, ty, do_push, out_irrefutable);
        }

        case MB_PAT_BOOL: {
            MbType *dt = (ty->kind == MB_TY_REF && ty->inner != NULL) ? ty->inner : ty;
            if (dt->kind != MB_TY_PRIM || dt->prim != MB_PRIM_BOOL) {
                r_error(r, pat->span, "bool pattern does not match scrutinee type");
                return false;
            }
            return true;
        }

        case MB_PAT_INT: {
            MbType *dt = (ty->kind == MB_TY_REF && ty->inner != NULL) ? ty->inner : ty;
            if (dt->kind != MB_TY_PRIM || !mb_prim_is_int(dt->prim)) {
                r_error(r, pat->span, "integer pattern does not match scrutinee type");
                return false;
            }
            return true;
        }

        case MB_PAT_CHAR: {
            MbType *dt = (ty->kind == MB_TY_REF && ty->inner != NULL) ? ty->inner : ty;
            if (dt->kind != MB_TY_PRIM || (dt->prim != MB_PRIM_U8 && dt->prim != MB_PRIM_CHAR)) {
                r_error(r, pat->span, "char pattern requires u8/char scrutinee");
                return false;
            }
            return true;
        }

        case MB_PAT_STR:
            return true;

        case MB_PAT_RANGE: {
            MbType *dt = (ty->kind == MB_TY_REF && ty->inner != NULL) ? ty->inner : ty;
            if (pat->range_is_char) {
                if (dt->kind != MB_TY_PRIM || (dt->prim != MB_PRIM_U8 && dt->prim != MB_PRIM_CHAR)) {
                    r_error(r, pat->span, "char range pattern requires u8/char scrutinee");
                    return false;
                }
            } else if (dt->kind != MB_TY_PRIM || !mb_prim_is_int(dt->prim)) {
                r_error(r, pat->span, "integer range pattern requires integer scrutinee");
                return false;
            }
            return true;
        }

        case MB_PAT_REF: {
            MbType *inner_ty = (ty->kind == MB_TY_REF) ? ty->inner : ty;
            return resolve_pat_rec(r, pat->inner, inner_ty, do_push, out_irrefutable);
        }

        case MB_PAT_TUPLE: {
            bool all_irref = true;
            bool is_ref_scrut = (ty->kind == MB_TY_REF);
            MbType *deref_ty = is_ref_scrut ? ty->inner : ty;
            if (pat->sub_pat_count == 0u && deref_ty != NULL && mb_type_is_unit(deref_ty)) {
                pat->resolved_ident_ty = deref_ty;
                if (out_irrefutable != NULL) { *out_irrefutable = true; }
                return true;
            }
            if (deref_ty == NULL || deref_ty->kind != MB_TY_TUPLE ||
                (!pat->has_rest && deref_ty->type_arg_count != pat->sub_pat_count) ||
                (pat->has_rest && pat->sub_pat_count > deref_ty->type_arg_count)) {
                r_error(r, pat->span, "tuple pattern does not match tuple type");
                return false;
            }
            pat->resolved_ident_ty = deref_ty;
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                bool sub_irref = false;
                MbType *elem_ty = deref_ty->type_args[i];
                if (is_ref_scrut && pat->sub_pats[i]->kind != MB_PAT_WILDCARD) {
                    elem_ty = make_ref_ty(r, elem_ty, ty->is_mut, pat->sub_pats[i]->span);
                }
                if (!resolve_pat_rec(r, pat->sub_pats[i], elem_ty, do_push, &sub_irref)) {
                    return false;
                }
                if (!sub_irref) { all_irref = false; }
            }
            if (out_irrefutable != NULL) { *out_irrefutable = all_irref; }
            return true;
        }

        case MB_PAT_ARRAY: {
            bool all_irref = true;
            MbType *deref_ty = (ty->kind == MB_TY_REF) ? ty->inner : ty;
            if (deref_ty == NULL) {
                r_error(r, pat->span, "array/slice pattern does not match scrutinee type");
                return false;
            }
            if (deref_ty->kind == MB_TY_ARRAY) {
                if (pat->sub_pat_count > deref_ty->array_len) {
                    r_error(r, pat->span, "array pattern length exceeds array length");
                    return false;
                }
            } else if (deref_ty->kind == MB_TY_SLICE) {
                all_irref = false;
            } else {
                r_error(r, pat->span, "array pattern does not match array or slice type");
                return false;
            }
            pat->resolved_ident_ty = deref_ty;
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                bool sub_irref = false;
                MbType *el_t = deref_ty->inner;
                if (deref_ty->kind == MB_TY_SLICE && !deref_ty->is_unsized_slice &&
                    (pat->sub_pats[i]->kind == MB_PAT_IDENT || pat->sub_pats[i]->kind == MB_PAT_REF ||
                     pat->sub_pats[i]->kind == MB_PAT_BIND_AT)) {
                    el_t = make_ref_ty(r, deref_ty->inner, deref_ty->is_mut, pat->sub_pats[i]->span);
                }
                if (!resolve_pat_rec(r, pat->sub_pats[i], el_t, do_push, &sub_irref)) {
                    return false;
                }
                if (!sub_irref) { all_irref = false; }
            }
            if (out_irrefutable != NULL) { *out_irrefutable = all_irref; }
            return true;
        }

        case MB_PAT_OR: {
            bool any_irref = false;
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                bool sub_irref = false;
                if (!resolve_pat_rec(r, pat->sub_pats[i], ty, do_push && (i == 0u), &sub_irref)) {
                    return false;
                }
                if (sub_irref) { any_irref = true; }
            }
            if (out_irrefutable != NULL) { *out_irrefutable = any_irref; }
            return true;
        }

        case MB_PAT_STRUCT:
        case MB_PAT_VARIANT: {
            MbType *deref_ty = (ty->kind == MB_TY_REF) ? ty->inner : ty;
            /* Built-in MbOrdering variant pattern (Less / Equal / Greater) */
            if (deref_ty != NULL && deref_ty->kind == MB_TY_NAMED &&
                mb_str_eq_cstr(deref_ty->name, "MbOrdering") && pat->path_seg_count > 0u) {
                MbStr vn = pat->path_segs[pat->path_seg_count - 1u];
                if (mb_str_eq_cstr(vn, "Less") || mb_str_eq_cstr(vn, "Equal") || mb_str_eq_cstr(vn, "Greater")) {
                    pat->kind = MB_PAT_VARIANT;
                    return true;
                }
            }
            /* Check if scrutinee is a struct (struct pattern or tuple-struct pattern) */
            if (deref_ty != NULL && deref_ty->kind == MB_TY_NAMED && !deref_ty->is_enum_ty && deref_ty->resolved_sym_idx >= 0) {
                const MbItem *st = get_struct(r, (size_t)deref_ty->resolved_sym_idx);
                bool all_irref = true;
                pat->kind = MB_PAT_STRUCT;
                pat->resolved_struct_idx = deref_ty->resolved_sym_idx;
                if (st->is_tuple_struct && pat->var_kind == MB_VAR_TUPLE) {
                    if ((!pat->has_rest && pat->sub_pat_count != st->field_count) ||
                        (pat->has_rest && pat->sub_pat_count > st->field_count)) {
                        r_error_sym(r, pat->span, "tuple struct pattern arity mismatch for", st->name);
                        return false;
                    }
                    for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                        bool sub_irref = false;
                        if (!resolve_pat_rec(r, pat->sub_pats[i], st->fields[i].ty, do_push, &sub_irref)) {
                            return false;
                        }
                        if (!sub_irref) { all_irref = false; }
                    }
                } else {
                    for (i = 0u; i < pat->field_pat_count; i += 1u) {
                        int32_t fi = find_struct_field(st, pat->field_pats[i].field_name);
                        bool sub_irref = false;
                        if (fi < 0) {
                            r_error_sym2(r, pat->field_pats[i].span, "unknown field", pat->field_pats[i].field_name, "in struct", st->name);
                            return false;
                        }
                        if (pat->field_pats[i].pat != NULL) {
                            if (!resolve_pat_rec(r, pat->field_pats[i].pat, st->fields[fi].ty, do_push, &sub_irref)) {
                                return false;
                            }
                            if (!sub_irref) { all_irref = false; }
                        }
                    }
                }
                if (out_irrefutable != NULL) { *out_irrefutable = all_irref; }
                return true;
            }

            /* Enum variant pattern */
            if (deref_ty == NULL || deref_ty->kind != MB_TY_NAMED || !deref_ty->is_enum_ty || deref_ty->resolved_sym_idx < 0) {
                r_error(r, pat->span, "enum variant pattern used on non-enum scrutinee");
                return false;
            }
            {
                const MbItem *en = get_enum(r, (size_t)deref_ty->resolved_sym_idx);
                MbStr variant_name = pat->path_segs[pat->path_seg_count - 1u];
                int32_t vi = find_enum_variant(en, variant_name);
                const MbVariantDecl *vd;
                if (vi < 0) {
                    r_error_sym2(r, pat->span, "unknown variant", variant_name, "on enum", en->name);
                    return false;
                }
                vd = &en->variants[vi];
                if (vd->kind != pat->var_kind) {
                    r_error_sym(r, pat->span, "variant pattern shape mismatch for", variant_name);
                    return false;
                }
                pat->resolved_enum_idx = deref_ty->resolved_sym_idx;
                pat->resolved_variant_idx = vi;

                if (vd->kind == MB_VAR_TUPLE) {
                    if ((!pat->has_rest && pat->sub_pat_count != vd->tuple_count) ||
                        (pat->has_rest && pat->sub_pat_count > vd->tuple_count)) {
                        r_error_sym(r, pat->span, "tuple variant pattern arity mismatch for", variant_name);
                        return false;
                    }
                    pat->resolved_bind_tys = (MbType **)mb_arena_alloc_array(r->arena, vd->tuple_count, sizeof(MbType *), 8u);
                    for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                        MbType *sub_ty = (ty->kind == MB_TY_REF &&
                                          vd->tuple_tys[i]->kind != MB_TY_REF &&
                                          vd->tuple_tys[i]->kind != MB_TY_SLICE &&
                                          pat->sub_pats[i]->kind != MB_PAT_WILDCARD)
                                             ? make_ref_ty(r, vd->tuple_tys[i], ty->is_mut, pat->span)
                                             : vd->tuple_tys[i];
                        pat->resolved_bind_tys[i] = sub_ty;
                        if (!resolve_pat_rec(r, pat->sub_pats[i], sub_ty, do_push, NULL)) {
                            return false;
                        }
                    }
                } else if (vd->kind == MB_VAR_STRUCT) {
                    pat->resolved_bind_tys = (MbType **)mb_arena_alloc_array(r->arena, pat->field_pat_count, sizeof(MbType *), 8u);
                    for (i = 0u; i < pat->field_pat_count; i += 1u) {
                        size_t k;
                        MbType *fty = NULL;
                        for (k = 0u; k < vd->field_count; k += 1u) {
                            if (mb_str_eq(vd->fields[k].name, pat->field_pats[i].field_name)) {
                                fty = vd->fields[k].ty;
                                break;
                            }
                        }
                        if (fty == NULL) {
                            r_error_sym2(r, pat->field_pats[i].span, "unknown field", pat->field_pats[i].field_name, "in variant", variant_name);
                            return false;
                        }
                        pat->resolved_bind_tys[i] = fty;
                        if (pat->field_pats[i].pat != NULL) {
                            if (!resolve_pat_rec(r, pat->field_pats[i].pat, fty, do_push, NULL)) {
                                return false;
                            }
                        }
                    }
                }
                return true;
            }
        }
    }
    return false;
}

static bool bind_let_pattern(MbResolver *r, MbPat *pat, MbType *ty) {
    return resolve_pat_rec(r, pat, ty, true, NULL);
}

static void mark_pat_coverage(const MbPat *pat, bool *covered, size_t enum_var_count,
                              bool *seen_wild, bool *seen_true, bool *seen_false) {
    size_t i;
    if (pat == NULL) { return; }
    if (pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_IDENT) {
        *seen_wild = true;
    } else if (pat->kind == MB_PAT_BOOL) {
        if (pat->bool_val) { *seen_true = true; } else { *seen_false = true; }
    } else if (pat->kind == MB_PAT_BIND_AT || pat->kind == MB_PAT_REF) {
        mark_pat_coverage(pat->inner, covered, enum_var_count, seen_wild, seen_true, seen_false);
    } else if (pat->kind == MB_PAT_OR) {
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            mark_pat_coverage(pat->sub_pats[i], covered, enum_var_count, seen_wild, seen_true, seen_false);
        }
    } else if (pat->kind == MB_PAT_VARIANT && covered != NULL &&
               pat->resolved_variant_idx >= 0 && (size_t)pat->resolved_variant_idx < enum_var_count) {
        covered[pat->resolved_variant_idx] = true;
    }
}

static bool is_untyped_int_expr(const MbExpr *e) {
    size_t i;
    if (e == NULL || mb_type_is_never(e->resolved_ty)) { return true; }
    if (e->kind == MB_EXPR_RETURN || e->kind == MB_EXPR_BREAK || e->kind == MB_EXPR_CONTINUE) { return true; }
    if (e->kind == MB_EXPR_INT && e->int_suffix == MB_PRIM_NONE) { return true; }
    if (e->kind == MB_EXPR_MATCH) {
        for (i = 0u; i < e->arm_count; i += 1u) {
            if (!is_untyped_int_expr(e->arms[i].body)) { return false; }
        }
        return true;
    }
    if (e->kind == MB_EXPR_IF) {
        return is_untyped_int_expr(e->then_branch) && is_untyped_int_expr(e->else_branch);
    }
    if (e->kind == MB_EXPR_BLOCK && e->tail != NULL) {
        return is_untyped_int_expr(e->tail);
    }
    return false;
}

static bool is_untyped_int_array_expr(const MbExpr *e) {
    size_t i;
    if (e == NULL || e->kind != MB_EXPR_ARRAY_LIT) { return false; }
    if (e->is_array_repeat) {
        return is_untyped_int_expr(e->lhs) || is_untyped_int_array_expr(e->lhs);
    }
    if (e->elem_count == 0u) { return false; }
    for (i = 0u; i < e->elem_count; i += 1u) {
        if (!is_untyped_int_expr(e->elems[i]) && !is_untyped_int_array_expr(e->elems[i])) {
            return false;
        }
    }
    return true;
}

static void retype_untyped_int_expr(MbExpr *e, MbType *ty);

static void retype_untyped_int_array_expr(MbExpr *e, MbType *arr_ty) {
    size_t i;
    if (e == NULL || arr_ty == NULL || e->kind != MB_EXPR_ARRAY_LIT || arr_ty->kind != MB_TY_ARRAY) { return; }
    e->resolved_ty = arr_ty;
    if (e->is_array_repeat) {
        if (arr_ty->inner->kind == MB_TY_ARRAY) {
            retype_untyped_int_array_expr(e->lhs, arr_ty->inner);
        } else {
            retype_untyped_int_expr(e->lhs, arr_ty->inner);
        }
    } else {
        for (i = 0u; i < e->elem_count; i += 1u) {
            if (arr_ty->inner->kind == MB_TY_ARRAY) {
                retype_untyped_int_array_expr(e->elems[i], arr_ty->inner);
            } else {
                retype_untyped_int_expr(e->elems[i], arr_ty->inner);
            }
        }
    }
}

static void retype_untyped_int_expr(MbExpr *e, MbType *ty) {
    size_t i;
    if (e == NULL || mb_type_is_never(e->resolved_ty)) { return; }
    if (e->kind == MB_EXPR_RETURN || e->kind == MB_EXPR_BREAK || e->kind == MB_EXPR_CONTINUE) {
        e->resolved_ty = ty;
        return;
    }
    if (e->kind == MB_EXPR_INT && e->int_suffix == MB_PRIM_NONE) {
        e->resolved_ty = ty;
        return;
    }
    if (e->kind == MB_EXPR_MATCH) {
        e->resolved_ty = ty;
        for (i = 0u; i < e->arm_count; i += 1u) {
            retype_untyped_int_expr(e->arms[i].body, ty);
        }
        return;
    }
    if (e->kind == MB_EXPR_IF) {
        e->resolved_ty = ty;
        retype_untyped_int_expr(e->then_branch, ty);
        retype_untyped_int_expr(e->else_branch, ty);
        return;
    }
    if (e->kind == MB_EXPR_BLOCK && e->tail != NULL) {
        e->resolved_ty = ty;
        retype_untyped_int_expr(e->tail, ty);
    }
}

static uint16_t pair_elem_pat_mask(const MbPat *p, size_t n_variants, bool is_ord) {
    uint16_t full = (uint16_t)((1u << n_variants) - 1u);
    if (p == NULL) { return 0u; }
    if (p->kind == MB_PAT_WILDCARD || p->kind == MB_PAT_IDENT) {
        return full;
    }
    if (p->kind == MB_PAT_BOOL && n_variants == 2u) {
        return p->bool_val ? 2u : 1u;
    }
    if (p->kind == MB_PAT_VARIANT) {
        if (is_ord && p->path_seg_count > 0u) {
            MbStr vn = p->path_segs[p->path_seg_count - 1u];
            if (mb_str_eq_cstr(vn, "Less")) { return 1u; }
            if (mb_str_eq_cstr(vn, "Equal")) { return 2u; }
            if (mb_str_eq_cstr(vn, "Greater")) { return 4u; }
            return 0u;
        }
        if (p->resolved_variant_idx >= 0 && (size_t)p->resolved_variant_idx < n_variants) {
            return (uint16_t)(1u << (unsigned)p->resolved_variant_idx);
        }
    }
    if (p->kind == MB_PAT_OR) {
        uint16_t m = 0u;
        size_t i;
        for (i = 0u; i < p->sub_pat_count; i += 1u) {
            m = (uint16_t)(m | pair_elem_pat_mask(p->sub_pats[i], n_variants, is_ord));
        }
        return m;
    }
    return 0u;
}

static size_t pair_elem_variant_count(MbResolver *r, const MbType *t, bool *out_is_ord) {
    const MbType *d = (t != NULL && t->kind == MB_TY_REF) ? t->inner : t;
    *out_is_ord = false;
    if (d == NULL) { return 0u; }
    if (d->kind == MB_TY_PRIM && d->prim == MB_PRIM_BOOL) { return 2u; }
    if (d->kind == MB_TY_NAMED && mb_str_eq_cstr(d->name, "MbOrdering")) {
        *out_is_ord = true;
        return 3u;
    }
    if (d->kind == MB_TY_NAMED && d->is_enum_ty && d->resolved_sym_idx >= 0) {
        const MbItem *en = get_enum(r, (size_t)d->resolved_sym_idx);
        if (en->variant_count > 0u && en->variant_count <= 16u) {
            return en->variant_count;
        }
    }
    return 0u;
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
    bool is_ordering_scrut = false;
    uint8_t seen_ord_mask = 0u;
    bool is_pair_scrut = false;
    size_t pair_n0 = 0u;
    size_t pair_n1 = 0u;
    bool pair_ord0 = false;
    bool pair_ord1 = false;
    bool pair_cov[256];
    size_t i;

    memset(pair_cov, 0, sizeof(pair_cov));
    if (scrut_ty == NULL) {
        return NULL;
    }
    if (e->arm_count == 0u) {
        r_error(r, e->span, "match expression must have at least one arm");
        return NULL;
    }

    {
        MbType *deref_s = (scrut_ty->kind == MB_TY_REF) ? scrut_ty->inner : scrut_ty;
        if (deref_s != NULL && deref_s->kind == MB_TY_TUPLE && deref_s->type_arg_count == 2u) {
            pair_n0 = pair_elem_variant_count(r, deref_s->type_args[0], &pair_ord0);
            pair_n1 = pair_elem_variant_count(r, deref_s->type_args[1], &pair_ord1);
            if (pair_n0 > 0u && pair_n1 > 0u && pair_n0 * pair_n1 <= 256u) {
                is_pair_scrut = true;
            }
        }
        if (deref_s != NULL && deref_s->kind == MB_TY_NAMED && mb_str_eq_cstr(deref_s->name, "MbOrdering")) {
            is_ordering_scrut = true;
        }
        if (deref_s != NULL && deref_s->kind == MB_TY_NAMED && deref_s->is_enum_ty && deref_s->resolved_sym_idx >= 0) {
            en = get_enum(r, (size_t)deref_s->resolved_sym_idx);
            enum_var_count = en->variant_count;
            if (enum_var_count > 0u) {
                covered = (bool *)calloc(enum_var_count, sizeof(bool));
                if (covered == NULL) {
                    r_error(r, e->span, "out of memory");
                    return NULL;
                }
            }
        }
    }

    for (i = 0u; i < e->arm_count; i += 1u) {
        MbMatchArm *arm = &e->arms[i];
        MbPat *pat = arm->pat;
        MbType *arm_ty;
        bool irref = false;

        r->scope_depth += 1u;
        if (!resolve_pat_rec(r, pat, scrut_ty, true, &irref)) {
            free(covered);
            pop_scope(r);
            return NULL;
        }
        if (arm->guard_pat != NULL && arm->guard_scrut != NULL) {
            MbType *gst = resolve_expr(r, arm->guard_scrut, NULL);
            bool g_irref = false;
            if (gst == NULL || !resolve_pat_rec(r, arm->guard_pat, gst, true, &g_irref)) {
                free(covered);
                pop_scope(r);
                return NULL;
            }
        }
        if (arm->guard != NULL) {
            MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, arm->guard->span);
            MbType *gt = resolve_expr(r, arm->guard, bt);
            if (gt == NULL || gt->kind != MB_TY_PRIM || gt->prim != MB_PRIM_BOOL) {
                free(covered);
                pop_scope(r);
                r_error(r, arm->guard->span, "match arm guard must have type 'bool'");
                return NULL;
            }
        }
        if (arm->guard == NULL && arm->guard_pat == NULL) {
            if (irref) { seen_wildcard = true; }
            mark_pat_coverage(pat, covered, enum_var_count, &seen_wildcard, &seen_true, &seen_false);
            if (is_pair_scrut) {
                const MbPat *bp_list[16];
                size_t bp_n = 0u;
                size_t bi;
                if (pat->kind == MB_PAT_OR) {
                    for (bi = 0u; bi < pat->sub_pat_count && bp_n < 16u; bi += 1u) {
                        bp_list[bp_n++] = pat->sub_pats[bi];
                    }
                } else {
                    bp_list[bp_n++] = pat;
                }
                for (bi = 0u; bi < bp_n; bi += 1u) {
                    const MbPat *tp = bp_list[bi];
                    if (tp->kind == MB_PAT_TUPLE && tp->sub_pat_count == 2u) {
                        uint16_t m0 = pair_elem_pat_mask(tp->sub_pats[0], pair_n0, pair_ord0);
                        uint16_t m1 = pair_elem_pat_mask(tp->sub_pats[1], pair_n1, pair_ord1);
                        size_t a, b;
                        for (a = 0u; a < pair_n0; a += 1u) {
                            if ((m0 & (uint16_t)(1u << a)) == 0u) { continue; }
                            for (b = 0u; b < pair_n1; b += 1u) {
                                if ((m1 & (uint16_t)(1u << b)) != 0u) {
                                    pair_cov[a * pair_n1 + b] = true;
                                }
                            }
                        }
                    }
                }
            }
            if (is_ordering_scrut) {
                if (pat->kind == MB_PAT_VARIANT && pat->path_seg_count > 0u) {
                    MbStr vn = pat->path_segs[pat->path_seg_count - 1u];
                    if (mb_str_eq_cstr(vn, "Less")) { seen_ord_mask |= 1u; }
                    else if (mb_str_eq_cstr(vn, "Equal")) { seen_ord_mask |= 2u; }
                    else if (mb_str_eq_cstr(vn, "Greater")) { seen_ord_mask |= 4u; }
                } else if (pat->kind == MB_PAT_OR) {
                    size_t oi;
                    for (oi = 0u; oi < pat->sub_pat_count; oi += 1u) {
                        const MbPat *sp = pat->sub_pats[oi];
                        if (sp->kind == MB_PAT_VARIANT && sp->path_seg_count > 0u) {
                            MbStr vn = sp->path_segs[sp->path_seg_count - 1u];
                            if (mb_str_eq_cstr(vn, "Less")) { seen_ord_mask |= 1u; }
                            else if (mb_str_eq_cstr(vn, "Equal")) { seen_ord_mask |= 2u; }
                            else if (mb_str_eq_cstr(vn, "Greater")) { seen_ord_mask |= 4u; }
                        }
                    }
                }
            }
        }

        arm_ty = resolve_expr(r, arm->body, (result_ty != NULL) ? result_ty : expected);
        pop_scope(r);
        if (arm_ty == NULL) {
            free(covered);
            return NULL;
        }
        if (result_ty == NULL || mb_type_is_never(result_ty)) {
            result_ty = arm_ty;
        } else if (!mb_type_compat(result_ty, arm_ty)) {
            if (mb_type_compat(arm_ty, result_ty)) {
                result_ty = arm_ty;
            } else if (expected == NULL &&
                       result_ty->kind == MB_TY_PRIM && result_ty->prim == MB_PRIM_I64 &&
                       arm_ty->kind == MB_TY_PRIM && mb_prim_is_int(arm_ty->prim)) {
                /* Re-type earlier untyped integer literal (or nested match/if) arms to concrete integer arm type */
                size_t k;
                bool all_untyped = true;
                for (k = 0u; k < i; k += 1u) {
                    if (!is_untyped_int_expr(e->arms[k].body)) {
                        all_untyped = false;
                        break;
                    }
                }
                if (all_untyped) {
                    for (k = 0u; k < i; k += 1u) {
                        retype_untyped_int_expr(e->arms[k].body, arm_ty);
                    }
                    result_ty = arm_ty;
                } else {
                    free(covered);
                    r_error(r, arm->span, "match arm types do not match");
                    return NULL;
                }
            } else {
                free(covered);
                r_error(r, arm->span, "match arm types do not match");
                return NULL;
            }
        }
    }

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
        } else if (is_pair_scrut) {
            size_t pi;
            bool all_cov = true;
            for (pi = 0u; pi < pair_n0 * pair_n1; pi += 1u) {
                if (!pair_cov[pi]) { all_cov = false; break; }
            }
            if (!all_cov) {
                free(covered);
                r_error(r, e->span, "non-exhaustive match on finite tuple");
                return NULL;
            }
        } else if (is_ordering_scrut) {
            if (seen_ord_mask != 7u) {
                free(covered);
                r_error(r, e->span, "non-exhaustive match on Ordering");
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

/* Helper to resolve generic enum constructor `Some(x)`, `Ok(x)`, `Err(e)`, or `Enum::Var(x)` */
static MbType *resolve_enum_ctor_call(
    MbResolver *r,
    MbExpr *e,
    int32_t enum_tmpl_idx,
    MbStr variant_name,
    MbType *const *explicit_targs,
    size_t explicit_targ_count,
    MbType *expected
) {
    MbSymItem *esi = get_enum_tmpl(r, (size_t)enum_tmpl_idx);
    MbItem *tmpl = esi->item;
    int32_t vi = find_enum_variant(tmpl, variant_name);
    const MbVariantDecl *vd;
    MbType **targs = NULL;
    size_t i;
    MbStr cname;
    int32_t conc_ei;
    MbItem *conc_en;

    if (vi < 0) {
        r_error_sym2(r, e->span, "unknown variant", variant_name, "on enum", esi->local_name);
        return NULL;
    }
    vd = &tmpl->variants[vi];
    if (vd->kind != MB_VAR_TUPLE) {
        r_error_sym(r, e->span, "enum variant is not a tuple variant", variant_name);
        return NULL;
    }
    if (e->arg_count != vd->tuple_count) {
        r_error_sym(r, e->span, "wrong number of arguments for enum variant", variant_name);
        return NULL;
    }

    if (tmpl->generic_count > 0u) {
        targs = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
        if (explicit_targ_count > 0u) {
            if (explicit_targ_count != tmpl->generic_count) {
                r_error_sym(r, e->span, "wrong number of type arguments for enum", esi->local_name);
                return NULL;
            }
            for (i = 0u; i < explicit_targ_count; i += 1u) {
                targs[i] = mb_clone_type_subst(r->arena, explicit_targs[i], NULL);
                if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) {
                    return NULL;
                }
            }
        } else {
            /* Pre-bind from expected concrete enum type if available (e.g. `Ok(5)` when Result<i64, u32> expected!) */
            if (expected != NULL && expected->kind == MB_TY_NAMED && expected->is_enum_ty &&
                expected->resolved_sym_idx >= 0) {
                MbItem *exp_en = get_enum(r, (size_t)expected->resolved_sym_idx);
                if (exp_en->variant_count == tmpl->variant_count) {
                    for (i = 0u; i < tmpl->variant_count; i += 1u) {
                        size_t k;
                        if (tmpl->variants[i].kind == MB_VAR_TUPLE) {
                            for (k = 0u; k < tmpl->variants[i].tuple_count; k += 1u) {
                                (void)unify_type_pattern(r, tmpl->variants[i].tuple_tys[k],
                                                         exp_en->variants[i].tuple_tys[k],
                                                         tmpl->generics, tmpl->generic_count, targs, esi->mod_id);
                            }
                        }
                    }
                }
            }
            /* Resolve arguments and unify remaining type params */
            for (i = 0u; i < e->arg_count; i += 1u) {
                MbType *hint = NULL;
                MbType *at;
                {
                    MbStr *pnames = (MbStr *)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbStr), 8u);
                    MbType **ptys = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                    size_t pc = 0u;
                    size_t k;
                    for (k = 0u; k < tmpl->generic_count; k += 1u) {
                        if (targs[k] != NULL) {
                            pnames[pc] = tmpl->generics[k].name;
                            ptys[pc] = targs[k];
                            pc += 1u;
                        }
                    }
                    if (pc == tmpl->generic_count) {
                        MbSubst s;
                        s.names = pnames;
                        s.tys = ptys;
                        s.count = pc;
                        hint = mb_clone_type_subst(r->arena, vd->tuple_tys[i], &s);
                        (void)resolve_type(r, hint, esi->mod_id, NULL);
                    }
                }
                at = resolve_expr(r, e->args[i], hint);
                if (at == NULL) {
                    return NULL;
                }
                (void)unify_type_pattern(r, vd->tuple_tys[i], at,
                                         tmpl->generics, tmpl->generic_count, targs, esi->mod_id);
            }
            for (i = 0u; i < tmpl->generic_count; i += 1u) {
                if (targs[i] == NULL) {
                    r_error_sym(r, e->span, "cannot infer type argument for enum", esi->local_name);
                    return NULL;
                }
            }
        }
    }

    conc_ei = instantiate_enum(r, enum_tmpl_idx, targs, tmpl->generic_count, e->span, &cname);
    if (conc_ei < 0) {
        return NULL;
    }
    conc_en = get_enum(r, (size_t)conc_ei);
    for (i = 0u; i < e->arg_count; i += 1u) {
        MbType *at = resolve_expr(r, e->args[i], conc_en->variants[vi].tuple_tys[i]);
        if (at == NULL) {
            return NULL;
        }
        if (!mb_type_compat(conc_en->variants[vi].tuple_tys[i], at)) {
            r_error(r, e->args[i]->span, "argument type mismatch in enum constructor");
            return NULL;
        }
    }
    e->resolved_enum_idx = conc_ei;
    e->resolved_variant_idx = vi;
    e->resolved_ty = make_named_ty(r, cname, conc_ei, true, false, e->span);
    return e->resolved_ty;
}

static bool expr_needs_simd_hint(MbResolver *r, const MbExpr *e) {
    if (e == NULL) { return false; }
    if (e->kind == MB_EXPR_CALL && e->callee != NULL && e->callee->kind == MB_EXPR_PATH &&
        e->callee->path_seg_count >= 2u &&
        mb_str_eq_cstr(e->callee->path_segs[e->callee->path_seg_count - 2u], "Simd") &&
        mb_str_eq_cstr(e->callee->path_segs[e->callee->path_seg_count - 1u], "splat")) {
        return true;
    }
    if (e->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u &&
        e->args[0] != NULL && e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count >= 2u &&
        mb_str_eq_cstr(e->args[0]->path_segs[e->args[0]->path_seg_count - 2u], "Simd") &&
        mb_str_eq_cstr(e->args[0]->path_segs[e->args[0]->path_seg_count - 1u], "splat")) {
        return true;
    }
    if (e->kind == MB_EXPR_IDENT) {
        const MbLocal *loc = find_local(r, e->name);
        if (loc != NULL && loc->untyped_int_let != NULL && is_simd_struct_ty(r, loc->ty, NULL, NULL)) {
            return true;
        }
    }
    return false;
}

static MbType *resolve_fn_tmpl_call(
    MbResolver *r,
    MbExpr *e,
    int32_t fn_tmpl_idx,
    MbType *const *explicit_targs,
    size_t explicit_targ_count,
    MbType *expected
) {
    MbSymItem *fsi = get_fn_tmpl(r, (size_t)fn_tmpl_idx);
    MbItem *tmpl = fsi->item;
    MbType **targs = NULL;
    int32_t fi;
    MbItem *fn;
    size_t i;

    if (e->arg_count != tmpl->param_count) {
        r_error_sym(r, e->span, "wrong number of arguments in call to", fsi->local_name);
        return NULL;
    }

    if (tmpl->generic_count > 0u) {
        targs = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
        if (explicit_targ_count > 0u) {
            if (explicit_targ_count != tmpl->generic_count) {
                r_error_sym(r, e->span, "wrong number of type arguments for function", fsi->local_name);
                return NULL;
            }
            for (i = 0u; i < explicit_targ_count; i += 1u) {
                targs[i] = mb_clone_type_subst(r->arena, explicit_targs[i], NULL);
                if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) {
                    return NULL;
                }
            }
        } else {
            /* Infer type params from argument types + optional expected return type */
            if (expected != NULL && tmpl->ret_ty != NULL) {
                (void)unify_type_pattern(r, tmpl->ret_ty, expected,
                                         tmpl->generics, tmpl->generic_count, targs, fsi->mod_id);
            }
            {
                int ap;
                bool *resolved_arg = (bool *)mb_arena_alloc_array(r->arena, e->arg_count > 0u ? e->arg_count : 1u, sizeof(bool), 1u);
                for (ap = 0; ap < 2; ap += 1) {
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        MbType *arg_hint = NULL;
                        MbType *at;
                        if (resolved_arg[i]) { continue; }
                        if (ap == 0 && expr_needs_simd_hint(r, e->args[i])) { continue; }
                        if (ap == 1 && tmpl->params[i].ty != NULL) {
                            MbStr *gnames = (MbStr *)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbStr), 8u);
                            MbType **gtys = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                            size_t gc = 0u, g;
                            for (g = 0u; g < tmpl->generic_count; g += 1u) {
                                if (targs[g] != NULL) {
                                    gnames[gc] = tmpl->generics[g].name;
                                    gtys[gc] = targs[g];
                                    gc += 1u;
                                }
                            }
                            if (gc == tmpl->generic_count) {
                                MbSubst cur_sub;
                                cur_sub.names = gnames;
                                cur_sub.tys = gtys;
                                cur_sub.count = gc;
                                arg_hint = mb_clone_type_subst(r->arena, tmpl->params[i].ty, &cur_sub);
                                if (!resolve_type(r, arg_hint, fsi->mod_id, NULL)) { arg_hint = NULL; }
                            }
                        }
                        at = resolve_expr(r, e->args[i], arg_hint);
                        if (at == NULL) {
                            return NULL;
                        }
                        resolved_arg[i] = true;
                        if (at->closure_id >= 0 && tmpl->params[i].ty != NULL &&
                            tmpl->params[i].ty->kind == MB_TY_IMPL_TRAIT && tmpl->params[i].ty->is_fn_trait) {
                            MbType **c_args = NULL;
                            size_t k;
                            if (tmpl->params[i].ty->type_arg_count > 0u) {
                                c_args = (MbType **)mb_arena_alloc_array(r->arena, tmpl->params[i].ty->type_arg_count, sizeof(MbType *), 8u);
                                for (k = 0u; k < tmpl->params[i].ty->type_arg_count; k += 1u) {
                                    MbSubst cur_sub;
                                    MbStr *gnames = (MbStr *)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbStr), 8u);
                                    size_t g;
                                    for (g = 0u; g < tmpl->generic_count; g += 1u) { gnames[g] = tmpl->generics[g].name; }
                                    cur_sub.names = gnames;
                                    cur_sub.tys = targs;
                                    cur_sub.count = tmpl->generic_count;
                                    c_args[k] = mb_clone_type_subst(r->arena, tmpl->params[i].ty->type_args[k], &cur_sub);
                                    if (!resolve_type(r, c_args[k], fsi->mod_id, NULL)) { return NULL; }
                                }
                            }
                            if (!synthesize_closure_fn(r, at->closure_id, c_args, tmpl->params[i].ty->type_arg_count)) {
                                return NULL;
                            }
                            {
                                MbType *cret = get_fn(r, (size_t)get_closure(r, (size_t)at->closure_id)->fn_idx)->item->ret_ty;
                                if (tmpl->params[i].ty->inner != NULL) {
                                    (void)unify_type_pattern(r, tmpl->params[i].ty->inner, cret,
                                                             tmpl->generics, tmpl->generic_count, targs, fsi->mod_id);
                                }
                                for (k = 0u; k < tmpl->generic_count; k += 1u) {
                                    if (mb_str_eq(tmpl->generics[k].name, tmpl->params[i].ty->name)) {
                                        targs[k] = at;
                                    }
                                }
                            }
                        } else if (at->kind == MB_TY_FN_PTR && tmpl->params[i].ty != NULL &&
                                   tmpl->params[i].ty->kind == MB_TY_IMPL_TRAIT && tmpl->params[i].ty->is_fn_trait) {
                            size_t k;
                            if (tmpl->params[i].ty->inner != NULL && at->inner != NULL) {
                                (void)unify_type_pattern(r, tmpl->params[i].ty->inner, at->inner,
                                                         tmpl->generics, tmpl->generic_count, targs, fsi->mod_id);
                            }
                            for (k = 0u; k < tmpl->generic_count; k += 1u) {
                                if (mb_str_eq(tmpl->generics[k].name, tmpl->params[i].ty->name)) {
                                    targs[k] = at;
                                }
                            }
                        } else {
                            (void)unify_type_pattern(r, tmpl->params[i].ty, at,
                                                     tmpl->generics, tmpl->generic_count, targs, fsi->mod_id);
                        }
                    }
                }
            }
            for (i = 0u; i < tmpl->generic_count; i += 1u) {
                if (targs[i] == NULL) {
                    r_error_sym(r, e->span, "cannot infer type argument for function", fsi->local_name);
                    return NULL;
                }
            }
        }
    }

    fi = instantiate_free_fn(r, fn_tmpl_idx, targs, tmpl->generic_count, e->span);
    if (fi < 0) {
        return NULL;
    }
    fn = get_fn(r, (size_t)fi)->item;
    for (i = 0u; i < e->arg_count; i += 1u) {
        MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
        if (at == NULL) {
            return NULL;
        }
        if (!mb_type_compat(fn->params[i].ty, at)) {
            r_error(r, e->args[i]->span, "argument type mismatch in function call");
            return NULL;
        }
        if (fn->params[i].ty->kind == MB_TY_REF && fn->params[i].ty->inner != NULL &&
            fn->params[i].ty->inner->kind == MB_TY_DYN_TRAIT && fn->params[i].ty->inner->dyn_trait_idx >= 0 &&
            at->kind == MB_TY_REF && at->inner != NULL && at->inner->kind != MB_TY_DYN_TRAIT) {
            if (ensure_dyn_impl(r, fn->params[i].ty->inner->dyn_trait_idx, at->inner, e->args[i]->span) < 0) {
                return NULL;
            }
        }
    }
    /* If callee returns `impl Trait` (or `Option<impl Trait>`), resolve its body now so callers see its concrete return type! */
    if (fn->ret_ty != NULL && type_has_impl_trait(fn->ret_ty)) {
        MbItem *saved_fn = r->cur_fn;
        int32_t saved_mod = r->cur_mod_id;
        MbType *saved_self = r->cur_self_ty;
        size_t saved_locals_len = r->locals.len;
        MbLocal *saved_locals = NULL;
        uint32_t saved_scope = r->scope_depth;
        uint32_t saved_loop = r->loop_depth;
        if (saved_locals_len > 0u) {
            saved_locals = (MbLocal *)malloc(saved_locals_len * sizeof(MbLocal));
            if (saved_locals != NULL) {
                memcpy(saved_locals, r->locals.data, saved_locals_len * sizeof(MbLocal));
            }
        }
        if (!resolve_fn_body(r, (size_t)fi)) {
            free(saved_locals);
            return NULL;
        }
        r->cur_fn = saved_fn;
        r->cur_mod_id = saved_mod;
        r->cur_self_ty = saved_self;
        r->scope_depth = saved_scope;
        r->loop_depth = saved_loop;
        r->locals.len = saved_locals_len;
        if (saved_locals != NULL) {
            memcpy(r->locals.data, saved_locals, saved_locals_len * sizeof(MbLocal));
            free(saved_locals);
        }
        fn = get_fn(r, (size_t)fi)->item;
    }
    if (!resolve_using_for_call(r, e, fn)) {
        return NULL;
    }
    e->resolved_fn_idx = fi;
    e->resolved_ty = fn->ret_ty;
    return e->resolved_ty;
}

static bool expr_uses_ident_as_usize(const MbExpr *e, MbStr name) {
    size_t i;
    if (e == NULL) { return false; }
    if (e->kind == MB_EXPR_INDEX && e->rhs != NULL) {
        if (e->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->name, name)) { return true; }
        if (e->rhs->kind == MB_EXPR_RANGE) {
            if (e->rhs->lhs != NULL && e->rhs->lhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->lhs->name, name)) { return true; }
            if (e->rhs->rhs != NULL && e->rhs->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->rhs->name, name)) { return true; }
        }
    }
    if (e->kind == MB_EXPR_BINARY &&
        (e->bin_op == MB_BIN_LT || e->bin_op == MB_BIN_LE || e->bin_op == MB_BIN_GT ||
         e->bin_op == MB_BIN_GE || e->bin_op == MB_BIN_EQ || e->bin_op == MB_BIN_NE)) {
        if ((e->lhs != NULL && e->lhs->kind == MB_EXPR_IDENT && mb_str_eq(e->lhs->name, name) &&
             e->rhs != NULL && e->rhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->rhs->name, "len")) ||
            (e->rhs != NULL && e->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->name, name) &&
             e->lhs != NULL && e->lhs->kind == MB_EXPR_METHOD_CALL && mb_str_eq_cstr(e->lhs->name, "len"))) {
            return true;
        }
    }
    if (e->kind == MB_EXPR_METHOD_CALL && e->arg_count >= 1u &&
        (mb_str_eq_cstr(e->name, "add") || mb_str_eq_cstr(e->name, "sub") ||
         mb_str_eq_cstr(e->name, "split_at") || mb_str_eq_cstr(e->name, "split_at_checked"))) {
        if (e->args[0] != NULL && e->args[0]->kind == MB_EXPR_IDENT && mb_str_eq(e->args[0]->name, name)) {
            return true;
        }
    }
    if (expr_uses_ident_as_usize(e->lhs, name) || expr_uses_ident_as_usize(e->rhs, name) ||
        expr_uses_ident_as_usize(e->cond, name) || expr_uses_ident_as_usize(e->then_branch, name) ||
        expr_uses_ident_as_usize(e->else_branch, name) || expr_uses_ident_as_usize(e->tail, name) ||
        expr_uses_ident_as_usize(e->callee, name)) {
        return true;
    }
    for (i = 0u; i < e->arg_count; i += 1u) {
        if (expr_uses_ident_as_usize(e->args[i], name)) { return true; }
    }
    for (i = 0u; i < e->stmt_count; i += 1u) {
        const MbStmt *s = e->stmts[i];
        if (s->kind == MB_STMT_LET) {
            if (expr_uses_ident_as_usize(s->init, name) || expr_uses_ident_as_usize(s->else_branch, name)) { return true; }
        } else if (s->kind == MB_STMT_EXPR) {
            if (expr_uses_ident_as_usize(s->expr, name)) { return true; }
        }
    }
    for (i = 0u; i < e->arm_count; i += 1u) {
        if (expr_uses_ident_as_usize(e->arms[i].guard, name) || expr_uses_ident_as_usize(e->arms[i].body, name)) { return true; }
    }
    return false;
}

static MbPrimKind expr_known_int_prim(MbResolver *r, const MbExpr *e) {
    if (e == NULL) { return MB_PRIM_NONE; }
    if (e->kind == MB_EXPR_INT && e->int_suffix != MB_PRIM_NONE) { return e->int_suffix; }
    if (e->kind == MB_EXPR_CAST && e->cast_ty != NULL &&
        e->cast_ty->kind == MB_TY_PRIM && mb_prim_is_int(e->cast_ty->prim)) {
        return e->cast_ty->prim;
    }
    if (e->kind == MB_EXPR_IDENT) {
        const MbLocal *loc = find_local(r, e->name);
        if (loc != NULL && loc->ty != NULL && loc->ty->kind == MB_TY_PRIM && mb_prim_is_int(loc->ty->prim)) {
            return loc->ty->prim;
        }
    }
    return MB_PRIM_NONE;
}

static MbPrimKind expr_infer_ident_prim(MbResolver *r, const MbExpr *e, MbStr name) {
    size_t i;
    MbPrimKind pk;
    if (e == NULL) { return MB_PRIM_NONE; }
    if (e->kind == MB_EXPR_BINARY && e->lhs != NULL && e->rhs != NULL &&
        (e->bin_op == MB_BIN_ADD || e->bin_op == MB_BIN_SUB || e->bin_op == MB_BIN_MUL ||
         e->bin_op == MB_BIN_DIV || e->bin_op == MB_BIN_REM ||
         e->bin_op == MB_BIN_BIT_AND || e->bin_op == MB_BIN_BIT_OR || e->bin_op == MB_BIN_BIT_XOR ||
         e->bin_op == MB_BIN_LT || e->bin_op == MB_BIN_LE || e->bin_op == MB_BIN_GT ||
         e->bin_op == MB_BIN_GE || e->bin_op == MB_BIN_EQ || e->bin_op == MB_BIN_NE)) {
        if (e->lhs->kind == MB_EXPR_IDENT && mb_str_eq(e->lhs->name, name)) {
            pk = expr_known_int_prim(r, e->rhs);
            if (pk != MB_PRIM_NONE) { return pk; }
        }
        if (e->rhs->kind == MB_EXPR_IDENT && mb_str_eq(e->rhs->name, name)) {
            pk = expr_known_int_prim(r, e->lhs);
            if (pk != MB_PRIM_NONE) { return pk; }
        }
    }
    if ((pk = expr_infer_ident_prim(r, e->lhs, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->rhs, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->cond, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->then_branch, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->else_branch, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->tail, name)) != MB_PRIM_NONE) { return pk; }
    if ((pk = expr_infer_ident_prim(r, e->callee, name)) != MB_PRIM_NONE) { return pk; }
    for (i = 0u; i < e->arg_count; i += 1u) {
        if ((pk = expr_infer_ident_prim(r, e->args[i], name)) != MB_PRIM_NONE) { return pk; }
    }
    for (i = 0u; i < e->stmt_count; i += 1u) {
        const MbStmt *s = e->stmts[i];
        if (s->kind == MB_STMT_LET) {
            if ((pk = expr_infer_ident_prim(r, s->init, name)) != MB_PRIM_NONE) { return pk; }
            if ((pk = expr_infer_ident_prim(r, s->else_branch, name)) != MB_PRIM_NONE) { return pk; }
        } else if (s->kind == MB_STMT_EXPR) {
            if ((pk = expr_infer_ident_prim(r, s->expr, name)) != MB_PRIM_NONE) { return pk; }
        }
    }
    for (i = 0u; i < e->arm_count; i += 1u) {
        if ((pk = expr_infer_ident_prim(r, e->arms[i].guard, name)) != MB_PRIM_NONE) { return pk; }
        if ((pk = expr_infer_ident_prim(r, e->arms[i].body, name)) != MB_PRIM_NONE) { return pk; }
    }
    return MB_PRIM_NONE;
}

static void apply_tuple_elem_prim(MbExpr *e, size_t idx, MbPrimKind pk) {
    size_t i;
    if (e == NULL || pk == MB_PRIM_NONE) { return; }
    if (e->kind == MB_EXPR_TUPLE && idx < e->elem_count &&
        e->elems[idx]->kind == MB_EXPR_INT && e->elems[idx]->int_suffix == MB_PRIM_NONE) {
        e->elems[idx]->int_suffix = pk;
    } else if (e->kind == MB_EXPR_MATCH) {
        for (i = 0u; i < e->arm_count; i += 1u) {
            apply_tuple_elem_prim(e->arms[i].body, idx, pk);
        }
    } else if (e->kind == MB_EXPR_IF) {
        apply_tuple_elem_prim(e->then_branch, idx, pk);
        apply_tuple_elem_prim(e->else_branch, idx, pk);
    } else if (e->kind == MB_EXPR_BLOCK && e->tail != NULL) {
        apply_tuple_elem_prim(e->tail, idx, pk);
    }
}

static void eval_const_subexprs(MbResolver *r, MbExpr *e);

static int32_t find_or_instantiate_assoc_const(
    MbResolver *r,
    MbType *target_ty,
    MbStr const_name,
    MbSpan use_span
) {
    MbStr tname;
    MbStrBuf csb;
    MbStr cname;
    size_t i;

    if (target_ty == NULL) { return -1; }
    tname = type_canonical_name(r, target_ty);
    mb_strbuf_init(&csb);
    mb_strbuf_push_str(&csb, tname);
    mb_strbuf_push_cstr(&csb, "__");
    mb_strbuf_push_str(&csb, const_name);
    cname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
    mb_strbuf_free(&csb);

    for (i = 0u; i < r->consts.len; i += 1u) {
        MbSymItem *csi = get_const(r, i);
        if (mb_str_eq(csi->c_name, cname) || mb_str_eq(csi->item->name, cname)) {
            return (int32_t)i;
        }
    }

    for (i = 0u; i < r->impls.len; i += 1u) {
        MbImplRec *ir = get_impl(r, i);
        MbItem *imp = ir->item;
        size_t ci;
        MbItem *ac = NULL;
        for (ci = 0u; ci < imp->assoc_const_count; ci += 1u) {
            if (mb_str_eq(imp->assoc_consts[ci]->name, const_name) &&
                imp->assoc_consts[ci]->const_val != NULL) {
                ac = imp->assoc_consts[ci];
                break;
            }
        }
        if (ac == NULL) { continue; }
        {
            MbType **ibinds = NULL;
            MbStr *pnames = NULL;
            MbSubst subst;
            bool ok = true;
            size_t k;
            if (imp->generic_count > 0u) {
                ibinds = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
                pnames = (MbStr *)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbStr), 8u);
                for (k = 0u; k < imp->generic_count; k += 1u) {
                    pnames[k] = imp->generics[k].name;
                }
                if (!unify_type_pattern(r, imp->impl_target_ty, target_ty,
                                        imp->generics, imp->generic_count, ibinds, ir->mod_id)) {
                    ok = false;
                }
                for (k = 0u; ok && k < imp->generic_count; k += 1u) {
                    if (ibinds[k] == NULL) { ok = false; }
                }
            } else {
                MbType *imp_t = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                if (!resolve_type(r, imp_t, ir->mod_id, NULL) || !mb_type_eq(imp_t, target_ty)) {
                    ok = false;
                }
            }
            if (!ok) { continue; }
            for (k = 0u; k < imp->generic_count; k += 1u) {
                ibinds[k] = apply_const_param_type(r->arena, &imp->generics[k], ibinds[k]);
            }
            subst.names = pnames;
            subst.tys = ibinds;
            subst.count = imp->generic_count;
            {
                MbItem *cloned = mb_clone_item_subst(r->arena, ac, (imp->generic_count > 0u) ? &subst : NULL);
                MbSymItem csi;
                int32_t idx;
                MbRVec saved_locals = r->locals;
                uint32_t saved_depth = r->scope_depth;
                uint32_t saved_loop = r->loop_depth;
                int32_t saved_mod = r->cur_mod_id;
                MbItem *saved_fn = r->cur_fn;
                MbType *saved_self = r->cur_self_ty;
                MbType *vt;

                cloned->name = cname;
                memset(&csi, 0, sizeof(csi));
                csi.item = cloned;
                csi.mod_id = ir->mod_id;
                csi.local_name = cname;
                csi.c_name = cname;
                if (!rvec_push(&r->consts, &csi)) {
                    r_error(r, use_span, "out of memory");
                    return -1;
                }
                idx = (int32_t)(r->consts.len - 1u);

                rvec_init(&r->locals, sizeof(MbLocal));
                r->scope_depth = 0u;
                r->loop_depth = 0u;
                r->cur_mod_id = ir->mod_id;
                r->cur_fn = NULL;
                r->cur_self_ty = target_ty;

                ok = resolve_type(r, cloned->const_ty, ir->mod_id, target_ty);
                if (ok) {
                    vt = resolve_expr(r, cloned->const_val, cloned->const_ty);
                    if (vt == NULL || !mb_type_compat(cloned->const_ty, vt)) {
                        r_error_sym(r, cloned->span, "associated const initializer type mismatch for", cname);
                        ok = false;
                    } else {
                        eval_const_subexprs(r, cloned->const_val);
                    }
                }
                rvec_free(&r->locals);
                r->locals = saved_locals;
                r->scope_depth = saved_depth;
                r->loop_depth = saved_loop;
                r->cur_mod_id = saved_mod;
                r->cur_fn = saved_fn;
                r->cur_self_ty = saved_self;
                return ok ? idx : -1;
            }
        }
    }
    return -1;
}

static MbType *try_resolve_gat_path_target(MbResolver *r, const MbExpr *pe) {
    MbType *base_ty = NULL;
    MbType **gat_args = NULL;
    size_t i;
    if (pe == NULL || pe->path_seg_count != 3u) { return NULL; }
    if (mb_str_eq_cstr(pe->path_segs[0], "Self") && r->cur_self_ty != NULL) {
        base_ty = r->cur_self_ty;
    } else if (mb_str_eq_cstr(pe->path_segs[0], "u8")) { base_ty = make_prim_ty(r, MB_PRIM_U8, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "u16")) { base_ty = make_prim_ty(r, MB_PRIM_U16, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "u32")) { base_ty = make_prim_ty(r, MB_PRIM_U32, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "u64")) { base_ty = make_prim_ty(r, MB_PRIM_U64, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "usize")) { base_ty = make_prim_ty(r, MB_PRIM_USIZE, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "i32")) { base_ty = make_prim_ty(r, MB_PRIM_I32, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "i64")) { base_ty = make_prim_ty(r, MB_PRIM_I64, pe->span); }
    else if (mb_str_eq_cstr(pe->path_segs[0], "isize")) { base_ty = make_prim_ty(r, MB_PRIM_ISIZE, pe->span); }
    else {
        int32_t cs = find_concrete_struct(r, pe->path_segs[0]);
        if (cs >= 0) {
            base_ty = make_named_ty(r, pe->path_segs[0], cs, false, false, pe->span);
        } else {
            int32_t ce = find_concrete_enum(r, pe->path_segs[0]);
            if (ce >= 0) {
                base_ty = make_named_ty(r, pe->path_segs[0], ce, true, false, pe->span);
            }
        }
    }
    if (base_ty == NULL) { return NULL; }
    if (pe->type_arg_count > 0u) {
        gat_args = (MbType **)mb_arena_alloc_array(r->arena, pe->type_arg_count, sizeof(MbType *), 8u);
        for (i = 0u; i < pe->type_arg_count; i += 1u) {
            gat_args[i] = mb_clone_type_subst(r->arena, pe->type_args[i], NULL);
            if (!resolve_type(r, gat_args[i], r->cur_mod_id, r->cur_self_ty)) { return NULL; }
        }
    }
    return resolve_assoc_type_gat(r, base_ty, mb_str_empty(), pe->path_segs[1],
                                  gat_args, pe->type_arg_count, r->cur_mod_id, pe->span);
}

static MbType *resolve_expr_inner(MbResolver *r, MbExpr *e, MbType *expected);

static MbType *resolve_expr(MbResolver *r, MbExpr *e, MbType *expected) {
    MbType *t;
    if (e != NULL && e->pre_resolved && e->resolved_ty != NULL) {
        return e->resolved_ty;
    }
    t = resolve_expr_inner(r, e, expected);
    if (t == NULL && !r->had_error && e != NULL) {
        char buf[96];
        (void)snprintf(buf, sizeof(buf), "internal: expr kind %d failed without diagnostic", (int)e->kind);
        r_error(r, e->span, buf);
    }
    return t;
}

static MbType *resolve_expr_inner(MbResolver *r, MbExpr *e, MbType *expected) {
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
            e->resolved_ty = make_prim_ty(r, (e->int_suffix == MB_PRIM_U8) ? MB_PRIM_U8 : MB_PRIM_CHAR, e->span);
            return e->resolved_ty;

        case MB_EXPR_STR: {
            MbType *str_prim = make_prim_ty(r, MB_PRIM_STR, e->span);
            e->resolved_ty = make_ref_ty(r, str_prim, false, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_BYTE_STR: {
            MbType *u8_prim = make_prim_ty(r, MB_PRIM_U8, e->span);
            if (expected != NULL && expected->kind == MB_TY_REF && expected->inner != NULL &&
                expected->inner->kind == MB_TY_ARRAY &&
                expected->inner->inner != NULL && expected->inner->inner->kind == MB_TY_PRIM &&
                expected->inner->inner->prim == MB_PRIM_U8) {
                MbType *arr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                arr->kind = MB_TY_ARRAY;
                arr->span = e->span;
                arr->inner = u8_prim;
                arr->array_len = (uint64_t)e->str_val.len;
                arr->resolved_sym_idx = -1;
                arr->closure_id = -1;
                arr->dyn_trait_idx = -1;
                e->resolved_ty = make_ref_ty(r, arr, false, e->span);
                return e->resolved_ty;
            }
            e->resolved_ty = make_slice_ty(r, u8_prim, false, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_FLOAT: {
            MbPrimKind pk = e->int_suffix;
            if (pk == MB_PRIM_NONE) {
                if (expected != NULL && expected->kind == MB_TY_PRIM && mb_prim_is_float(expected->prim)) {
                    pk = expected->prim;
                } else {
                    pk = MB_PRIM_F64;
                }
            }
            e->resolved_ty = make_prim_ty(r, pk, e->span);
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
            MbLocal *loc = find_local_mut(r, e->name);
            if (loc != NULL) {
                if (loc->uninit_let != NULL && loc->uninit_let->init != NULL &&
                    loc->uninit_let->init->kind == MB_EXPR_IDENT &&
                    mb_str_eq_cstr(loc->uninit_let->init->name, "None") &&
                    expected != NULL && expected->kind == MB_TY_NAMED &&
                    expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                    MbItem *en = get_enum(r, (size_t)expected->resolved_sym_idx);
                    int32_t vi = find_enum_variant(en, mb_str_from_cstr("None"));
                    if (vi >= 0) {
                        loc->ty = expected;
                        loc->uninit_let->resolved_ty = expected;
                        loc->uninit_let->init->kind = MB_EXPR_PATH;
                        loc->uninit_let->init->resolved_enum_idx = expected->resolved_sym_idx;
                        loc->uninit_let->init->resolved_variant_idx = vi;
                        loc->uninit_let->init->resolved_ty = expected;
                        loc->uninit_let = NULL;
                    }
                }
                if (loc->untyped_int_let != NULL && loc->ty != NULL && is_simd_struct_ty(r, loc->ty, NULL, NULL) &&
                    expected != NULL && is_simd_struct_ty(r, expected, NULL, NULL)) {
                    MbType *sel = NULL;
                    size_t sn = 0u;
                    if (is_simd_struct_ty(r, expected, &sel, &sn)) {
                        MbExpr *ini = loc->untyped_int_let->init;
                        loc->ty = expected;
                        loc->untyped_int_let->resolved_ty = expected;
                        ini->resolved_ty = expected;
                        ini->resolved_struct_idx = expected->resolved_sym_idx;
                        ini->resolved_array_len = sn;
                        if (ini->rt_method == MB_RT_SIMD_SPLAT && ini->arg_count == 1u) {
                            retype_untyped_int_expr(ini->args[0], sel);
                        } else if (ini->rt_method == MB_RT_SIMD_FROM_ARRAY && ini->arg_count == 1u &&
                                   ini->args[0]->rt_method == MB_RT_ARRAY_FROM_FN) {
                            ini->args[0]->resolved_array_len = sn;
                            ini->args[0]->resolved_ty = make_array_ty(r, sel, sn, ini->args[0]->span);
                        }
                        loc->untyped_int_let = NULL;
                    }
                }
                if (loc->untyped_int_let != NULL && loc->ty != NULL && loc->ty->kind == MB_TY_ARRAY &&
                    expected != NULL) {
                    MbType *want_el = NULL;
                    if (expected->kind == MB_TY_ARRAY && expected->array_len == loc->ty->array_len) {
                        want_el = expected->inner;
                    } else if (expected->kind == MB_TY_SLICE) {
                        want_el = expected->inner;
                    }
                    if (want_el != NULL) {
                        MbType *new_arr = make_array_ty(r, want_el, loc->ty->array_len, loc->ty->span);
                        loc->ty = new_arr;
                        loc->untyped_int_let->resolved_ty = new_arr;
                        retype_untyped_int_array_expr(loc->untyped_int_let->init, new_arr);
                        loc->untyped_int_let = NULL;
                    }
                }
                if (loc->untyped_int_let != NULL && expected != NULL &&
                    expected->kind == MB_TY_PRIM && mb_prim_is_int(expected->prim)) {
                    MbLocal *cur = loc;
                    while (cur != NULL && cur->untyped_int_let != NULL) {
                        size_t prev_idx = cur->untyped_int_src_idx;
                        size_t ri;
                        cur->ty = expected;
                        cur->untyped_int_let->resolved_ty = expected;
                        if (cur->untyped_int_let->init != NULL) {
                            cur->untyped_int_let->init->resolved_ty = expected;
                        }
                        for (ri = 0u; ri < cur->untyped_int_ref_count; ri += 1u) {
                            cur->untyped_int_refs[ri]->resolved_ty = expected;
                        }
                        cur->untyped_int_let = NULL;
                        cur->untyped_int_src_idx = 0u;
                        cur->untyped_int_ref_count = 0u;
                        cur = (prev_idx > 0u && prev_idx <= r->locals.len)
                                  ? &((MbLocal *)r->locals.data)[prev_idx - 1u]
                                  : NULL;
                    }
                } else if (loc->untyped_int_let != NULL && loc->untyped_int_ref_count < 16u) {
                    loc->untyped_int_refs[loc->untyped_int_ref_count++] = e;
                }
                e->resolved_ident_c_name = loc->c_name;
                e->resolved_ty = loc->ty;
                return e->resolved_ty;
            }
            /* Unqualified `None` from prelude Option<T> */
            if (mb_str_eq_cstr(e->name, "None") && expected != NULL &&
                expected->kind == MB_TY_NAMED && expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                MbItem *en = get_enum(r, (size_t)expected->resolved_sym_idx);
                int32_t vi = find_enum_variant(en, e->name);
                if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                    e->kind = MB_EXPR_PATH;
                    e->resolved_enum_idx = expected->resolved_sym_idx;
                    e->resolved_variant_idx = vi;
                    e->resolved_ty = expected;
                    return e->resolved_ty;
                }
            }
            /* Glob-imported enum unit variant (`use TokenKind::*; Whitespace`) */
            {
                MbStr single[1];
                MbResolvedPath grp;
                single[0] = e->name;
                if (resolve_mod_path(r, r->cur_mod_id, single, 1u, &grp) && grp.has_tail) {
                    int32_t eti = find_enum_tmpl_in(r, grp.mod_id, grp.item_name);
                    if (eti >= 0) {
                        MbStr cname;
                        int32_t conc_ei = instantiate_enum(r, eti, NULL, 0u, e->span, &cname);
                        if (conc_ei >= 0) {
                            MbItem *en = get_enum(r, (size_t)conc_ei);
                            int32_t vi = find_enum_variant(en, grp.tail_name);
                            if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                                e->kind = MB_EXPR_PATH;
                                e->resolved_enum_idx = conc_ei;
                                e->resolved_variant_idx = vi;
                                e->resolved_ty = make_named_ty(r, cname, conc_ei, true, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
            }
            /* Already-resolved MbOrdering enum constant (re-resolved inside cloned generic body) */
            if (e->name.len > 7u && memcmp(e->name.ptr, "MB_ORD_", 7u) == 0) {
                int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                if (cs >= 0) {
                    e->resolved_ident_c_name = e->name;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
            }
            /* Already-resolved associated/qualified const (e.g. re-resolved in cloned/specialized body) */
            if (e->resolved_const_item_idx >= 0 && (size_t)e->resolved_const_item_idx < r->consts.len) {
                MbSymItem *csi = get_const(r, (size_t)e->resolved_const_item_idx);
                e->resolved_ident_c_name = csi->c_name;
                e->resolved_ty = csi->item->const_ty;
                return e->resolved_ty;
            }
            /* Const or static (checking `use` imports + current module + root) */
            {
                MbStr single[1];
                MbResolvedPath rp;
                int32_t ci;
                int32_t si;
                single[0] = e->name;
                if (resolve_mod_path(r, r->cur_mod_id, single, 1u, &rp) && !rp.has_tail) {
                    ci = find_const_in(r, rp.mod_id, rp.item_name);
                    if (ci >= 0) {
                        MbSymItem *csi = get_const(r, (size_t)ci);
                        e->resolved_ident_c_name = csi->c_name;
                        e->resolved_ty = csi->item->const_ty;
                        return e->resolved_ty;
                    }
                    si = find_static_in(r, rp.mod_id, rp.item_name);
                    if (si >= 0) {
                        MbSymItem *ssi = get_static(r, (size_t)si);
                        e->resolved_ident_c_name = ssi->c_name;
                        e->resolved_ty = ssi->item->const_ty;
                        return e->resolved_ty;
                    }
                }
                ci = find_const_in(r, 0, e->name);
                if (ci >= 0) {
                    MbSymItem *csi = get_const(r, (size_t)ci);
                    e->resolved_ident_c_name = csi->c_name;
                    e->resolved_ty = csi->item->const_ty;
                    return e->resolved_ty;
                }
                /* Match pre-resolved c_name (e.g. `blaze_zstd__ZstdLimits__USUAL`) */
                {
                    size_t cci;
                    for (cci = 0u; cci < r->consts.len; cci += 1u) {
                        MbSymItem *csi = get_const(r, cci);
                        if (mb_str_eq(csi->c_name, e->name)) {
                            e->resolved_ident_c_name = csi->c_name;
                            e->resolved_const_item_idx = (int32_t)cci;
                            e->resolved_ty = csi->item->const_ty;
                            return e->resolved_ty;
                        }
                    }
                }
                si = find_static_in(r, 0, e->name);
                if (si >= 0) {
                    MbSymItem *ssi = get_static(r, (size_t)si);
                    e->resolved_ident_c_name = ssi->c_name;
                    e->resolved_ty = ssi->item->const_ty;
                    return e->resolved_ty;
                }
                /* Unit struct literal (e.g. `NoPlant`, `PhantomData`) */
                if (mb_str_eq_cstr(e->name, "PhantomData")) {
                    if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                        expected->resolved_sym_idx >= 0) {
                        e->kind = MB_EXPR_STRUCT_LIT;
                        e->resolved_struct_idx = expected->resolved_sym_idx;
                        e->resolved_ty = expected;
                        return expected;
                    }
                    {
                        int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("PhantomData"));
                        if (sti >= 0) {
                            MbType *u8t = make_prim_ty(r, MB_PRIM_U8, e->span);
                            MbStr cname;
                            int32_t csi = instantiate_struct(r, sti, &u8t, 1u, e->span, &cname);
                            if (csi >= 0) {
                                e->kind = MB_EXPR_STRUCT_LIT;
                                e->resolved_struct_idx = csi;
                                e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (mb_str_eq_cstr(e->name, "Global") || mb_str_eq_cstr(e->name, "AllocError") ||
                    mb_str_eq_cstr(e->name, "RangeFull")) {
                    const char *cn = mb_str_eq_cstr(e->name, "AllocError") ? "AllocError" :
                                     mb_str_eq_cstr(e->name, "Global") ? "MbGlobal" : "MbRangeFull";
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr(cn));
                    if (cs >= 0) {
                        e->kind = MB_EXPR_STRUCT_LIT;
                        e->resolved_struct_idx = cs;
                        e->resolved_ty = make_named_ty(r, mb_str_from_cstr(cn), cs, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                {
                    MbResolvedPath urp;
                    int32_t sti = find_struct_tmpl_in(r, r->cur_mod_id, e->name);
                    if (sti < 0 && resolve_mod_path(r, r->cur_mod_id, &e->name, 1u, &urp) && !urp.has_tail) {
                        sti = find_struct_tmpl_in(r, urp.mod_id, urp.item_name);
                    }
                    if (sti < 0) { sti = find_struct_tmpl_in(r, 0, e->name); }
                    if (sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->is_unit_struct) {
                        MbStr cname;
                        int32_t csi = instantiate_struct(r, sti, NULL, 0u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->kind = MB_EXPR_STRUCT_LIT;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                {
                    MbStr pref_fn = make_prefixed_name(r->arena, get_mod(r, r->cur_mod_id)->prefix, e->name);
                    int32_t fi = find_concrete_free_fn(r, pref_fn);
                    if (fi < 0) { fi = find_concrete_free_fn(r, e->name); }
                    if (fi >= 0) {
                        MbItem *fn_it = get_fn(r, (size_t)fi)->item;
                        MbType *fpt = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        size_t pi;
                        fpt->kind = MB_TY_FN_PTR;
                        fpt->span = e->span;
                        fpt->inner = fn_it->ret_ty;
                        fpt->type_arg_count = fn_it->param_count;
                        if (fn_it->param_count > 0u) {
                            fpt->type_args = (MbType **)mb_arena_alloc_array(r->arena, fn_it->param_count, sizeof(MbType *), 8u);
                            for (pi = 0u; pi < fn_it->param_count; pi += 1u) {
                                fpt->type_args[pi] = fn_it->params[pi].ty;
                            }
                        }
                        fpt->resolved_sym_idx = -1;
                        fpt->closure_id = -1;
                        fpt->dyn_trait_idx = -1;
                        e->resolved_fn_idx = fi;
                        e->resolved_ty = fpt;
                        return fpt;
                    }
                }
                {
                    const char *ord_c = NULL;
                    if (mb_str_eq_cstr(e->name, "Less")) { ord_c = "MB_ORD_LESS"; }
                    else if (mb_str_eq_cstr(e->name, "Equal")) { ord_c = "MB_ORD_EQUAL"; }
                    else if (mb_str_eq_cstr(e->name, "Greater")) { ord_c = "MB_ORD_GREATER"; }
                    else if (mb_str_eq_cstr(e->name, "Relaxed")) { ord_c = "MB_ORD_RELAXED"; }
                    else if (mb_str_eq_cstr(e->name, "Acquire")) { ord_c = "MB_ORD_ACQUIRE"; }
                    else if (mb_str_eq_cstr(e->name, "Release")) { ord_c = "MB_ORD_RELEASE"; }
                    else if (mb_str_eq_cstr(e->name, "AcqRel")) { ord_c = "MB_ORD_ACQREL"; }
                    else if (mb_str_eq_cstr(e->name, "SeqCst")) { ord_c = "MB_ORD_SEQCST"; }
                    if (ord_c != NULL) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                        e->name = mb_str_from_cstr(ord_c);
                        e->resolved_ident_c_name = mb_str_from_cstr(ord_c);
                        e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
            }
            r_error_sym(r, e->span, "undefined identifier", e->name);
            return NULL;
        }

        case MB_EXPR_PATH: {
            MbResolvedPath rp;
            if (e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0 && e->resolved_ty != NULL) {
                return e->resolved_ty;
            }
            if (e->path_seg_count >= 2u &&
                mb_str_eq_cstr(e->path_segs[e->path_seg_count - 2u], "fmt") &&
                mb_str_eq_cstr(e->path_segs[e->path_seg_count - 1u], "Error")) {
                int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbFmtError"));
                e->kind = MB_EXPR_STRUCT_LIT;
                e->resolved_struct_idx = cs;
                e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbFmtError"), cs, false, false, e->span);
                return e->resolved_ty;
            }
            if (!resolve_mod_path(r, r->cur_mod_id, e->path_segs, e->path_seg_count, &rp)) {
                MbType *gat_ty = try_resolve_gat_path_target(r, e);
                if (gat_ty != NULL) {
                    int32_t ci = find_or_instantiate_assoc_const(r, gat_ty, e->path_segs[2], e->span);
                    if (r->had_error) { return NULL; }
                    if (ci >= 0) {
                        MbSymItem *csi = get_const(r, (size_t)ci);
                        if (mb_type_is_unit(csi->item->const_ty)) {
                            e->kind = MB_EXPR_UNIT;
                            e->resolved_ty = csi->item->const_ty;
                            return e->resolved_ty;
                        }
                        e->kind = MB_EXPR_IDENT;
                        e->name = csi->c_name;
                        e->resolved_ident_c_name = csi->c_name;
                        e->resolved_const_item_idx = ci;
                        e->resolved_ty = csi->item->const_ty;
                        return e->resolved_ty;
                    }
                }
                r_error_sym(r, e->span, "unresolved path",
                            (e->path_seg_count > 0u && e->path_segs != NULL) ? e->path_segs[0] : e->name);
                return NULL;
            }
            if (!rp.has_tail) {
                /* Module-qualified const or static: `math::PI` */
                int32_t ci = find_const_in(r, rp.mod_id, rp.item_name);
                if (ci >= 0) {
                    MbSymItem *csi = get_const(r, (size_t)ci);
                    e->kind = MB_EXPR_IDENT;
                    e->name = csi->c_name;
                    e->resolved_ident_c_name = csi->c_name;
                    e->resolved_ty = csi->item->const_ty;
                    return e->resolved_ty;
                }
                {
                    int32_t si = find_static_in(r, rp.mod_id, rp.item_name);
                    if (si >= 0) {
                        MbSymItem *ssi = get_static(r, (size_t)si);
                        e->kind = MB_EXPR_IDENT;
                        e->name = ssi->c_name;
                        e->resolved_ident_c_name = ssi->c_name;
                        e->resolved_ty = ssi->item->const_ty;
                        return e->resolved_ty;
                    }
                }
                if (e->path_seg_count >= 2u &&
                    mb_str_eq_cstr(e->path_segs[e->path_seg_count - 2u], "Simd") &&
                    (mb_str_eq_cstr(e->path_segs[e->path_seg_count - 1u], "from_array") ||
                     mb_str_eq_cstr(e->path_segs[e->path_seg_count - 1u], "to_array") ||
                     mb_str_eq_cstr(e->path_segs[e->path_seg_count - 1u], "splat"))) {
                    MbStr mname = e->path_segs[e->path_seg_count - 1u];
                    MbExpr *ident = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbExpr *body = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbParam *cp = (MbParam *)mb_arena_alloc(r->arena, sizeof(MbParam), 8u);
                    memset(ident, 0, sizeof(*ident));
                    ident->kind = MB_EXPR_IDENT;
                    ident->span = e->span;
                    ident->name = mb_str_from_cstr("__mb_x");
                    ident->resolved_fn_idx = -1;
                    ident->resolved_alt_fn_idx = -1;
                    ident->resolved_struct_idx = -1;
                    ident->resolved_enum_idx = -1;
                    ident->resolved_closure_call_id = -1;
                    memset(body, 0, sizeof(*body));
                    body->span = e->span;
                    body->resolved_fn_idx = -1;
                    body->resolved_alt_fn_idx = -1;
                    body->resolved_struct_idx = -1;
                    body->resolved_enum_idx = -1;
                    body->resolved_closure_call_id = -1;
                    if (mb_str_eq_cstr(mname, "to_array")) {
                        body->kind = MB_EXPR_METHOD_CALL;
                        body->lhs = ident;
                        body->name = mname;
                    } else {
                        MbExpr *cal = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                        MbStr *segs = (MbStr *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbStr), 8u);
                        MbExpr **args1 = (MbExpr **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbExpr *), 8u);
                        memset(cal, 0, sizeof(*cal));
                        cal->kind = MB_EXPR_PATH;
                        cal->span = e->span;
                        segs[0] = mb_str_from_cstr("Simd");
                        segs[1] = mname;
                        cal->path_segs = segs;
                        cal->path_seg_count = 2u;
                        cal->resolved_fn_idx = -1;
                        cal->resolved_alt_fn_idx = -1;
                        cal->resolved_struct_idx = -1;
                        cal->resolved_enum_idx = -1;
                        cal->resolved_closure_call_id = -1;
                        args1[0] = ident;
                        body->kind = MB_EXPR_CALL;
                        body->callee = cal;
                        body->args = args1;
                        body->arg_count = 1u;
                    }
                    memset(cp, 0, sizeof(*cp));
                    cp->name = mb_str_from_cstr("__mb_x");
                    cp->span = e->span;
                    e->kind = MB_EXPR_CLOSURE;
                    e->closure_params = cp;
                    e->closure_param_count = 1u;
                    e->lhs = body;
                    return resolve_expr(r, e, expected);
                }
                if (e->path_seg_count >= 2u &&
                    mb_str_eq_cstr(e->path_segs[e->path_seg_count - 2u], "str") &&
                    mb_str_eq_cstr(e->path_segs[e->path_seg_count - 1u], "len")) {
                    MbExpr *ident = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbExpr *mcall = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbParam *cp = (MbParam *)mb_arena_alloc(r->arena, sizeof(MbParam), 8u);
                    memset(ident, 0, sizeof(*ident));
                    ident->kind = MB_EXPR_IDENT;
                    ident->span = e->span;
                    ident->name = mb_str_from_cstr("__mb_s");
                    ident->resolved_fn_idx = -1;
                    ident->resolved_alt_fn_idx = -1;
                    ident->resolved_struct_idx = -1;
                    ident->resolved_enum_idx = -1;
                    ident->resolved_closure_call_id = -1;
                    memset(mcall, 0, sizeof(*mcall));
                    mcall->kind = MB_EXPR_METHOD_CALL;
                    mcall->span = e->span;
                    mcall->lhs = ident;
                    mcall->name = mb_str_from_cstr("len");
                    mcall->resolved_fn_idx = -1;
                    mcall->resolved_alt_fn_idx = -1;
                    mcall->resolved_struct_idx = -1;
                    mcall->resolved_enum_idx = -1;
                    mcall->resolved_closure_call_id = -1;
                    memset(cp, 0, sizeof(*cp));
                    cp->name = mb_str_from_cstr("__mb_s");
                    cp->span = e->span;
                    e->kind = MB_EXPR_CLOSURE;
                    e->closure_params = cp;
                    e->closure_param_count = 1u;
                    e->lhs = mcall;
                    return resolve_expr(r, e, expected);
                }
                /* Core unit-struct values: AllocError, Global, RangeFull, fmt::Error */
                if (mb_str_eq_cstr(rp.item_name, "PhantomData")) {
                    if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                        expected->resolved_sym_idx >= 0) {
                        e->kind = MB_EXPR_STRUCT_LIT;
                        e->resolved_struct_idx = expected->resolved_sym_idx;
                        e->field_count = 0u;
                        e->fields = NULL;
                        e->resolved_ty = expected;
                        return expected;
                    }
                    {
                        int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("PhantomData"));
                        if (sti >= 0) {
                            MbType *u8t = make_prim_ty(r, MB_PRIM_U8, e->span);
                            MbStr cname;
                            int32_t csi = instantiate_struct(r, sti, &u8t, 1u, e->span, &cname);
                            if (csi >= 0) {
                                e->kind = MB_EXPR_STRUCT_LIT;
                                e->resolved_struct_idx = csi;
                                e->field_count = 0u;
                                e->fields = NULL;
                                e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                {
                    const char *rt_u = NULL;
                    if (mb_str_eq_cstr(rp.item_name, "AllocError")) { rt_u = "AllocError"; }
                    else if (mb_str_eq_cstr(rp.item_name, "Global")) { rt_u = "MbGlobal"; }
                    else if (mb_str_eq_cstr(rp.item_name, "RangeFull")) { rt_u = "MbRangeFull"; }
                    else if (mb_str_eq_cstr(rp.item_name, "Error") && e->path_seg_count >= 2u &&
                             mb_str_eq_cstr(e->path_segs[e->path_seg_count - 2u], "fmt")) {
                        rt_u = "MbFmtError";
                    }
                    if (rt_u != NULL) {
                        int32_t csi = find_concrete_struct(r, mb_str_from_cstr(rt_u));
                        if (csi >= 0) {
                            e->kind = MB_EXPR_STRUCT_LIT;
                            e->resolved_struct_idx = csi;
                            e->field_count = 0u;
                            e->fields = NULL;
                            e->resolved_ty = make_named_ty(r, mb_str_from_cstr(rt_u), csi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                r_error_sym(r, e->span, "unresolved value path", rp.item_name);
                return NULL;
            }

            /* NonZero*::MIN and NonZero*::MAX */
            if (rp.item_name.len >= 7u && memcmp(rp.item_name.ptr, "NonZero", 7u) == 0 &&
                (mb_str_eq_cstr(rp.tail_name, "MIN") || mb_str_eq_cstr(rp.tail_name, "MAX"))) {
                int32_t cs = find_concrete_struct(r, rp.item_name);
                if (cs >= 0) {
                    const MbItem *nst = get_struct(r, (size_t)cs);
                    if (nst->field_count == 1u && nst->fields[0].ty != NULL &&
                        nst->fields[0].ty->kind == MB_TY_PRIM) {
                        MbPrimKind npk = nst->fields[0].ty->prim;
                        bool is_max = mb_str_eq_cstr(rp.tail_name, "MAX");
                        e->is_prim_const = true;
                        e->resolved_struct_idx = cs;
                        if (mb_prim_is_unsigned(npk)) {
                            if (!is_max) { e->prim_const_u64 = 1u; }
                            else if (npk == MB_PRIM_U8) { e->prim_const_u64 = UINT8_MAX; }
                            else if (npk == MB_PRIM_U16) { e->prim_const_u64 = UINT16_MAX; }
                            else if (npk == MB_PRIM_U32) { e->prim_const_u64 = UINT32_MAX; }
                            else { e->prim_const_u64 = UINT64_MAX; }
                        } else {
                            if (npk == MB_PRIM_I8) { e->prim_const_i64 = is_max ? INT8_MAX : INT8_MIN; }
                            else if (npk == MB_PRIM_I16) { e->prim_const_i64 = is_max ? INT16_MAX : INT16_MIN; }
                            else if (npk == MB_PRIM_I32) { e->prim_const_i64 = is_max ? INT32_MAX : INT32_MIN; }
                            else { e->prim_const_i64 = is_max ? INT64_MAX : INT64_MIN; }
                        }
                        e->resolved_ty = make_named_ty(r, nst->name, cs, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
            }

            /* Primitive associated constants: u8::MAX, <u8>::MAX, u32::MAX, u64::MAX, usize::MAX, i64::MIN, etc. */
            {
                MbPrimKind pk = MB_PRIM_NONE;
                if (mb_str_eq_cstr(rp.item_name, "__qtype") && e->cast_ty != NULL) {
                    MbType *qt = mb_clone_type_subst(r->arena, e->cast_ty, NULL);
                    if (resolve_type(r, qt, r->cur_mod_id, r->cur_self_ty) && qt->kind == MB_TY_PRIM) {
                        pk = qt->prim;
                    }
                }
                if (pk == MB_PRIM_NONE) {
                if (mb_str_eq_cstr(rp.item_name, "u8")) { pk = MB_PRIM_U8; }
                else if (mb_str_eq_cstr(rp.item_name, "u16")) { pk = MB_PRIM_U16; }
                else if (mb_str_eq_cstr(rp.item_name, "u32")) { pk = MB_PRIM_U32; }
                else if (mb_str_eq_cstr(rp.item_name, "u64")) { pk = MB_PRIM_U64; }
                else if (mb_str_eq_cstr(rp.item_name, "u128")) { pk = MB_PRIM_U128; }
                else if (mb_str_eq_cstr(rp.item_name, "usize")) { pk = MB_PRIM_USIZE; }
                else if (mb_str_eq_cstr(rp.item_name, "i8")) { pk = MB_PRIM_I8; }
                else if (mb_str_eq_cstr(rp.item_name, "i16")) { pk = MB_PRIM_I16; }
                else if (mb_str_eq_cstr(rp.item_name, "i32")) { pk = MB_PRIM_I32; }
                else if (mb_str_eq_cstr(rp.item_name, "i64")) { pk = MB_PRIM_I64; }
                else if (mb_str_eq_cstr(rp.item_name, "i128")) { pk = MB_PRIM_I128; }
                else if (mb_str_eq_cstr(rp.item_name, "isize")) { pk = MB_PRIM_ISIZE; }
                else if (mb_str_eq_cstr(rp.item_name, "f32")) { pk = MB_PRIM_F32; }
                else if (mb_str_eq_cstr(rp.item_name, "f64")) { pk = MB_PRIM_F64; }
                }
                if (pk == MB_PRIM_F32 || pk == MB_PRIM_F64) {
                    bool is_f64 = (pk == MB_PRIM_F64);
                    if (mb_str_eq_cstr(rp.tail_name, "INFINITY")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0x7FF0000000000000) : UINT64_C(0x7F800000);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "NEG_INFINITY")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0xFFF0000000000000) : UINT64_C(0xFF800000);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "NAN")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0x7FF8000000000000) : UINT64_C(0x7FC00000);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "MAX")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0x7FEFFFFFFFFFFFFF) : UINT64_C(0x7F7FFFFF);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "MIN")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0xFFEFFFFFFFFFFFFF) : UINT64_C(0xFF7FFFFF);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "EPSILON")) {
                        e->is_prim_const = true;
                        e->prim_const_u64 = is_f64 ? UINT64_C(0x3CB0000000000000) : UINT64_C(0x34000000);
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                }
                if (pk != MB_PRIM_NONE) {
                    if (mb_str_eq_cstr(rp.tail_name, "BITS")) {
                        e->is_prim_const = true;
                        if (pk == MB_PRIM_U8 || pk == MB_PRIM_I8) { e->prim_const_u64 = 8u; }
                        else if (pk == MB_PRIM_U16 || pk == MB_PRIM_I16) { e->prim_const_u64 = 16u; }
                        else if (pk == MB_PRIM_U32 || pk == MB_PRIM_I32) { e->prim_const_u64 = 32u; }
                        else { e->prim_const_u64 = 64u; }
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_U32, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "MIN") || mb_str_eq_cstr(rp.tail_name, "MAX")) {
                        bool is_max = mb_str_eq_cstr(rp.tail_name, "MAX");
                        e->is_prim_const = true;
                        if (mb_prim_is_unsigned(pk)) {
                            if (!is_max) { e->prim_const_u64 = 0u; }
                            else if (pk == MB_PRIM_U8) { e->prim_const_u64 = UINT8_MAX; }
                            else if (pk == MB_PRIM_U16) { e->prim_const_u64 = UINT16_MAX; }
                            else if (pk == MB_PRIM_U32) { e->prim_const_u64 = UINT32_MAX; }
                            else { e->prim_const_u64 = UINT64_MAX; }
                        } else {
                            if (pk == MB_PRIM_I8) { e->prim_const_i64 = is_max ? INT8_MAX : INT8_MIN; }
                            else if (pk == MB_PRIM_I16) { e->prim_const_i64 = is_max ? INT16_MAX : INT16_MIN; }
                            else if (pk == MB_PRIM_I32) { e->prim_const_i64 = is_max ? INT32_MAX : INT32_MIN; }
                            else { e->prim_const_i64 = is_max ? INT64_MAX : INT64_MIN; }
                        }
                        e->resolved_ty = make_prim_ty(r, pk, e->span);
                        return e->resolved_ty;
                    }
                }
            }

            /* Associated const on Type, Self, or <T as Trait>::CONST */
            {
                MbType *assoc_target = NULL;
                MbStr base = mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL
                                 ? r->cur_self_ty->name
                                 : rp.item_name;
                MbStrBuf csb;
                MbStr cname;
                int32_t ci;
                if (mb_str_eq_cstr(rp.item_name, "__qtype") && e->cast_ty != NULL &&
                    mb_str_eq_cstr(rp.tail_name, "cmp")) {
                    MbType *qt = mb_clone_type_subst(r->arena, e->cast_ty, NULL);
                    if (resolve_type(r, qt, r->cur_mod_id, r->cur_self_ty) &&
                        qt->kind == MB_TY_PRIM && qt->prim == MB_PRIM_STR) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                        if (cs >= 0) {
                            MbType *str_ref = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                            MbType *fp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            fp->kind = MB_TY_FN_PTR;
                            fp->inner = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                            fp->type_arg_count = 2u;
                            fp->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                            fp->type_args[0] = str_ref;
                            fp->type_args[1] = str_ref;
                            fp->span = e->span;
                            fp->resolved_sym_idx = -1;
                            fp->closure_id = -1;
                            fp->dyn_trait_idx = -1;
                            e->rt_method = MB_RT_STR_CMP;
                            e->resolved_ty = fp;
                            return fp;
                        }
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL) {
                    assoc_target = r->cur_self_ty;
                } else if (mb_str_eq_cstr(rp.item_name, "__qtype") && e->cast_ty != NULL) {
                    MbType *qt = mb_clone_type_subst(r->arena, e->cast_ty, NULL);
                    if (resolve_type(r, qt, r->cur_mod_id, r->cur_self_ty)) {
                        base = type_canonical_name(r, qt);
                        assoc_target = qt;
                    }
                } else {
                    MbStr pref_item = make_prefixed_name(r->arena, get_mod(r, rp.mod_id)->prefix, rp.item_name);
                    int32_t cs_c = find_concrete_struct(r, pref_item);
                    MbStr cs_name = pref_item;
                    if (cs_c < 0) {
                        cs_c = find_concrete_struct(r, rp.item_name);
                        cs_name = rp.item_name;
                    }
                    if (cs_c >= 0) {
                        assoc_target = make_named_ty(r, cs_name, cs_c, false, false, e->span);
                    } else if (mb_str_eq_cstr(rp.item_name, "u8")) { assoc_target = make_prim_ty(r, MB_PRIM_U8, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "u16")) { assoc_target = make_prim_ty(r, MB_PRIM_U16, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "u32")) { assoc_target = make_prim_ty(r, MB_PRIM_U32, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "u64")) { assoc_target = make_prim_ty(r, MB_PRIM_U64, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "u128")) { assoc_target = make_prim_ty(r, MB_PRIM_U128, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "usize")) { assoc_target = make_prim_ty(r, MB_PRIM_USIZE, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "i8")) { assoc_target = make_prim_ty(r, MB_PRIM_I8, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "i16")) { assoc_target = make_prim_ty(r, MB_PRIM_I16, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "i32")) { assoc_target = make_prim_ty(r, MB_PRIM_I32, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "i64")) { assoc_target = make_prim_ty(r, MB_PRIM_I64, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "i128")) { assoc_target = make_prim_ty(r, MB_PRIM_I128, e->span); }
                    else if (mb_str_eq_cstr(rp.item_name, "isize")) { assoc_target = make_prim_ty(r, MB_PRIM_ISIZE, e->span); }
                    else {
                    int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                    if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                    if (sti >= 0) {
                        MbItem *st_tmpl = get_struct_tmpl(r, (size_t)sti)->item;
                        if (st_tmpl->generic_count > 0u && e->type_arg_count == st_tmpl->generic_count) {
                            MbType **targs = (MbType **)mb_arena_alloc_array(r->arena, st_tmpl->generic_count, sizeof(MbType *), 8u);
                            size_t ti;
                            bool tok = true;
                            for (ti = 0u; ti < st_tmpl->generic_count; ti += 1u) {
                                targs[ti] = mb_clone_type_subst(r->arena, e->type_args[ti], NULL);
                                if (!resolve_type(r, targs[ti], r->cur_mod_id, r->cur_self_ty)) { tok = false; break; }
                            }
                            if (tok) {
                                MbStr sname;
                                int32_t csi = instantiate_struct(r, sti, targs, st_tmpl->generic_count, e->span, &sname);
                                if (csi >= 0) {
                                    assoc_target = make_named_ty(r, sname, csi, false, false, e->span);
                                    base = sname;
                                }
                            }
                        } else if (st_tmpl->generic_count > 0u && expected != NULL &&
                                   expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                                   expected->resolved_sym_idx >= 0) {
                            MbItem *exp_st = get_struct(r, (size_t)expected->resolved_sym_idx);
                            if (exp_st->inst_type_arg_count == st_tmpl->generic_count) {
                                assoc_target = expected;
                                base = expected->name;
                            }
                        }
                    }
                    }
                }
                mb_strbuf_init(&csb);
                mb_strbuf_push_str(&csb, base);
                mb_strbuf_push_cstr(&csb, "__");
                mb_strbuf_push_str(&csb, rp.tail_name);
                cname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
                mb_strbuf_free(&csb);
                ci = find_const_in(r, rp.mod_id, cname);
                if (ci < 0) { ci = find_const_in(r, 0, cname); }
                if (ci < 0) {
                    size_t cci;
                    for (cci = 0u; cci < r->consts.len; cci += 1u) {
                        MbSymItem *csi = get_const(r, cci);
                        if (mb_str_eq(csi->c_name, cname) || mb_str_eq(csi->item->name, cname)) {
                            ci = (int32_t)cci;
                            break;
                        }
                    }
                }
                if (ci < 0 && assoc_target != NULL) {
                    ci = find_or_instantiate_assoc_const(r, assoc_target, rp.tail_name, e->span);
                    if (r->had_error) { return NULL; }
                }
                if (ci >= 0) {
                    MbSymItem *csi = get_const(r, (size_t)ci);
                    if (mb_type_is_unit(csi->item->const_ty)) {
                        e->kind = MB_EXPR_UNIT;
                        e->resolved_ty = csi->item->const_ty;
                        return e->resolved_ty;
                    }
                    e->kind = MB_EXPR_IDENT;
                    e->name = csi->c_name;
                    e->resolved_ident_c_name = csi->c_name;
                    e->resolved_const_item_idx = ci;
                    e->resolved_ty = csi->item->const_ty;
                    return e->resolved_ty;
                }
            }

            /* Enum unit variant `Enum::Variant` or `Option::<i64>::None` */
            {
                MbStr base = mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL
                                 ? r->cur_self_ty->name
                                 : rp.item_name;
                int32_t eti = find_enum_tmpl_in(r, rp.mod_id, base);
                if (eti < 0) { eti = find_enum_tmpl_in(r, 0, base); }
                if (eti < 0 && mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL &&
                    r->cur_self_ty->is_enum_ty && r->cur_self_ty->resolved_sym_idx >= 0) {
                    MbItem *en = get_enum(r, (size_t)r->cur_self_ty->resolved_sym_idx);
                    int32_t vi = find_enum_variant(en, rp.tail_name);
                    if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                        e->resolved_enum_idx = r->cur_self_ty->resolved_sym_idx;
                        e->resolved_variant_idx = vi;
                        e->resolved_ty = r->cur_self_ty;
                        return e->resolved_ty;
                    }
                }
                if (eti >= 0) {
                    MbSymItem *esi = get_enum_tmpl(r, (size_t)eti);
                    MbItem *tmpl = esi->item;
                    int32_t vi = find_enum_variant(tmpl, rp.tail_name);
                    MbType **targs = NULL;
                    MbStr cname;
                    int32_t conc_ei;
                    size_t i;
                    if (vi < 0) {
                        r_error_sym2(r, e->span, "unknown variant", rp.tail_name, "on enum", base);
                        return NULL;
                    }
                    if (tmpl->variants[vi].kind != MB_VAR_UNIT) {
                        r_error_sym(r, e->span, "non-unit variant used without payload arguments", rp.tail_name);
                        return NULL;
                    }
                    if (tmpl->generic_count > 0u) {
                        if (e->type_arg_count == tmpl->generic_count) {
                            targs = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                            for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                targs[i] = mb_clone_type_subst(r->arena, e->type_args[i], NULL);
                                if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) {
                                    return NULL;
                                }
                            }
                        } else if (expected != NULL && expected->kind == MB_TY_NAMED &&
                                   expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                            e->resolved_enum_idx = expected->resolved_sym_idx;
                            e->resolved_variant_idx = vi;
                            e->resolved_ty = expected;
                            return e->resolved_ty;
                        } else {
                            r_error_sym(r, e->span, "cannot infer type arguments for unit variant", rp.tail_name);
                            return NULL;
                        }
                    }
                    conc_ei = instantiate_enum(r, eti, targs, tmpl->generic_count, e->span, &cname);
                    if (conc_ei < 0) {
                        return NULL;
                    }
                    e->resolved_enum_idx = conc_ei;
                    e->resolved_variant_idx = vi;
                    e->resolved_ty = make_named_ty(r, cname, conc_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                /* Concrete already-monomorphized enum (from Self inside impl) */
                {
                    int32_t cei = find_concrete_enum(r, base);
                    if (cei >= 0) {
                        MbItem *en = get_enum(r, (size_t)cei);
                        int32_t vi = find_enum_variant(en, rp.tail_name);
                        if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                            e->resolved_enum_idx = cei;
                            e->resolved_variant_idx = vi;
                            e->resolved_ty = make_named_ty(r, en->name, cei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
            }

                /* Built-in core::cmp::Ordering and core::sync::atomic::Ordering constants */
                if (mb_str_eq_cstr(rp.item_name, "Ordering")) {
                    const char *ord_c = NULL;
                    if (mb_str_eq_cstr(rp.tail_name, "Less")) { ord_c = "MB_ORD_LESS"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "Equal")) { ord_c = "MB_ORD_EQUAL"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "Greater")) { ord_c = "MB_ORD_GREATER"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "Relaxed")) { ord_c = "MB_ORD_RELAXED"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "Acquire")) { ord_c = "MB_ORD_ACQUIRE"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "Release")) { ord_c = "MB_ORD_RELEASE"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "AcqRel")) { ord_c = "MB_ORD_ACQREL"; }
                    else if (mb_str_eq_cstr(rp.tail_name, "SeqCst")) { ord_c = "MB_ORD_SEQCST"; }
                    if (ord_c != NULL) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                        e->kind = MB_EXPR_IDENT;
                        e->name = mb_str_from_cstr(ord_c);
                        e->resolved_ident_c_name = mb_str_from_cstr(ord_c);
                        e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.item_name, "fmt") && mb_str_eq_cstr(rp.tail_name, "Error")) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbFmtError"));
                        e->kind = MB_EXPR_STRUCT_LIT;
                        e->resolved_struct_idx = cs;
                        e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbFmtError"), cs, false, false, e->span);
                        return e->resolved_ty;
                    }
                }

                if (mb_str_eq_cstr(rp.item_name, "Simd") &&
                    (mb_str_eq_cstr(rp.tail_name, "from_array") ||
                     mb_str_eq_cstr(rp.tail_name, "to_array") ||
                     mb_str_eq_cstr(rp.tail_name, "splat"))) {
                    MbStr mname = rp.tail_name;
                    MbExpr *ident = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbExpr *body = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    MbParam *cp = (MbParam *)mb_arena_alloc(r->arena, sizeof(MbParam), 8u);
                    memset(ident, 0, sizeof(*ident));
                    ident->kind = MB_EXPR_IDENT;
                    ident->span = e->span;
                    ident->name = mb_str_from_cstr("__mb_x");
                    ident->resolved_fn_idx = -1;
                    ident->resolved_alt_fn_idx = -1;
                    ident->resolved_struct_idx = -1;
                    ident->resolved_enum_idx = -1;
                    ident->resolved_closure_call_id = -1;
                    memset(body, 0, sizeof(*body));
                    body->span = e->span;
                    body->resolved_fn_idx = -1;
                    body->resolved_alt_fn_idx = -1;
                    body->resolved_struct_idx = -1;
                    body->resolved_enum_idx = -1;
                    body->resolved_closure_call_id = -1;
                    if (mb_str_eq_cstr(mname, "to_array")) {
                        body->kind = MB_EXPR_METHOD_CALL;
                        body->lhs = ident;
                        body->name = mname;
                    } else {
                        MbExpr *cal = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                        MbStr *segs = (MbStr *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbStr), 8u);
                        MbExpr **args1 = (MbExpr **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbExpr *), 8u);
                        memset(cal, 0, sizeof(*cal));
                        cal->kind = MB_EXPR_PATH;
                        cal->span = e->span;
                        segs[0] = mb_str_from_cstr("Simd");
                        segs[1] = mname;
                        cal->path_segs = segs;
                        cal->path_seg_count = 2u;
                        cal->resolved_fn_idx = -1;
                        cal->resolved_alt_fn_idx = -1;
                        cal->resolved_struct_idx = -1;
                        cal->resolved_enum_idx = -1;
                        cal->resolved_closure_call_id = -1;
                        args1[0] = ident;
                        body->kind = MB_EXPR_CALL;
                        body->callee = cal;
                        body->args = args1;
                        body->arg_count = 1u;
                    }
                    memset(cp, 0, sizeof(*cp));
                    cp->name = mb_str_from_cstr("__mb_x");
                    cp->span = e->span;
                    e->kind = MB_EXPR_CLOSURE;
                    e->closure_params = cp;
                    e->closure_param_count = 1u;
                    e->lhs = body;
                    return resolve_expr(r, e, expected);
                }

                /* Associated function item as a function pointer value (e.g. `SipKey::random`) */
                {
                    MbType *target_ty = NULL;
                    MbStr pref = make_prefixed_name(r->arena, get_mod(r, rp.mod_id)->prefix, rp.item_name);
                    int32_t csi = find_concrete_struct(r, pref);
                    if (csi < 0) { csi = find_concrete_struct(r, rp.item_name); if (csi >= 0) { pref = rp.item_name; } }
                    if (csi >= 0) {
                        target_ty = make_named_ty(r, pref, csi, false, false, e->span);
                    } else {
                        int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                        if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                        if (sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->generic_count == 0u) {
                            MbStr sn;
                            int32_t ni = instantiate_struct(r, sti, NULL, 0u, e->span, &sn);
                            if (ni >= 0) { target_ty = make_named_ty(r, sn, ni, false, false, e->span); }
                        }
                    }
                    if (target_ty != NULL) {
                        int32_t fi = find_or_instantiate_method(r, target_ty, rp.tail_name, NULL, 0u, e->span);
                        if (fi >= 0) {
                            const MbItem *fn = get_fn(r, (size_t)fi)->item;
                            MbType *ft = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            size_t pi;
                            ft->kind = MB_TY_FN_PTR;
                            ft->span = e->span;
                            ft->resolved_sym_idx = -1;
                            ft->closure_id = -1;
                            ft->dyn_trait_idx = -1;
                            ft->type_arg_count = fn->param_count;
                            if (fn->param_count > 0u) {
                                ft->type_args = (MbType **)mb_arena_alloc_array(r->arena, fn->param_count, sizeof(MbType *), 8u);
                                for (pi = 0u; pi < fn->param_count; pi += 1u) {
                                    ft->type_args[pi] = fn->params[pi].ty;
                                }
                            }
                            ft->inner = fn->ret_ty;
                            e->resolved_fn_idx = fi;
                            e->resolved_ty = ft;
                            return ft;
                        }
                    }
                }

                r_error_sym2(r, e->span, "unresolved path", rp.item_name, "::", rp.tail_name);
            return NULL;
        }

        case MB_EXPR_TUPLE: {
            size_t i;
            MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
            tup->kind = MB_TY_TUPLE;
            tup->span = e->span;
            tup->resolved_sym_idx = -1;
            tup->closure_id = -1;
            tup->type_arg_count = e->elem_count;
            tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, e->elem_count, sizeof(MbType *), 8u);
            for (i = 0u; i < e->elem_count; i += 1u) {
                MbType *el_exp = (expected != NULL && expected->kind == MB_TY_TUPLE && i < expected->type_arg_count)
                                     ? expected->type_args[i]
                                     : NULL;
                MbType *et = resolve_expr(r, e->elems[i], el_exp);
                if (et == NULL) {
                    return NULL;
                }
                tup->type_args[i] = et;
            }
            {
                MbStr tname;
                int32_t si = ensure_tuple_struct(r, tup->type_args, tup->type_arg_count, e->span, &tname);
                if (si < 0) {
                    return NULL;
                }
                tup->name = tname;
                tup->resolved_sym_idx = si;
                e->resolved_struct_idx = si;
            }
            e->resolved_ty = tup;
            return tup;
        }

        case MB_EXPR_TUPLE_INDEX: {
            MbType *bt = resolve_expr(r, e->lhs, NULL);
            MbType *inner;
            if (bt == NULL) {
                return NULL;
            }
            if (bt->kind == MB_TY_REF) {
                e->receiver_is_ptr = true;
                inner = bt->inner;
            } else {
                e->receiver_is_ptr = false;
                inner = bt;
            }
            if (inner->kind == MB_TY_TUPLE) {
                if ((size_t)e->tuple_idx >= inner->type_arg_count) {
                    r_error(r, e->span, "tuple index out of range");
                    return NULL;
                }
                e->resolved_ty = inner->type_args[e->tuple_idx];
                return e->resolved_ty;
            }
            if (inner->kind == MB_TY_NAMED && !inner->is_enum_ty && inner->resolved_sym_idx >= 0) {
                MbItem *st = get_struct(r, (size_t)inner->resolved_sym_idx);
                if (st->is_tuple_struct && (size_t)e->tuple_idx < st->field_count) {
                    e->resolved_ty = st->fields[e->tuple_idx].ty;
                    return e->resolved_ty;
                }
            }
            r_error(r, e->span, "tuple index '.N' requires a tuple or tuple struct");
            return NULL;
        }

        case MB_EXPR_RANGE: {
            MbType *lt = NULL;
            MbType *rt = NULL;
            MbType *ep_hint = NULL;
            if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                expected->resolved_sym_idx >= 0) {
                const MbItem *st = get_struct(r, (size_t)expected->resolved_sym_idx);
                if (st->field_count == 2u && mb_str_eq_cstr(st->fields[0].name, "start")) {
                    ep_hint = st->fields[0].ty;
                }
            } else if (expected != NULL && expected->kind == MB_TY_PRIM && mb_prim_is_int(expected->prim)) {
                ep_hint = expected;
            }
            if (e->lhs == NULL && e->rhs == NULL) {
                e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                return e->resolved_ty;
            }
            if (e->lhs == NULL) {
                rt = resolve_expr(r, e->rhs, ep_hint != NULL ? ep_hint : make_prim_ty(r, MB_PRIM_USIZE, e->span));
                if (rt == NULL) { return NULL; }
                e->resolved_ty = rt;
                return rt;
            }
            if (e->rhs == NULL) {
                lt = resolve_expr(r, e->lhs, ep_hint != NULL ? ep_hint : make_prim_ty(r, MB_PRIM_USIZE, e->span));
                if (lt == NULL) { return NULL; }
                e->resolved_ty = lt;
                return lt;
            }
            if (e->lhs->kind == MB_EXPR_INT && e->lhs->int_suffix == MB_PRIM_NONE &&
                !(e->rhs->kind == MB_EXPR_INT && e->rhs->int_suffix == MB_PRIM_NONE)) {
                rt = resolve_expr(r, e->rhs, ep_hint);
                lt = resolve_expr(r, e->lhs, rt);
            } else {
                lt = resolve_expr(r, e->lhs, ep_hint);
                rt = resolve_expr(r, e->rhs, lt);
            }
            if (lt == NULL || rt == NULL) {
                return NULL;
            }
            if (!mb_type_eq(lt, rt) || lt->kind != MB_TY_PRIM ||
                !(mb_prim_is_int(lt->prim) || lt->prim == MB_PRIM_CHAR)) {
                r_error(r, e->span, "range endpoints must have matching integer types");
                return NULL;
            }
            /* If a Range<T> value is expected (e.g. `align_range` returning `Range<usize>`), construct Range<T>! */
            if (ep_hint != NULL && expected != NULL) {
                e->resolved_struct_idx = expected->resolved_sym_idx;
                e->resolved_ty = expected;
                return expected;
            }
            e->resolved_ty = lt;
            return lt;
        }

        case MB_EXPR_TRY: {
            MbType *try_exp = NULL;
            MbType *lt;
            MbItem *en;
            MbType *fn_ret = (r->cur_fn != NULL) ? r->cur_fn->ret_ty : NULL;
            MbItem *ret_en;
            if (expected != NULL && fn_ret != NULL && fn_ret->kind == MB_TY_NAMED &&
                fn_ret->is_enum_ty && fn_ret->resolved_sym_idx >= 0) {
                MbItem *fen = get_enum(r, (size_t)fn_ret->resolved_sym_idx);
                if (fen->is_result_enum) {
                    int32_t evi = find_enum_variant(fen, mb_str_from_cstr("Err"));
                    if (evi >= 0 && fen->variants[evi].tuple_count == 1u) {
                        MbType *args2[2];
                        MbStr rname;
                        int32_t rei;
                        args2[0] = expected;
                        args2[1] = fen->variants[evi].tuple_tys[0];
                        rei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                               args2, 2u, e->span, &rname);
                        if (rei >= 0) {
                            try_exp = make_named_ty(r, rname, rei, true, false, e->span);
                        }
                    }
                } else if (fen->is_option_enum) {
                    MbStr oname;
                    int32_t oei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                   &expected, 1u, e->span, &oname);
                    if (oei >= 0) {
                        try_exp = make_named_ty(r, oname, oei, true, false, e->span);
                    }
                }
            }
            lt = resolve_expr(r, e->lhs, try_exp);
            if (lt == NULL) {
                return NULL;
            }
            if (lt->kind != MB_TY_NAMED || !lt->is_enum_ty || lt->resolved_sym_idx < 0) {
                r_error(r, e->span, "'?' operator requires an Option or Result expression");
                return NULL;
            }
            en = get_enum(r, (size_t)lt->resolved_sym_idx);
            if (en->is_option_enum &&
                (fn_ret == NULL || type_has_impl_trait(fn_ret))) {
                /* Deferred return type (closure inference or `-> Option<impl Trait>`): emitter uses cur_fn->ret_ty */
                int32_t some_vi = find_enum_variant(en, mb_str_from_cstr("Some"));
                if (some_vi < 0 || en->variants[some_vi].tuple_count != 1u) {
                    r_error(r, e->span, "malformed Option enum in '?' operator");
                    return NULL;
                }
                e->is_try_option = true;
                e->resolved_enum_idx = lt->resolved_sym_idx;
                e->resolved_try_ret_enum_idx = -1;
                e->resolved_ty = en->variants[some_vi].tuple_tys[0];
                return e->resolved_ty;
            }
            if (fn_ret == NULL || fn_ret->kind != MB_TY_NAMED || !fn_ret->is_enum_ty ||
                fn_ret->resolved_sym_idx < 0) {
                r_error(r, e->span, "'?' operator used in function not returning Option or Result");
                return NULL;
            }
            ret_en = get_enum(r, (size_t)fn_ret->resolved_sym_idx);
            if (en->is_option_enum) {
                int32_t some_vi = find_enum_variant(en, mb_str_from_cstr("Some"));
                if (!ret_en->is_option_enum || some_vi < 0 || en->variants[some_vi].tuple_count != 1u) {
                    r_error(r, e->span, "'?' on Option requires enclosing function to return Option");
                    return NULL;
                }
                e->is_try_option = true;
                e->resolved_enum_idx = lt->resolved_sym_idx;
                e->resolved_try_ret_enum_idx = fn_ret->resolved_sym_idx;
                e->resolved_ty = en->variants[some_vi].tuple_tys[0];
                return e->resolved_ty;
            }
            if (en->is_result_enum) {
                int32_t ok_vi = find_enum_variant(en, mb_str_from_cstr("Ok"));
                int32_t err_vi = find_enum_variant(en, mb_str_from_cstr("Err"));
                int32_t ret_err_vi = find_enum_variant(ret_en, mb_str_from_cstr("Err"));
                if (!ret_en->is_result_enum || ok_vi < 0 || err_vi < 0 || ret_err_vi < 0) {
                    r_error(r, e->span, "'?' on Result requires enclosing function to return Result");
                    return NULL;
                }
                if (!mb_type_eq(en->variants[err_vi].tuple_tys[0], ret_en->variants[ret_err_vi].tuple_tys[0])) {
                    MbType *src_e = en->variants[err_vi].tuple_tys[0];
                    MbType *dst_e = ret_en->variants[ret_err_vi].tuple_tys[0];
                    if (!(src_e->kind == MB_TY_PRIM && src_e->prim == MB_PRIM_UNIT &&
                          dst_e->kind == MB_TY_NAMED && mb_str_eq_cstr(dst_e->name, "MbTryFromIntError"))) {
                        /* Support `From<E1> for E2` conversion on `?` */
                        int32_t from_fi = -1;
                        size_t ii;
                        for (ii = 0u; ii < r->impls.len && from_fi < 0; ii += 1u) {
                            MbImplRec *ir = get_impl(r, ii);
                            MbItem *imp = ir->item;
                            size_t mj;
                            if (imp->trait_path.seg_count == 0u ||
                                !mb_str_eq_cstr(imp->trait_path.segs[imp->trait_path.seg_count - 1u], "From")) { continue; }
                            if (imp->generic_count != 0u || imp->impl_target_ty == NULL) { continue; }
                            {
                                MbType *t_cand = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                                if (!resolve_type(r, t_cand, ir->mod_id, NULL) || !mb_type_eq(t_cand, dst_e)) {
                                    continue;
                                }
                            }
                            for (mj = 0u; mj < imp->method_count; mj += 1u) {
                                MbItem *m = imp->methods[mj];
                                if (mb_str_eq_cstr(m->name, "from") && m->param_count == 1u &&
                                    m->self_kind == MB_SELF_NONE) {
                                    MbType *pt = mb_clone_type_subst(r->arena, m->params[0].ty, NULL);
                                    if (resolve_type(r, pt, ir->mod_id, dst_e) && mb_type_compat(pt, src_e)) {
                                        /* Find or instantiate this exact From impl method */
                                        MbStr mname = m->name;
                                        MbItem *cloned = mb_clone_item_subst(r->arena, m, NULL);
                                        MbStrBuf sbn;
                                        MbFnRec frec;
                                        mb_strbuf_init(&sbn);
                                        mb_strbuf_push_str(&sbn, dst_e->name);
                                        mb_strbuf_push_cstr(&sbn, "__from__");
                                        mb_mangle_type_into(&sbn, src_e);
                                        cloned->impl_type = mb_str_empty();
                                        cloned->name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sbn));
                                        mb_strbuf_free(&sbn);
                                        if (!resolve_type(r, cloned->params[0].ty, ir->mod_id, dst_e) ||
                                            !resolve_type(r, cloned->ret_ty, ir->mod_id, dst_e)) {
                                            return NULL;
                                        }
                                        from_fi = find_concrete_free_fn(r, cloned->name);
                                        if (from_fi < 0) {
                                            memset(&frec, 0, sizeof(frec));
                                            cloned->is_extern_crate = (get_mod(r, ir->mod_id)->crate_root_id != 0);
                                            frec.item = cloned;
                                            frec.mod_id = ir->mod_id;
                                            frec.self_ty = dst_e;
                                            if (!rvec_push(&r->fns, &frec)) { return NULL; }
                                            from_fi = (int32_t)(r->fns.len - 1u);
                                        }
                                        (void)mname;
                                        break;
                                    }
                                }
                            }
                        }
                        if (from_fi < 0) {
                            r_error(r, e->span, "'?' error type does not match enclosing function Result error type");
                            return NULL;
                        }
                        e->resolved_fn_idx = from_fi;
                    }
                }
                e->is_try_option = false;
                e->resolved_enum_idx = lt->resolved_sym_idx;
                e->resolved_try_ret_enum_idx = fn_ret->resolved_sym_idx;
                e->resolved_ty = en->variants[ok_vi].tuple_tys[0];
                return e->resolved_ty;
            }
            r_error(r, e->span, "'?' operator only supports Option and Result enums");
            return NULL;
        }

        case MB_EXPR_CLOSURE: {
            MbRVec cap_names_vec;
            MbStr *param_names = NULL;
            int32_t cid;
            MbStrBuf cname_sb;
            MbStr cname;
            MbItem *st;
            MbClosureRec cre;
            size_t i;
            bool all_params_typed = true;

            if (e->resolved_ty != NULL && e->resolved_ty->closure_id >= 0) {
                return e->resolved_ty;
            }
            cid = (int32_t)r->closures.len;

            rvec_init(&cap_names_vec, sizeof(MbStr));
            if (e->closure_param_count > 0u) {
                param_names = (MbStr *)mb_arena_alloc_array(r->arena, e->closure_param_count, sizeof(MbStr), 8u);
                for (i = 0u; i < e->closure_param_count; i += 1u) {
                    param_names[i] = e->closure_params[i].name;
                    if (e->closure_params[i].ty == NULL) {
                        all_params_typed = false;
                    }
                }
            }
            collect_captures_expr(r, e->lhs, param_names, e->closure_param_count, &cap_names_vec);

            mb_strbuf_init(&cname_sb);
            mb_strbuf_push_cstr(&cname_sb, "MbClosure_");
            mb_strbuf_push_u64(&cname_sb, (uint64_t)cid);
            cname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&cname_sb));
            mb_strbuf_free(&cname_sb);

            st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
            st->kind = MB_ITEM_STRUCT;
            st->span = e->span;
            st->name = cname;
            st->field_count = cap_names_vec.len;
            st->fields = (MbFieldDecl *)mb_arena_alloc_array(r->arena, st->field_count, sizeof(MbFieldDecl), 8u);

            memset(&cre, 0, sizeof(cre));
            cre.id = cid;
            cre.fn_idx = -1;
            cre.mod_id = r->cur_mod_id;
            cre.expr = e;
            cre.cap_count = cap_names_vec.len;
            cre.cap_names = (MbStr *)mb_arena_alloc_array(r->arena, cre.cap_count, sizeof(MbStr), 8u);
            cre.cap_tys = (MbType **)mb_arena_alloc_array(r->arena, cre.cap_count, sizeof(MbType *), 8u);
            cre.cap_by_mut_ptr = (bool *)mb_arena_alloc_array(r->arena, cre.cap_count, sizeof(bool), 4u);

            for (i = 0u; i < cre.cap_count; i += 1u) {
                MbStr cn = ((const MbStr *)cap_names_vec.data)[i];
                const MbLocal *loc = find_local(r, cn);
                bool by_mut_ptr = (!e->closure_is_move && loc != NULL && loc->is_mut && loc->ty != NULL &&
                                   loc->ty->kind != MB_TY_REF && loc->ty->kind != MB_TY_ARRAY &&
                                   expr_mutates_ident(e->lhs, cn));
                cre.cap_names[i] = cn;
                cre.cap_tys[i] = (loc != NULL) ? loc->ty : make_prim_ty(r, MB_PRIM_I64, e->span);
                cre.cap_by_mut_ptr[i] = by_mut_ptr;
                st->fields[i].name = cn;
                st->fields[i].ty = by_mut_ptr ? make_ref_ty(r, cre.cap_tys[i], true, e->span) : cre.cap_tys[i];
                st->fields[i].span = e->span;
            }
            rvec_free(&cap_names_vec);

            if (!rvec_push(&r->structs, &st)) {
                r_error(r, e->span, "out of memory");
                return NULL;
            }
            cre.struct_idx = (int32_t)(r->structs.len - 1u);
            cre.outer_self_ty = r->cur_self_ty;
            if (!rvec_push(&r->closures, &cre)) {
                r_error(r, e->span, "out of memory");
                return NULL;
            }

            e->resolved_closure_id = cid;
            e->resolved_struct_idx = cre.struct_idx;
            e->closure_cap_names = cre.cap_names;
            e->closure_cap_by_mut_ptr = cre.cap_by_mut_ptr;
            e->closure_cap_count = cre.cap_count;
            e->resolved_ty = make_named_ty(r, cname, cre.struct_idx, false, false, e->span);
            e->resolved_ty->closure_id = cid;

            if (expected != NULL && expected->kind == MB_TY_FN_PTR && cre.cap_count == 0u &&
                expected->type_arg_count == e->closure_param_count) {
                MbClosureRec *cl;
                if (!synthesize_closure_fn(r, cid, expected->type_args, expected->type_arg_count)) {
                    return NULL;
                }
                cl = get_closure(r, (size_t)cid);
                get_fn(r, (size_t)cl->fn_idx)->item->self_kind = MB_SELF_NONE;
                e->resolved_fn_idx = cl->fn_idx;
                e->resolved_ty = expected;
                return e->resolved_ty;
            }
            if (all_params_typed) {
                if (!synthesize_closure_fn(r, cid, NULL, e->closure_param_count)) {
                    return NULL;
                }
            }
            return e->resolved_ty;
        }

        case MB_EXPR_UNARY: {
            if (e->un_op == MB_UN_NEG) {
                MbType *ot = resolve_expr(r, e->lhs, expected);
                if (ot == NULL) { return NULL; }
                if (ot->kind != MB_TY_PRIM || (!mb_prim_is_signed(ot->prim) && !mb_prim_is_float(ot->prim))) {
                    r_error(r, e->span, "unary '-' requires a signed integer or float operand");
                    return NULL;
                }
                e->resolved_ty = ot;
                return ot;
            }
            if (e->un_op == MB_UN_NOT) {
                MbType *ot = resolve_expr(r, e->lhs, expected);
                if (ot == NULL) { return NULL; }
                if (ot->kind != MB_TY_PRIM || (ot->prim != MB_PRIM_BOOL && !mb_prim_is_int(ot->prim))) {
                    r_error(r, e->span, "unary '!' requires bool or integer operand");
                    return NULL;
                }
                e->resolved_ty = ot;
                return ot;
            }
            if (e->un_op == MB_UN_DEREF) {
                MbType *inner_exp = NULL;
                MbType *ot;
                if (expected != NULL && expected->kind == MB_TY_ARRAY &&
                    e->lhs != NULL && e->lhs->kind == MB_EXPR_BYTE_STR) {
                    inner_exp = make_ref_ty(r, expected, false, e->span);
                }
                ot = resolve_expr(r, e->lhs, inner_exp);
                if (ot == NULL) { return NULL; }
                if (ot->kind == MB_TY_SLICE) {
                    /* Unsized slice deref (`*slice` / `*b"..."`) keeps slice representation for `==`,
                     * while marking `is_unsized_slice` so `match *slice { [b0] => ... }` binds by value. */
                    MbType *us = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    *us = *ot;
                    us->is_unsized_slice = true;
                    e->resolved_ty = us;
                    return us;
                }
                if (ot->kind == MB_TY_NAMED && !ot->is_enum_ty && ot->resolved_sym_idx >= 0) {
                    const MbItem *st = get_struct(r, (size_t)ot->resolved_sym_idx);
                    if (st->name.len > 11u && memcmp(st->name.ptr, "DropGuard__", 11u) == 0 && st->field_count == 2u) {
                        e->kind = MB_EXPR_FIELD;
                        e->name = mb_str_from_cstr("value");
                        e->receiver_is_ptr = false;
                        e->resolved_ty = st->fields[0].ty;
                        return e->resolved_ty;
                    }
                    {
                        bool wm = is_lvalue_mutable(r, e->lhs);
                        int32_t dfi = wm ? find_or_instantiate_method(r, ot, mb_str_from_cstr("deref_mut"), NULL, 0u, e->span) : -1;
                        if (dfi < 0) { dfi = find_or_instantiate_method(r, ot, mb_str_from_cstr("deref"), NULL, 0u, e->span); }
                        if (dfi >= 0) {
                            const MbItem *dfn = get_fn(r, (size_t)dfi)->item;
                            if (dfn->param_count == 0u && dfn->ret_ty != NULL && dfn->ret_ty->kind == MB_TY_REF) {
                                MbExpr *dcall = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                                dcall->kind = MB_EXPR_METHOD_CALL;
                                dcall->span = e->lhs->span;
                                dcall->lhs = e->lhs;
                                dcall->name = dfn->name;
                                dcall->resolved_fn_idx = dfi;
                                dcall->resolved_struct_idx = -1;
                                dcall->resolved_enum_idx = -1;
                                dcall->resolved_variant_idx = -1;
                                dcall->resolved_closure_call_id = -1;
                                dcall->resolved_dyn_trait_idx = -1;
                                dcall->resolved_dyn_method_idx = -1;
                                dcall->resolved_const_item_idx = -1;
                                dcall->is_method_self_ref = (dfn->self_kind != MB_SELF_VAL);
                                dcall->is_method_self_mut = (dfn->self_kind == MB_SELF_REF_MUT);
                                dcall->receiver_is_ptr = false;
                                dcall->resolved_ty = dfn->ret_ty;
                                dcall->pre_resolved = true;
                                e->lhs = dcall;
                                e->resolved_ty = dfn->ret_ty->inner;
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (ot->kind != MB_TY_REF && ot->kind != MB_TY_RAW_PTR) {
                    r_error(r, e->span, "cannot dereference non-reference/non-pointer expression");
                    return NULL;
                }
                e->resolved_ty = ot->inner;
                return e->resolved_ty;
            }
            if (e->un_op == MB_UN_RAW_CONST || e->un_op == MB_UN_RAW_MUT) {
                MbType *ot = resolve_expr(r, e->lhs, NULL);
                if (ot == NULL) {
                    return NULL;
                }
                e->resolved_ty = make_raw_ptr_ty(r, ot, e->un_op == MB_UN_RAW_MUT, e->span);
                return e->resolved_ty;
            }
            if (e->un_op == MB_UN_REF || e->un_op == MB_UN_REF_MUT) {
                bool want_mut = (e->un_op == MB_UN_REF_MUT);
                MbType *inner_exp = NULL;
                MbType *ot;
                if (expected != NULL && expected->kind == MB_TY_REF) {
                    inner_exp = expected->inner;
                } else if (expected != NULL && expected->kind == MB_TY_SLICE) {
                    inner_exp = expected;
                }
                ot = resolve_expr(r, e->lhs, inner_exp);
                if (ot == NULL) { return NULL; }
                if (want_mut && !is_lvalue_mutable(r, e->lhs)) {
                    r_error(r, e->span, "cannot take '&mut' reference of immutable place");
                    return NULL;
                }
                if (ot->kind == MB_TY_ARRAY && expected != NULL && expected->kind == MB_TY_SLICE) {
                    e->resolved_ty = make_slice_ty(r, ot->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
                if (ot->kind == MB_TY_SLICE &&
                    ((expected != NULL && expected->kind == MB_TY_SLICE) ||
                     (e->lhs->kind == MB_EXPR_UNARY && e->lhs->un_op == MB_UN_DEREF) ||
                     (e->lhs->kind == MB_EXPR_FIELD && e->lhs->lhs != NULL &&
                      e->lhs->lhs->resolved_ty != NULL &&
                      (e->lhs->lhs->resolved_ty->is_dst_struct ||
                       (e->lhs->lhs->resolved_ty->kind == MB_TY_REF &&
                        e->lhs->lhs->resolved_ty->inner != NULL &&
                        e->lhs->lhs->resolved_ty->inner->is_dst_struct))))) {
                    e->resolved_ty = make_slice_ty(r, ot->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
                if (e->lhs->kind == MB_EXPR_INDEX && e->lhs->is_slice_range_index &&
                    (ot->kind == MB_TY_SLICE ||
                     (ot->kind == MB_TY_REF && ot->inner != NULL &&
                      ot->inner->kind == MB_TY_PRIM && ot->inner->prim == MB_PRIM_STR))) {
                    if (ot->kind == MB_TY_SLICE) {
                        e->resolved_ty = make_slice_ty(r, ot->inner, want_mut, e->span);
                        return e->resolved_ty;
                    }
                    e->resolved_ty = ot;
                    return ot;
                }
                /* Deref coercion `&DropGuard<T, F>` -> `&T` (or `&mut &mut U` -> `&mut U`) */
                if (expected != NULL && expected->kind == MB_TY_REF &&
                    ot->kind == MB_TY_NAMED && !ot->is_enum_ty && ot->resolved_sym_idx >= 0 &&
                    ot->name.len > 11u && memcmp(ot->name.ptr, "DropGuard__", 11u) == 0) {
                    const MbItem *dg_st = get_struct(r, (size_t)ot->resolved_sym_idx);
                    if (dg_st->field_count == 2u && dg_st->fields[0].ty != NULL) {
                        MbType *inner_v = dg_st->fields[0].ty;
                        if (mb_type_compat(expected, inner_v)) {
                            e->kind = MB_EXPR_FIELD;
                            e->name = mb_str_from_cstr("value");
                            e->receiver_is_ptr = false;
                            e->resolved_ty = inner_v;
                            return inner_v;
                        }
                        if (expected->inner != NULL && mb_type_compat(expected->inner, inner_v)) {
                            MbExpr *facc = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            facc->kind = MB_EXPR_FIELD;
                            facc->span = e->lhs->span;
                            facc->lhs = e->lhs;
                            facc->name = mb_str_from_cstr("value");
                            facc->receiver_is_ptr = false;
                            facc->resolved_ty = inner_v;
                            facc->pre_resolved = true;
                            e->lhs = facc;
                            e->resolved_ty = make_ref_ty(r, inner_v, want_mut, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                /* Coercion `&Concrete` -> `&dyn Trait` */
                if (expected != NULL && expected->kind == MB_TY_REF &&
                    expected->inner != NULL && expected->inner->kind == MB_TY_DYN_TRAIT &&
                    expected->inner->dyn_trait_idx >= 0) {
                    if (ensure_dyn_impl(r, expected->inner->dyn_trait_idx, ot, e->span) < 0) {
                        return NULL;
                    }
                }
                e->resolved_ty = make_ref_ty(r, ot, want_mut, e->span);
                return e->resolved_ty;
            }
            return NULL;
        }

        case MB_EXPR_CAST: {
            MbType *src_ty;
            if (!resolve_type(r, e->cast_ty, r->cur_mod_id, r->cur_self_ty)) {
                return NULL;
            }
            src_ty = resolve_expr(r, e->lhs, NULL);
            if (src_ty == NULL) {
                return NULL;
            }
            {
                bool src_scalar = (src_ty->kind == MB_TY_PRIM);
                bool dst_scalar = (e->cast_ty->kind == MB_TY_PRIM);
                bool src_ptr = (src_ty->kind == MB_TY_RAW_PTR || src_ty->kind == MB_TY_REF ||
                                src_ty->kind == MB_TY_SLICE);
                bool dst_ptr = (e->cast_ty->kind == MB_TY_RAW_PTR);
                bool src_enum = (src_ty->kind == MB_TY_NAMED && src_ty->is_enum_ty);
                if ((src_scalar && dst_scalar) || (src_ptr && dst_ptr) ||
                    (src_ptr && dst_scalar && mb_prim_is_int(e->cast_ty->prim)) ||
                    (src_scalar && mb_prim_is_int(src_ty->prim) && dst_ptr) ||
                    (src_enum && dst_scalar && mb_prim_is_int(e->cast_ty->prim))) {
                    e->resolved_ty = e->cast_ty;
                    return e->resolved_ty;
                }
            }
            r_error(r, e->span, "unsupported 'as' cast types");
            return NULL;
        }

        case MB_EXPR_BINARY: {
            if (is_assign_op(e->bin_op)) {
                MbLocal *deferred_loc = NULL;
                MbType *lt;
                MbType *rt;
                bool lhs_untyped_int = false;
                if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_IDENT &&
                    mb_str_eq_cstr(e->lhs->name, "_")) {
                    if (resolve_expr(r, e->rhs, NULL) == NULL) { return NULL; }
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_TUPLE) {
                    size_t ti;
                    MbType **lhs_els = (MbType **)mb_arena_alloc_array(r->arena, e->lhs->elem_count, sizeof(MbType *), 8u);
                    MbType *exp_tup = NULL;
                    MbType *rt;
                    for (ti = 0u; ti < e->lhs->elem_count; ti += 1u) {
                        lhs_els[ti] = resolve_expr(r, e->lhs->elems[ti], NULL);
                        if (lhs_els[ti] == NULL) { return NULL; }
                        if (!is_lvalue_mutable(r, e->lhs->elems[ti])) {
                            r_error(r, e->lhs->elems[ti]->span, "cannot assign to immutable variable in tuple assignment");
                            return NULL;
                        }
                    }
                    {
                        MbStr tname;
                        int32_t tsi = ensure_tuple_struct(r, lhs_els, e->lhs->elem_count, e->span, &tname);
                        if (tsi >= 0) {
                            exp_tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            exp_tup->kind = MB_TY_TUPLE;
                            exp_tup->span = e->span;
                            exp_tup->name = tname;
                            exp_tup->resolved_sym_idx = tsi;
                            exp_tup->closure_id = -1;
                            exp_tup->dyn_trait_idx = -1;
                            exp_tup->type_args = lhs_els;
                            exp_tup->type_arg_count = e->lhs->elem_count;
                        }
                    }
                    rt = resolve_expr(r, e->rhs, exp_tup);
                    if (rt == NULL || rt->kind != MB_TY_TUPLE || rt->type_arg_count != e->lhs->elem_count) {
                        r_error(r, e->span, "tuple destructuring assignment requires matching tuple RHS");
                        return NULL;
                    }
                    for (ti = 0u; ti < e->lhs->elem_count; ti += 1u) {
                        if (!mb_type_compat(lhs_els[ti], rt->type_args[ti])) {
                            r_error(r, e->lhs->elems[ti]->span, "type mismatch in tuple assignment element");
                            return NULL;
                        }
                    }
                    e->lhs->resolved_ty = rt;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_INDEX &&
                    e->lhs->lhs != NULL && e->lhs->lhs->kind == MB_EXPR_IDENT &&
                    e->lhs->rhs != NULL && e->lhs->rhs->kind != MB_EXPR_RANGE) {
                    MbLocal *ml = find_local_mut(r, e->lhs->lhs->name);
                    if (ml != NULL && ml->untyped_int_let != NULL && ml->ty != NULL && ml->ty->kind == MB_TY_ARRAY) {
                        rt = resolve_expr(r, e->rhs, NULL);
                        if (rt == NULL) { return NULL; }
                        if (!is_untyped_int_expr(e->rhs)) {
                            MbType *new_arr = make_array_ty(r, rt, ml->ty->array_len, ml->ty->span);
                            ml->ty = new_arr;
                            ml->untyped_int_let->resolved_ty = new_arr;
                            retype_untyped_int_array_expr(ml->untyped_int_let->init, new_arr);
                            ml->untyped_int_let = NULL;
                        }
                        lt = resolve_expr(r, e->lhs, NULL);
                        if (lt == NULL) { return NULL; }
                        if (!is_lvalue_mutable(r, e->lhs)) {
                            r_error(r, e->span, "cannot assign to immutable variable or place");
                            return NULL;
                        }
                        if (!mb_type_compat(lt, rt)) {
                            r_error(r, e->span, "assignment type mismatch");
                            return NULL;
                        }
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                }
                if (e->bin_op == MB_BIN_ASSIGN && e->lhs->kind == MB_EXPR_IDENT) {
                    MbLocal *ml = find_local_mut(r, e->lhs->name);
                    if (ml != NULL && ml->uninit_let != NULL) {
                        deferred_loc = ml;
                    }
                }
                if (e->lhs->kind == MB_EXPR_IDENT &&
                    e->bin_op != MB_BIN_SHL_ASSIGN && e->bin_op != MB_BIN_SHR_ASSIGN &&
                    e->rhs->kind != MB_EXPR_INT) {
                    MbLocal *ml = find_local_mut(r, e->lhs->name);
                    if (ml != NULL && ml->untyped_int_let != NULL) {
                        lhs_untyped_int = true;
                    }
                }
                if (lhs_untyped_int) {
                    rt = resolve_expr(r, e->rhs, NULL);
                    if (rt == NULL) { return NULL; }
                    lt = resolve_expr(r, e->lhs, rt);
                    if (lt == NULL) { return NULL; }
                    if (!is_lvalue_mutable(r, e->lhs)) {
                        r_error(r, e->span, "cannot assign to immutable variable or place");
                        return NULL;
                    }
                } else {
                    lt = resolve_expr(r, e->lhs, NULL);
                    if (lt == NULL) { return NULL; }
                    if (deferred_loc == NULL && !is_lvalue_mutable(r, e->lhs)) {
                        r_error(r, e->span, "cannot assign to immutable variable or place");
                        return NULL;
                    }
                    rt = resolve_expr(r, e->rhs, (deferred_loc != NULL) ? NULL : lt);
                    if (rt == NULL) { return NULL; }
                }
                if (deferred_loc != NULL) {
                    if (deferred_loc->uninit_let->init != NULL &&
                        deferred_loc->uninit_let->init->kind == MB_EXPR_IDENT &&
                        mb_str_eq_cstr(deferred_loc->uninit_let->init->name, "None") &&
                        rt->kind == MB_TY_NAMED && rt->is_enum_ty && rt->resolved_sym_idx >= 0) {
                        MbItem *en = get_enum(r, (size_t)rt->resolved_sym_idx);
                        int32_t vi = find_enum_variant(en, mb_str_from_cstr("None"));
                        if (vi >= 0) {
                            deferred_loc->uninit_let->init->kind = MB_EXPR_PATH;
                            deferred_loc->uninit_let->init->resolved_enum_idx = rt->resolved_sym_idx;
                            deferred_loc->uninit_let->init->resolved_variant_idx = vi;
                            deferred_loc->uninit_let->init->resolved_ty = rt;
                        }
                    }
                    deferred_loc->ty = rt;
                    deferred_loc->uninit_let->resolved_ty = rt;
                    deferred_loc->uninit_let = NULL;
                    e->lhs->resolved_ty = rt;
                    lt = rt;
                }
                if (e->bin_op == MB_BIN_SHL_ASSIGN || e->bin_op == MB_BIN_SHR_ASSIGN) {
                    if (lt->kind != MB_TY_PRIM || !mb_prim_is_int(lt->prim) ||
                        rt->kind != MB_TY_PRIM || !mb_prim_is_int(rt->prim)) {
                        r_error(r, e->span, "shift assignment requires integer operands");
                        return NULL;
                    }
                } else {
                    if (e->bin_op > MB_BIN_ASSIGN &&
                        (lt->kind != MB_TY_PRIM ||
                         (!mb_prim_is_int(lt->prim) && !mb_prim_is_float(lt->prim) &&
                          !(lt->prim == MB_PRIM_BOOL &&
                            (e->bin_op == MB_BIN_BIT_AND_ASSIGN || e->bin_op == MB_BIN_BIT_OR_ASSIGN ||
                             e->bin_op == MB_BIN_BIT_XOR_ASSIGN))))) {
                        r_error(r, e->span, "compound assignment requires numeric operand");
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
                if (lt == NULL || rt == NULL) { return NULL; }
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
                bool lhs_untyped =
                    (e->lhs->kind == MB_EXPR_INT && e->lhs->int_suffix == MB_PRIM_NONE) ||
                    (e->lhs->kind == MB_EXPR_IDENT && find_local_mut(r, e->lhs->name) != NULL &&
                     find_local_mut(r, e->lhs->name)->untyped_int_let != NULL);
                if (e->bin_op != MB_BIN_SHL && e->bin_op != MB_BIN_SHR &&
                    lhs_untyped && !(e->rhs->kind == MB_EXPR_INT && e->rhs->int_suffix == MB_PRIM_NONE)) {
                    rt = resolve_expr(r, e->rhs, NULL);
                    lt = resolve_expr(r, e->lhs, rt);
                } else {
                    lt = resolve_expr(r, e->lhs, NULL);
                    rt = resolve_expr(r, e->rhs, lt);
                }
                if (lt == NULL || rt == NULL) { return NULL; }
                if (!mb_type_eq(lt, rt)) {
                    r_error(r, e->span, "comparison operand types do not match");
                    return NULL;
                }
                e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                return e->resolved_ty;
            }

            {
                MbType *lt;
                MbType *rt;
                bool lhs_untyped =
                    (e->lhs->kind == MB_EXPR_INT && e->lhs->int_suffix == MB_PRIM_NONE) ||
                    (e->lhs->kind == MB_EXPR_IDENT && find_local_mut(r, e->lhs->name) != NULL &&
                     find_local_mut(r, e->lhs->name)->untyped_int_let != NULL);
                if (e->bin_op != MB_BIN_SHL && e->bin_op != MB_BIN_SHR &&
                    lhs_untyped && !(e->rhs->kind == MB_EXPR_INT && e->rhs->int_suffix == MB_PRIM_NONE)) {
                    rt = resolve_expr(r, e->rhs, expected);
                    lt = resolve_expr(r, e->lhs, rt);
                } else {
                    lt = resolve_expr(r, e->lhs, expected);
                    if (lt == NULL) { return NULL; }
                    rt = resolve_expr(r, e->rhs,
                                      ((e->bin_op == MB_BIN_SHL || e->bin_op == MB_BIN_SHR) &&
                                       !is_simd_struct_ty(r, lt, NULL, NULL))
                                          ? NULL
                                          : lt);
                }
                if (lt == NULL || rt == NULL) { return NULL; }
                if (is_simd_struct_ty(r, lt, NULL, NULL) && mb_type_eq(lt, rt)) {
                    e->resolved_ty = lt;
                    return lt;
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
                if (!mb_type_eq(lt, rt) || lt->kind != MB_TY_PRIM ||
                    (!mb_prim_is_int(lt->prim) && !mb_prim_is_float(lt->prim) &&
                     !(lt->prim == MB_PRIM_BOOL &&
                       (e->bin_op == MB_BIN_BIT_AND || e->bin_op == MB_BIN_BIT_OR ||
                        e->bin_op == MB_BIN_BIT_XOR)))) {
                    r_error(r, e->span, "arithmetic/bitwise operator requires matching numeric operands");
                    return NULL;
                }
                e->resolved_ty = lt;
                return lt;
            }
        }

        case MB_EXPR_CALL: {
            /* Case A: Callee is a local closure variable (e.g. `f(x)` or `add(1, 2)`) */
            if (e->callee->kind == MB_EXPR_IDENT) {
                const MbLocal *loc = find_local(r, e->callee->name);
                if (loc != NULL && loc->ty != NULL && loc->ty->closure_id >= 0) {
                    MbClosureRec *cl = get_closure(r, (size_t)loc->ty->closure_id);
                    MbType **atys = NULL;
                    size_t i;
                    MbItem *cfn;

                    e->callee->resolved_ty = loc->ty;
                    e->callee->resolved_ident_c_name = loc->c_name;
                    if (e->arg_count > 0u) {
                        atys = (MbType **)mb_arena_alloc_array(r->arena, e->arg_count, sizeof(MbType *), 8u);
                        for (i = 0u; i < e->arg_count; i += 1u) {
                            MbType *hint = (cl->synthesized && i < get_fn(r, (size_t)cl->fn_idx)->item->param_count)
                                               ? get_fn(r, (size_t)cl->fn_idx)->item->params[i].ty
                                               : (i < cl->expr->closure_param_count ? cl->expr->closure_params[i].ty : NULL);
                            if (hint == NULL && !cl->synthesized && i < cl->expr->closure_param_count &&
                                is_untyped_int_expr(e->args[i])) {
                                hint = infer_closure_param_from_body(r, cl->expr->lhs, cl->expr->closure_params[i].name);
                            }
                            atys[i] = resolve_expr(r, e->args[i], hint);
                            if (atys[i] == NULL) {
                                return NULL;
                            }
                        }
                    }
                    if (!synthesize_closure_fn_ret(r, cl->id, atys, e->arg_count, expected)) {
                        return NULL;
                    }
                    cl = get_closure(r, (size_t)loc->ty->closure_id);
                    cfn = get_fn(r, (size_t)cl->fn_idx)->item;
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        if (!mb_type_compat(cfn->params[i].ty, atys[i])) {
                            r_error(r, e->args[i]->span, "argument type mismatch in closure call");
                            return NULL;
                        }
                    }
                    e->resolved_closure_call_id = cl->id;
                    e->resolved_fn_idx = cl->fn_idx;
                    e->resolved_ty = cfn->ret_ty;
                    return e->resolved_ty;
                }
                if (loc != NULL && loc->ty != NULL && loc->ty->kind == MB_TY_FN_PTR) {
                    size_t i;
                    if (e->arg_count != loc->ty->type_arg_count) {
                        r_error(r, e->span, "argument count mismatch in fn pointer call");
                        return NULL;
                    }
                    e->callee->resolved_ident_c_name = loc->c_name;
                    e->callee->resolved_ty = loc->ty;
                    e->callee->resolved_ident_c_name = loc->c_name;
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        MbType *at = resolve_expr(r, e->args[i], loc->ty->type_args[i]);
                        if (at == NULL) { return NULL; }
                        if (!mb_type_compat(loc->ty->type_args[i], at)) {
                            r_error(r, e->args[i]->span, "argument type mismatch in fn pointer call");
                            return NULL;
                        }
                    }
                    e->resolved_ty = (loc->ty->inner != NULL) ? loc->ty->inner : make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }

                /* Built-in __mb_panic(msg) & __mb_fmt_write(f) from macro expansion */
                if (mb_str_eq_cstr(e->callee->name, "__mb_panic")) {
                    size_t i;
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        if (resolve_expr(r, e->args[i], NULL) == NULL) { return NULL; }
                    }
                    e->rt_method = MB_RT_PANIC;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_NEVER, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->callee->name, "__mb_fmt_write")) {
                    int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                    MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    MbType *args2[2];
                    MbStr cname;
                    int32_t idx;
                    size_t i;
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        if (resolve_expr(r, e->args[i], NULL) == NULL) { return NULL; }
                    }
                    args2[0] = unit_t;
                    args2[1] = unit_t;
                    idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                    if (idx < 0) { return NULL; }
                    e->rt_method = MB_RT_FMT_WRITE;
                    e->resolved_enum_idx = idx;
                    e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                    return e->resolved_ty;
                }

                /* Prelude Option::Some(x) / Result::Ok(x) / Result::Err(e) */
                if (mb_str_eq_cstr(e->callee->name, "Some")) {
                    int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option"));
                    if (eti >= 0) {
                        return resolve_enum_ctor_call(r, e, eti, e->callee->name, NULL, 0u, expected);
                    }
                }
                if (mb_str_eq_cstr(e->callee->name, "Ok") || mb_str_eq_cstr(e->callee->name, "Err")) {
                    int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                    if (eti >= 0) {
                        return resolve_enum_ctor_call(r, e, eti, e->callee->name, NULL, 0u, expected);
                    }
                }

                /* Free function or tuple struct constructor (with `use` resolution) */
                {
                    MbStr single[1];
                    MbResolvedPath rp;
                    int32_t target_mod = r->cur_mod_id;
                    MbStr fname = e->callee->name;
                    int32_t fti;
                    single[0] = e->callee->name;
                    if (resolve_mod_path(r, r->cur_mod_id, single, 1u, &rp)) {
                        if (rp.has_tail) {
                            int32_t eti = find_enum_tmpl_in(r, rp.mod_id, rp.item_name);
                            if (eti >= 0) {
                                return resolve_enum_ctor_call(r, e, eti, rp.tail_name, NULL, 0u, expected);
                            }
                        } else {
                            target_mod = rp.mod_id;
                            fname = rp.item_name;
                        }
                    }
                    fti = find_fn_tmpl_in(r, target_mod, fname);
                    if (fti < 0) { fti = find_fn_tmpl_in(r, 0, fname); }
                    if (fti >= 0) {
                        return resolve_fn_tmpl_call(r, e, fti, NULL, 0u, expected);
                    }
                    /* Tuple struct constructor `Wrapper(42)` or `Self(42)` or generic `Plant(x)` */
                    {
                        int32_t sti = -1;
                        int32_t csi = -1;
                        MbStr cname = mb_str_empty();
                        if (mb_str_eq_cstr(e->callee->name, "Self") && r->cur_self_ty != NULL &&
                            r->cur_self_ty->kind == MB_TY_NAMED && !r->cur_self_ty->is_enum_ty &&
                            r->cur_self_ty->resolved_sym_idx >= 0) {
                            csi = r->cur_self_ty->resolved_sym_idx;
                            cname = r->cur_self_ty->name;
                        } else {
                            sti = find_struct_tmpl_in(r, target_mod, fname);
                            if (sti < 0) { sti = find_struct_tmpl_in(r, 0, fname); }
                            if (sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->is_tuple_struct) {
                                MbItem *st_tmpl = get_struct_tmpl(r, (size_t)sti)->item;
                                if (e->arg_count == st_tmpl->field_count) {
                                    MbType **targs = NULL;
                                    if (st_tmpl->generic_count > 0u) {
                                        size_t i;
                                        targs = (MbType **)mb_arena_alloc_array(r->arena, st_tmpl->generic_count, sizeof(MbType *), 8u);
                                        for (i = 0u; i < e->arg_count; i += 1u) {
                                            MbType *at = resolve_expr(r, e->args[i], NULL);
                                            if (at == NULL) { return NULL; }
                                            (void)unify_type_pattern(r, st_tmpl->fields[i].ty, at,
                                                                     st_tmpl->generics, st_tmpl->generic_count,
                                                                     targs, target_mod);
                                        }
                                        for (i = 0u; i < st_tmpl->generic_count; i += 1u) {
                                            if (targs[i] == NULL && expected != NULL && expected->kind == MB_TY_NAMED) {
                                                csi = expected->resolved_sym_idx;
                                                cname = expected->name;
                                                break;
                                            }
                                        }
                                    }
                                    if (csi < 0) {
                                        csi = instantiate_struct(r, sti, targs, st_tmpl->generic_count, e->span, &cname);
                                        if (csi < 0) { return NULL; }
                                    }
                                }
                            }
                        }
                        if (csi >= 0 && get_struct(r, (size_t)csi)->is_tuple_struct &&
                            e->arg_count == get_struct(r, (size_t)csi)->field_count) {
                            MbItem *conc_st = get_struct(r, (size_t)csi);
                            size_t i;
                            e->kind = MB_EXPR_STRUCT_LIT;
                            e->path_segs = (MbStr *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbStr), 8u);
                            e->path_segs[0] = cname;
                            e->path_seg_count = 1u;
                            e->field_count = e->arg_count;
                            e->fields = (MbFieldInit *)mb_arena_alloc_array(r->arena, e->arg_count, sizeof(MbFieldInit), 8u);
                            for (i = 0u; i < e->arg_count; i += 1u) {
                                MbType *at = resolve_expr(r, e->args[i], conc_st->fields[i].ty);
                                if (at == NULL || !mb_type_compat(conc_st->fields[i].ty, at)) {
                                    r_error(r, e->args[i]->span, "tuple struct argument type mismatch");
                                    return NULL;
                                }
                                e->fields[i].name = conc_st->fields[i].name;
                                e->fields[i].value = e->args[i];
                                e->fields[i].span = e->args[i]->span;
                            }
                            e->resolved_struct_idx = csi;
                            e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                if ((mb_str_eq_cstr(e->callee->name, "fence") || mb_str_eq_cstr(e->callee->name, "compiler_fence")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    e->rt_method = MB_RT_HINT_SPIN_LOOP;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                /* Rust 2024 prelude `size_of::<T>()` / `align_of::<T>()` bare calls */
                if ((mb_str_eq_cstr(e->callee->name, "size_of") || mb_str_eq_cstr(e->callee->name, "align_of")) &&
                    e->arg_count == 0u && e->callee->type_arg_count == 1u) {
                    MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                    if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->callee->name, "size_of") ? MB_RT_MEM_SIZE_OF : MB_RT_MEM_ALIGN_OF;
                    e->rt_extra_ty = targ;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                r_error_sym(r, e->span, "undefined function", e->callee->name);
                return NULL;
            }

            /* Case B: Path call `mod::f::<T>(...)`, `Type::<T>::new(...)`, `Enum::Var(...)`, `MbBumpAlloc::new()` */
            if (e->callee->kind == MB_EXPR_PATH) {
                MbResolvedPath rp;
                if (!resolve_mod_path(r, r->cur_mod_id, e->callee->path_segs, e->callee->path_seg_count, &rp)) {
                    MbType *gat_ty = try_resolve_gat_path_target(r, e->callee);
                    if (gat_ty != NULL && gat_ty->kind == MB_TY_NAMED) {
                        rp.mod_id = r->cur_mod_id;
                        rp.item_name = gat_ty->name;
                        rp.tail_name = e->callee->path_segs[2];
                        rp.has_tail = true;
                        e->callee->type_args = NULL;
                        e->callee->type_arg_count = 0u;
                    } else {
                        r_error_sym(r, e->span, "unresolved call path", e->callee->path_segs[0]);
                        return NULL;
                    }
                }

                /* Module-qualified or turbofish free function: `foo::<u64>(x)` or `math::add(1, 2)` */
                if (!rp.has_tail) {
                    int32_t fti;
                    if (mb_str_eq_cstr(rp.item_name, "__mb_offset_of") &&
                        e->arg_count == 1u && e->callee->type_arg_count == 1u &&
                        e->args[0]->kind == MB_EXPR_STR) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        e->rt_method = MB_RT_MEM_OFFSET_OF;
                        e->rt_extra_ty = targ;
                        e->rt_field_name = e->args[0]->str_val;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.item_name, "from_fn") && e->arg_count == 1u) {
                        bool is_array_from_fn = false;
                        if (e->args[0]->kind == MB_EXPR_CLOSURE && e->args[0]->closure_param_count == 1u) {
                            is_array_from_fn = true;
                        } else if (e->callee->path_seg_count >= 2u &&
                                   mb_str_eq_cstr(e->callee->path_segs[e->callee->path_seg_count - 2u], "array")) {
                            is_array_from_fn = true;
                        }
                        if (is_array_from_fn) {
                            MbType *ft = resolve_expr(r, e->args[0], NULL);
                            MbType *us_t = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                            MbType *el_t;
                            uint64_t arr_n = 0u;
                            if (ft == NULL || ft->closure_id < 0) {
                                r_error(r, e->args[0]->span, "array::from_fn requires a 1-arg closure");
                                return NULL;
                            }
                            if (!synthesize_closure_fn(r, ft->closure_id, &us_t, 1u)) {
                                return NULL;
                            }
                            el_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                            if (expected != NULL && expected->kind == MB_TY_ARRAY) {
                                arr_n = expected->array_len;
                            } else {
                                size_t sn = 0u;
                                if (is_simd_struct_ty(r, el_t, NULL, &sn)) {
                                    arr_n = (uint64_t)sn;
                                } else if (r->cur_fn != NULL && r->cur_fn->ret_ty != NULL &&
                                           r->cur_fn->ret_ty->kind == MB_TY_ARRAY) {
                                    arr_n = r->cur_fn->ret_ty->array_len;
                                }
                            }
                            if (arr_n == 0u) { arr_n = 1u; }
                            e->rt_method = MB_RT_ARRAY_FROM_FN;
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                            e->resolved_array_len = arr_n;
                            e->resolved_ty = make_array_ty(r, el_t, arr_n, e->span);
                            return e->resolved_ty;
                        }
                        {
                            MbType *ft = resolve_expr(r, e->args[0], NULL);
                            if (ft == NULL || ft->closure_id < 0) {
                                r_error(r, e->args[0]->span, "iter::from_fn requires a closure argument");
                                return NULL;
                            }
                            if (!synthesize_closure_fn(r, ft->closure_id, NULL, 0u)) {
                                return NULL;
                            }
                            e->rt_method = MB_RT_ITER_FROM_FN;
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                            e->resolved_ty = ft;
                            return ft;
                        }
                    }
                    if (mb_str_eq_cstr(rp.item_name, "type_name") && e->arg_count == 0u &&
                        e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        e->kind = MB_EXPR_STR;
                        e->str_val = type_canonical_name(r, targ);
                        e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.item_name, "needs_drop") && e->arg_count == 0u &&
                        e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        bool nd = false;
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        if (targ->kind == MB_TY_NAMED) {
                            nd = (find_or_instantiate_method(r, targ, mb_str_from_cstr("drop"), NULL, 0u, e->span) >= 0);
                        }
                        e->kind = MB_EXPR_BOOL;
                        e->bool_val = nd;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.item_name, "size_of") || mb_str_eq_cstr(rp.item_name, "align_of")) &&
                        e->arg_count == 0u && e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(rp.item_name, "size_of") ? MB_RT_MEM_SIZE_OF : MB_RT_MEM_ALIGN_OF;
                        e->rt_extra_ty = targ;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    fti = find_fn_tmpl_in(r, rp.mod_id, rp.item_name);
                    if (fti < 0) { fti = find_fn_tmpl_in(r, 0, rp.item_name); }
                    if (fti >= 0) {
                        return resolve_fn_tmpl_call(r, e, fti, e->callee->type_args, e->callee->type_arg_count, expected);
                    }
                    if (mb_str_eq_cstr(rp.item_name, "spin_loop") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_HINT_SPIN_LOOP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.item_name, "black_box") && e->arg_count == 1u) {
                        MbType *vt = resolve_expr(r, e->args[0], expected);
                        if (vt == NULL) { return NULL; }
                        e->rt_method = MB_RT_INT_TO_LE_METH;
                        e->resolved_ty = vt;
                        return vt;
                    }
                    if ((mb_str_eq_cstr(rp.item_name, "fence") || mb_str_eq_cstr(rp.item_name, "compiler_fence")) &&
                        e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_HINT_SPIN_LOOP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.item_name, "from_u32") && e->arg_count == 1u) {
                        MbType *ch_t = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                        MbStr opt_name;
                        int32_t opt_ei;
                        if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_U32, e->span)) == NULL) { return NULL; }
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &ch_t, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_CHAR_FROM_U32;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.item_name, "from_utf8") ||
                         mb_str_eq_cstr(rp.item_name, "from_utf8_unchecked") ||
                         mb_str_eq_cstr(rp.item_name, "from_utf8_unchecked_mut")) &&
                        e->arg_count == 1u) {
                        bool is_mut_u = mb_str_eq_cstr(rp.item_name, "from_utf8_unchecked_mut");
                        MbType *u8_sl = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), is_mut_u, e->span);
                        MbType *str_t = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), is_mut_u, e->span);
                        if (resolve_expr(r, e->args[0], u8_sl) == NULL) { return NULL; }
                        if (mb_str_eq_cstr(rp.item_name, "from_utf8_unchecked") || is_mut_u) {
                            e->rt_method = MB_RT_STR_FROM_UTF8_UNCHECKED;
                            e->resolved_ty = str_t;
                            return e->resolved_ty;
                        } else {
                            MbType *args2[2];
                            MbStr cname;
                            int32_t res_ei;
                            int32_t ue_si = find_concrete_struct(r, mb_str_from_cstr("MbUtf8Error"));
                            args2[0] = str_t;
                            args2[1] = (ue_si >= 0) ? make_named_ty(r, mb_str_from_cstr("MbUtf8Error"), ue_si, false, false, e->span)
                                                    : make_prim_ty(r, MB_PRIM_UNIT, e->span);
                            res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                      args2, 2u, e->span, &cname);
                            if (res_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_STR_FROM_UTF8;
                            e->resolved_enum_idx = res_ei;
                            e->resolved_ty = make_named_ty(r, cname, res_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    /* Generic / path tuple struct constructor: `Ctrl::<INDEX_SLOTS>(v)` */
                    {
                        int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                        if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                        if (sti >= 0) {
                            MbItem *st_tmpl = get_struct_tmpl(r, (size_t)sti)->item;
                            if (st_tmpl->is_tuple_struct && e->arg_count == st_tmpl->field_count) {
                                MbStr cname;
                                int32_t csi = -1;
                                MbType **targs = NULL;
                                size_t tc = e->callee->type_arg_count;
                                size_t i;
                                if (tc > 0u) {
                                    targs = (MbType **)mb_arena_alloc_array(r->arena, tc, sizeof(MbType *), 8u);
                                    for (i = 0u; i < tc; i += 1u) {
                                        targs[i] = mb_clone_type_subst(r->arena, e->callee->type_args[i], NULL);
                                        if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                                    }
                                    csi = instantiate_struct(r, sti, targs, tc, e->span, &cname);
                                } else {
                                    csi = instantiate_struct(r, sti, NULL, 0u, e->span, &cname);
                                }
                                if (csi >= 0) {
                                    MbItem *conc_st = get_struct(r, (size_t)csi);
                                    e->kind = MB_EXPR_STRUCT_LIT;
                                    e->path_segs = (MbStr *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbStr), 8u);
                                    e->path_segs[0] = cname;
                                    e->path_seg_count = 1u;
                                    e->field_count = e->arg_count;
                                    e->fields = (MbFieldInit *)mb_arena_alloc_array(r->arena, e->arg_count, sizeof(MbFieldInit), 8u);
                                    for (i = 0u; i < e->arg_count; i += 1u) {
                                        MbType *at = resolve_expr(r, e->args[i], conc_st->fields[i].ty);
                                        if (at == NULL || !mb_type_compat(conc_st->fields[i].ty, at)) {
                                            r_error(r, e->args[i]->span, "tuple struct argument type mismatch");
                                            return NULL;
                                        }
                                        e->fields[i].name = conc_st->fields[i].name;
                                        e->fields[i].span = e->args[i]->span;
                                        e->fields[i].value = e->args[i];
                                    }
                                    e->resolved_struct_idx = csi;
                                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                                    return e->resolved_ty;
                                }
                            }
                        }
                    }
                    r_error_sym(r, e->span, "undefined function", rp.item_name);
                    return NULL;
                }

                /* Qualified `<[u8; N]>::try_from(slice)` -> `Result<[u8; N], ()>` */
                if (e->callee->cast_ty != NULL && e->callee->cast_ty->kind == MB_TY_ARRAY &&
                    mb_str_eq_cstr(rp.tail_name, "try_from") && e->arg_count == 1u) {
                    MbType *arr_ty = mb_clone_type_subst(r->arena, e->callee->cast_ty, NULL);
                    MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    MbType *args2[2];
                    MbStr cname;
                    int32_t res_ei;
                    if (!resolve_type(r, arr_ty, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    if (resolve_expr(r, e->args[0], make_slice_ty(r, arr_ty->inner, false, e->span)) == NULL) {
                        return NULL;
                    }
                    args2[0] = arr_ty;
                    args2[1] = unit_t;
                    res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                              args2, 2u, e->span, &cname);
                    if (res_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_ARRAY_TRY_FROM;
                    e->resolved_enum_idx = res_ei;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_ty = make_named_ty(r, cname, res_ei, true, false, e->span);
                    return e->resolved_ty;
                }

                /* Built-in MbBumpAlloc::new() */
                if (mb_str_eq_cstr(rp.item_name, "MbBumpAlloc") && mb_str_eq_cstr(rp.tail_name, "new")) {
                    if (e->arg_count != 0u) {
                        r_error(r, e->span, "MbBumpAlloc::new() takes 0 arguments");
                        return NULL;
                    }
                    e->rt_method = MB_RT_BUMP_NEW;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbBumpAlloc"), -2, false, true, e->span);
                    return e->resolved_ty;
                }

                /* Built-in core::ptr::* & core::mem::* & core::alloc::Layout & core::time::Duration & Cell/NonNull/MaybeUninit/Atomic */
                if (mb_str_eq_cstr(rp.item_name, "any") && mb_str_eq_cstr(rp.tail_name, "type_name") &&
                    e->arg_count == 0u && e->callee->type_arg_count == 1u) {
                    MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                    if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    e->kind = MB_EXPR_STR;
                    e->str_val = type_canonical_name(r, targ);
                    e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "ptr")) {
                    if ((mb_str_eq_cstr(rp.tail_name, "from_ref") || mb_str_eq_cstr(rp.tail_name, "from_mut")) &&
                        e->arg_count == 1u) {
                        bool is_m = mb_str_eq_cstr(rp.tail_name, "from_mut");
                        MbType *at = resolve_expr(r, e->args[0], NULL);
                        if (at == NULL) { return NULL; }
                        e->rt_method = MB_RT_PTR_FROM_REF;
                        if (at->kind == MB_TY_REF && at->inner != NULL) {
                            e->resolved_ty = make_raw_ptr_ty(r, at->inner, is_m, e->span);
                        } else if (at->kind == MB_TY_SLICE) {
                            e->resolved_ty = make_raw_ptr_ty(r, at, is_m, e->span);
                        } else {
                            e->resolved_ty = make_raw_ptr_ty(r, at, is_m, e->span);
                        }
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "read_unaligned") || mb_str_eq_cstr(rp.tail_name, "read")) &&
                        e->arg_count == 1u) {
                        MbType *pt = resolve_expr(r, e->args[0], NULL);
                        if (pt == NULL || pt->kind != MB_TY_RAW_PTR) {
                            r_error(r, e->span, "ptr::read requires a raw pointer");
                            return NULL;
                        }
                        e->rt_method = MB_RT_PTR_READ_UNALIGNED;
                        e->resolved_ty = pt->inner;
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "write_unaligned") || mb_str_eq_cstr(rp.tail_name, "write")) &&
                        e->arg_count == 2u) {
                        MbType *pt = resolve_expr(r, e->args[0], NULL);
                        if (pt == NULL || pt->kind != MB_TY_RAW_PTR) {
                            r_error(r, e->span, "ptr::write requires a raw pointer");
                            return NULL;
                        }
                        if (resolve_expr(r, e->args[1], pt->inner) == NULL) { return NULL; }
                        e->rt_method = MB_RT_PTR_WRITE_UNALIGNED;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "null") || mb_str_eq_cstr(rp.tail_name, "null_mut")) && e->arg_count == 0u) {
                        bool is_mut = mb_str_eq_cstr(rp.tail_name, "null_mut");
                        MbType *inner = NULL;
                        if (e->callee->type_arg_count == 1u) {
                            inner = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                            if (!resolve_type(r, inner, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        } else if (expected != NULL && expected->kind == MB_TY_RAW_PTR) {
                            inner = expected->inner;
                        } else {
                            inner = make_prim_ty(r, MB_PRIM_U8, e->span);
                        }
                        e->rt_method = is_mut ? MB_RT_PTR_NULL_MUT : MB_RT_PTR_NULL;
                        e->resolved_ty = make_raw_ptr_ty(r, inner, is_mut, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "copy_nonoverlapping") || mb_str_eq_cstr(rp.tail_name, "copy")) &&
                        e->arg_count == 3u) {
                        MbType *usize_t = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        if (resolve_expr(r, e->args[0], NULL) == NULL ||
                            resolve_expr(r, e->args[1], NULL) == NULL ||
                            resolve_expr(r, e->args[2], usize_t) == NULL) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(rp.tail_name, "copy")
                                           ? MB_RT_PTR_COPY
                                           : MB_RT_PTR_COPY_NONOVERLAPPING;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "write_bytes") && e->arg_count == 3u) {
                        MbType *u8_t = make_prim_ty(r, MB_PRIM_U8, e->span);
                        MbType *usize_t = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        if (resolve_expr(r, e->args[0], NULL) == NULL ||
                            resolve_expr(r, e->args[1], u8_t) == NULL ||
                            resolve_expr(r, e->args[2], usize_t) == NULL) { return NULL; }
                        e->rt_method = MB_RT_PTR_WRITE_BYTES;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "drop_in_place") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_MEM_DROP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "eq") || mb_str_eq_cstr(rp.tail_name, "addr_eq")) &&
                        e->arg_count == 2u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL ||
                            resolve_expr(r, e->args[1], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_PTR_EQ;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "from_raw_parts") ||
                         mb_str_eq_cstr(rp.tail_name, "from_raw_parts_mut")) &&
                        e->arg_count == 2u && e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        bool is_mut = mb_str_eq_cstr(rp.tail_name, "from_raw_parts_mut");
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        if (resolve_expr(r, e->args[0], NULL) == NULL ||
                            resolve_expr(r, e->args[1], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_PTR_FROM_RAW_PARTS;
                        e->resolved_ty = make_raw_ptr_ty(r, targ, is_mut, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "slice_from_raw_parts") ||
                         mb_str_eq_cstr(rp.tail_name, "slice_from_raw_parts_mut")) &&
                        e->arg_count == 2u) {
                        MbType *pt = resolve_expr(r, e->args[0], NULL);
                        MbType *usize_t = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        bool is_mut = mb_str_eq_cstr(rp.tail_name, "slice_from_raw_parts_mut");
                        if (pt == NULL || pt->kind != MB_TY_RAW_PTR ||
                            resolve_expr(r, e->args[1], usize_t) == NULL) { return NULL; }
                        e->rt_method = MB_RT_SLICE_FROM_RAW_PARTS;
                        e->resolved_ty = make_slice_ty(r, pt->inner, is_mut, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "slice") &&
                    (mb_str_eq_cstr(rp.tail_name, "from_raw_parts") ||
                     mb_str_eq_cstr(rp.tail_name, "from_raw_parts_mut")) &&
                    e->arg_count == 2u) {
                    MbType *pt = resolve_expr(r, e->args[0], NULL);
                    MbType *usize_t = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    bool is_mut = mb_str_eq_cstr(rp.tail_name, "from_raw_parts_mut");
                    if (pt == NULL || pt->kind != MB_TY_RAW_PTR ||
                        resolve_expr(r, e->args[1], usize_t) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_FROM_RAW_PARTS;
                    e->resolved_ty = make_slice_ty(r, pt->inner, is_mut, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "mem")) {
                    if ((mb_str_eq_cstr(rp.tail_name, "size_of") || mb_str_eq_cstr(rp.tail_name, "align_of")) &&
                        e->arg_count == 0u && e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(rp.tail_name, "size_of") ? MB_RT_MEM_SIZE_OF : MB_RT_MEM_ALIGN_OF;
                        e->rt_extra_ty = targ;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "needs_drop") && e->arg_count == 0u &&
                        e->callee->type_arg_count == 1u) {
                        MbType *targ = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        bool nd = false;
                        if (!resolve_type(r, targ, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        if (targ->kind == MB_TY_NAMED) {
                            nd = (find_or_instantiate_method(r, targ, mb_str_from_cstr("drop"), NULL, 0u, e->span) >= 0);
                        }
                        e->kind = MB_EXPR_BOOL;
                        e->bool_val = nd;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "swap") && e->arg_count == 2u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL ||
                            resolve_expr(r, e->args[1], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_MEM_SWAP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "replace") && e->arg_count == 2u) {
                        MbType *dt = resolve_expr(r, e->args[0], NULL);
                        if (dt == NULL || dt->kind != MB_TY_REF) { return NULL; }
                        if (resolve_expr(r, e->args[1], dt->inner) == NULL) { return NULL; }
                        e->rt_method = MB_RT_MEM_REPLACE;
                        e->resolved_ty = dt->inner;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "take") && e->arg_count == 1u) {
                        MbType *dt = resolve_expr(r, e->args[0], NULL);
                        if (dt == NULL || dt->kind != MB_TY_REF) { return NULL; }
                        e->rt_method = MB_RT_MEM_TAKE;
                        e->resolved_ty = dt->inner;
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "forget") || mb_str_eq_cstr(rp.tail_name, "drop")) && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(rp.tail_name, "forget") ? MB_RT_MEM_FORGET : MB_RT_MEM_DROP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "atomic") &&
                    (mb_str_eq_cstr(rp.tail_name, "fence") || mb_str_eq_cstr(rp.tail_name, "compiler_fence")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    e->rt_method = MB_RT_HINT_SPIN_LOOP;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "hint")) {
                    if (mb_str_eq_cstr(rp.tail_name, "spin_loop") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_HINT_SPIN_LOOP;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "black_box") && e->arg_count == 1u) {
                        MbType *vt = resolve_expr(r, e->args[0], expected);
                        if (vt == NULL) { return NULL; }
                        e->rt_method = MB_RT_INT_TO_LE_METH;
                        e->resolved_ty = vt;
                        return vt;
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "str") && e->arg_count == 1u &&
                    (mb_str_eq_cstr(rp.tail_name, "from_utf8") ||
                     mb_str_eq_cstr(rp.tail_name, "from_utf8_unchecked") ||
                     mb_str_eq_cstr(rp.tail_name, "from_utf8_unchecked_mut"))) {
                    bool is_mut_u = mb_str_eq_cstr(rp.tail_name, "from_utf8_unchecked_mut");
                    MbType *u8_sl = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), is_mut_u, e->span);
                    MbType *str_t = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), is_mut_u, e->span);
                    if (resolve_expr(r, e->args[0], u8_sl) == NULL) { return NULL; }
                    if (mb_str_eq_cstr(rp.tail_name, "from_utf8_unchecked") || is_mut_u) {
                        e->rt_method = MB_RT_STR_FROM_UTF8_UNCHECKED;
                        e->resolved_ty = str_t;
                        return e->resolved_ty;
                    } else {
                        MbType *args2[2];
                        MbStr cname;
                        int32_t res_ei;
                        int32_t ue_si = find_concrete_struct(r, mb_str_from_cstr("MbUtf8Error"));
                        args2[0] = str_t;
                        args2[1] = (ue_si >= 0) ? make_named_ty(r, mb_str_from_cstr("MbUtf8Error"), ue_si, false, false, e->span)
                                                : make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  args2, 2u, e->span, &cname);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_STR_FROM_UTF8;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_ty = make_named_ty(r, cname, res_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (rp.item_name.len >= 7u && memcmp(rp.item_name.ptr, "NonZero", 7u) == 0 &&
                    (mb_str_eq_cstr(rp.tail_name, "new") || mb_str_eq_cstr(rp.tail_name, "new_unchecked")) &&
                    e->arg_count == 1u) {
                    int32_t cs = find_concrete_struct(r, rp.item_name);
                    if (cs >= 0) {
                        const MbItem *nst = get_struct(r, (size_t)cs);
                        MbType *nz_ty = make_named_ty(r, nst->name, cs, false, false, e->span);
                        if (nst->field_count == 1u && resolve_expr(r, e->args[0], nst->fields[0].ty) != NULL) {
                            if (mb_str_eq_cstr(rp.tail_name, "new_unchecked")) {
                                e->rt_method = MB_RT_NONZERO_NEW_UNCHECKED;
                                e->resolved_struct_idx = cs;
                                e->resolved_ty = nz_ty;
                                return nz_ty;
                            } else {
                                MbStr opt_name;
                                int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                                  &nz_ty, 1u, e->span, &opt_name);
                                if (opt_ei < 0) { return NULL; }
                                e->rt_method = MB_RT_NONZERO_NEW;
                                e->resolved_struct_idx = cs;
                                e->resolved_enum_idx = opt_ei;
                                e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "Duration") && e->arg_count == 1u &&
                    (mb_str_eq_cstr(rp.tail_name, "from_nanos") || mb_str_eq_cstr(rp.tail_name, "from_secs"))) {
                    MbType *u64_t = make_prim_ty(r, MB_PRIM_U64, e->span);
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbDuration"));
                    if (resolve_expr(r, e->args[0], u64_t) == NULL || cs < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(rp.tail_name, "from_nanos") ? MB_RT_DUR_FROM_NANOS : MB_RT_DUR_FROM_SECS;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbDuration"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "Duration") && e->arg_count == 2u &&
                    mb_str_eq_cstr(rp.tail_name, "new")) {
                    MbType *u64_t = make_prim_ty(r, MB_PRIM_U64, e->span);
                    MbType *u32_t = make_prim_ty(r, MB_PRIM_U32, e->span);
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbDuration"));
                    if (resolve_expr(r, e->args[0], u64_t) == NULL ||
                        resolve_expr(r, e->args[1], u32_t) == NULL || cs < 0) { return NULL; }
                    e->rt_method = MB_RT_DUR_NEW;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbDuration"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "Ord") && e->arg_count == 2u &&
                    (mb_str_eq_cstr(rp.tail_name, "min") || mb_str_eq_cstr(rp.tail_name, "max"))) {
                    MbType *t0 = resolve_expr(r, e->args[0], expected);
                    MbType *t1;
                    if (t0 == NULL) { return NULL; }
                    t1 = resolve_expr(r, e->args[1], t0);
                    if (t1 == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(rp.tail_name, "min") ? MB_RT_ORD_MIN : MB_RT_ORD_MAX;
                    e->resolved_ty = t0;
                    return t0;
                }
                if (mb_str_eq_cstr(rp.item_name, "Layout") && e->arg_count == 1u &&
                    mb_str_eq_cstr(rp.tail_name, "array") && e->callee->type_arg_count == 1u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbLayout"));
                    MbType *t0 = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                    MbType *args2[2];
                    MbStr rname;
                    int32_t rei;
                    if (cs < 0 || !resolve_type(r, t0, r->cur_mod_id, r->cur_self_ty) ||
                        resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    args2[0] = make_named_ty(r, mb_str_from_cstr("MbLayout"), cs, false, false, e->span);
                    args2[1] = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    rei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                           args2, 2u, e->span, &rname);
                    if (rei < 0) { return NULL; }
                    e->rt_method = MB_RT_LAYOUT_ARRAY;
                    e->rt_extra_ty = t0;
                    e->resolved_enum_idx = rei;
                    e->resolved_ty = make_named_ty(r, rname, rei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "Layout") && e->arg_count == 0u &&
                    mb_str_eq_cstr(rp.tail_name, "new") && e->callee->type_arg_count == 1u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbLayout"));
                    MbType *t0 = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                    if (cs < 0 || !resolve_type(r, t0, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    e->rt_method = MB_RT_LAYOUT_NEW;
                    e->rt_extra_ty = t0;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbLayout"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "Layout") && e->arg_count == 2u &&
                    (mb_str_eq_cstr(rp.tail_name, "from_size_align_unchecked") || mb_str_eq_cstr(rp.tail_name, "from_size_align"))) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbLayout"));
                    if (resolve_expr(r, e->args[0], us) == NULL || resolve_expr(r, e->args[1], us) == NULL || cs < 0) { return NULL; }
                    e->rt_method = MB_RT_LAYOUT_FROM_SIZE_ALIGN;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbLayout"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(rp.item_name, "AtomicU8") || mb_str_eq_cstr(rp.item_name, "AtomicU16") ||
                     mb_str_eq_cstr(rp.item_name, "AtomicU32") || mb_str_eq_cstr(rp.item_name, "AtomicU64") ||
                     mb_str_eq_cstr(rp.item_name, "AtomicI32") || mb_str_eq_cstr(rp.item_name, "AtomicI64") ||
                     mb_str_eq_cstr(rp.item_name, "AtomicUsize") || mb_str_eq_cstr(rp.item_name, "AtomicIsize") ||
                     mb_str_eq_cstr(rp.item_name, "AtomicBool") ||
                     mb_str_eq_cstr(rp.item_name, "AtomicPtr")) &&
                    (mb_str_eq_cstr(rp.tail_name, "new") || mb_str_eq_cstr(rp.tail_name, "from_ptr")) &&
                    e->arg_count == 1u) {
                    bool is_aptr = mb_str_eq_cstr(rp.item_name, "AtomicPtr");
                    MbPrimKind pk = mb_str_eq_cstr(rp.item_name, "AtomicU8") ? MB_PRIM_U8 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicU16") ? MB_PRIM_U16 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicU32") ? MB_PRIM_U32 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicU64") ? MB_PRIM_U64 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicI32") ? MB_PRIM_I32 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicI64") ? MB_PRIM_I64 :
                                    mb_str_eq_cstr(rp.item_name, "AtomicUsize") ? MB_PRIM_USIZE :
                                    mb_str_eq_cstr(rp.item_name, "AtomicIsize") ? MB_PRIM_ISIZE : MB_PRIM_BOOL;
                    MbStrBuf sb;
                    MbStr mbn;
                    int32_t cs;
                    mb_strbuf_init(&sb);
                    mb_strbuf_push_cstr(&sb, "Mb");
                    mb_strbuf_push_str(&sb, rp.item_name);
                    mbn = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
                    mb_strbuf_free(&sb);
                    cs = find_concrete_struct(r, mbn);
                    if (cs < 0) { return NULL; }
                    if (mb_str_eq_cstr(rp.tail_name, "from_ptr")) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_ATOMIC_FROM_PTR;
                        e->resolved_ty = make_ref_ty(r, make_named_ty(r, mbn, cs, false, false, e->span), false, e->span);
                        return e->resolved_ty;
                    }
                    if (resolve_expr(r, e->args[0], is_aptr ? NULL : make_prim_ty(r, pk, e->span)) == NULL) {
                        return NULL;
                    }
                    e->rt_method = MB_RT_ATOMIC_NEW;
                    e->resolved_ty = make_named_ty(r, mbn, cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "iter") && mb_str_eq_cstr(rp.tail_name, "from_fn") &&
                    e->arg_count == 1u) {
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "iter::from_fn requires a closure argument");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, NULL, 0u)) {
                        return NULL;
                    }
                    e->rt_method = MB_RT_ITER_FROM_FN;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = ft;
                    return ft;
                }
                if (mb_str_eq_cstr(rp.item_name, "DropGuard")) {
                    if (mb_str_eq_cstr(rp.tail_name, "new") && e->arg_count == 2u) {
                        MbType *vt = resolve_expr(r, e->args[0], NULL);
                        MbType *ft = resolve_expr(r, e->args[1], NULL);
                        MbType *dg_args[2];
                        MbStr dname;
                        int32_t dsi;
                        if (vt == NULL || ft == NULL) { return NULL; }
                        if (ft->closure_id >= 0) {
                            if (!synthesize_closure_fn(r, ft->closure_id, &vt, 1u)) { return NULL; }
                        }
                        dg_args[0] = mb_type_is_unit(vt) ? make_prim_ty(r, MB_PRIM_U8, e->span) : vt;
                        dg_args[1] = ft;
                        dsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("DropGuard")),
                                                 dg_args, 2u, e->span, &dname);
                        if (dsi < 0) { return NULL; }
                        e->rt_method = MB_RT_DROPGUARD_NEW;
                        e->resolved_struct_idx = dsi;
                        e->resolved_ty = make_named_ty(r, dname, dsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "dismiss") && e->arg_count == 1u) {
                        MbType *gt = resolve_expr(r, e->args[0], NULL);
                        if (gt == NULL || gt->kind != MB_TY_NAMED || gt->is_enum_ty || gt->resolved_sym_idx < 0) {
                            r_error(r, e->args[0]->span, "DropGuard::dismiss requires a DropGuard value");
                            return NULL;
                        }
                        {
                            const MbItem *gst = get_struct(r, (size_t)gt->resolved_sym_idx);
                            if (gst->field_count < 1u) { return NULL; }
                            e->rt_method = MB_RT_DROPGUARD_DISMISS;
                            e->resolved_ty = gst->fields[0].ty;
                            return e->resolved_ty;
                        }
                    }
                }
                if ((mb_str_eq_cstr(rp.item_name, "Cell") || mb_str_eq_cstr(rp.item_name, "UnsafeCell") ||
                     mb_str_eq_cstr(rp.item_name, "RefCell") || mb_str_eq_cstr(rp.item_name, "ManuallyDrop") ||
                     mb_str_eq_cstr(rp.item_name, "Mutex") || mb_str_eq_cstr(rp.item_name, "RwLock")) &&
                    mb_str_eq_cstr(rp.tail_name, "new") && e->arg_count == 1u) {
                    MbType *inner_exp = NULL;
                    MbType *vt;
                    int32_t sti = find_struct_tmpl_in(r, 0, rp.item_name);
                    MbStr cname;
                    int32_t csi;
                    if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                        expected->resolved_sym_idx >= 0) {
                        const MbItem *est = get_struct(r, (size_t)expected->resolved_sym_idx);
                        if (est->field_count == 1u) {
                            inner_exp = est->fields[0].ty;
                        }
                    }
                    vt = resolve_expr(r, e->args[0], inner_exp);
                    if (vt == NULL || sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &vt, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_CELL_NEW;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "MaybeUninit") &&
                    (mb_str_eq_cstr(rp.tail_name, "uninit") || mb_str_eq_cstr(rp.tail_name, "new"))) {
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("MaybeUninit"));
                    MbType *inner = NULL;
                    MbStr cname;
                    int32_t csi;
                    if (mb_str_eq_cstr(rp.tail_name, "new") && e->arg_count == 1u) {
                        inner = resolve_expr(r, e->args[0], NULL);
                    } else if (e->callee->type_arg_count == 1u) {
                        inner = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, inner, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    } else if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                        e->rt_method = MB_RT_MAYBEUNINIT_UNINIT;
                        e->resolved_struct_idx = expected->resolved_sym_idx;
                        e->resolved_ty = expected;
                        return expected;
                    }
                    if (inner == NULL || sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(rp.tail_name, "new") ? MB_RT_MAYBEUNINIT_NEW : MB_RT_MAYBEUNINIT_UNINIT;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "OnceLock") &&
                    mb_str_eq_cstr(rp.tail_name, "new") && e->arg_count == 0u) {
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("OnceLock"));
                    MbType *inner = NULL;
                    MbStr cname;
                    int32_t csi;
                    if (e->callee->type_arg_count == 1u) {
                        inner = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (!resolve_type(r, inner, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    } else if (expected != NULL && expected->kind == MB_TY_NAMED &&
                               !expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                        e->rt_method = MB_RT_ONCELOCK_NEW;
                        e->resolved_struct_idx = expected->resolved_sym_idx;
                        e->resolved_ty = expected;
                        return expected;
                    }
                    if (inner == NULL || sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_ONCELOCK_NEW;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "NonNull") &&
                    (mb_str_eq_cstr(rp.tail_name, "new") ||
                     mb_str_eq_cstr(rp.tail_name, "new_unchecked") ||
                     mb_str_eq_cstr(rp.tail_name, "from") ||
                     mb_str_eq_cstr(rp.tail_name, "from_ref") ||
                     mb_str_eq_cstr(rp.tail_name, "from_mut") ||
                     mb_str_eq_cstr(rp.tail_name, "slice_from_raw_parts") ||
                     mb_str_eq_cstr(rp.tail_name, "dangling"))) {
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("NonNull"));
                    if (mb_str_eq_cstr(rp.tail_name, "slice_from_raw_parts") && e->arg_count == 2u) {
                        MbType *nnt = resolve_expr(r, e->args[0], NULL);
                        MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        MbType *elem_t;
                        MbType *sl_t;
                        MbStr cname;
                        int32_t csi;
                        if (nnt == NULL || nnt->kind != MB_TY_NAMED || nnt->resolved_sym_idx < 0 ||
                            resolve_expr(r, e->args[1], us) == NULL || sti < 0) { return NULL; }
                        {
                            const MbItem *nst = get_struct(r, (size_t)nnt->resolved_sym_idx);
                            if (nst->field_count < 1u || nst->fields[0].ty == NULL ||
                                nst->fields[0].ty->kind != MB_TY_RAW_PTR) { return NULL; }
                            elem_t = nst->fields[0].ty->inner;
                        }
                        sl_t = make_slice_ty(r, elem_t, false, e->span);
                        sl_t->is_unsized_slice = true;
                        csi = instantiate_struct(r, sti, &sl_t, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_NONNULL_SLICE_FROM_RAW_PARTS;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "dangling") && e->arg_count == 0u) {
                        MbType *inner = NULL;
                        MbStr cname;
                        int32_t csi;
                        if (e->callee->type_arg_count == 1u) {
                            inner = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                            if (!resolve_type(r, inner, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        } else if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                            e->rt_method = MB_RT_NONNULL_DANGLING;
                            e->resolved_struct_idx = expected->resolved_sym_idx;
                            e->resolved_ty = expected;
                            return expected;
                        }
                        if (inner == NULL || sti < 0) { return NULL; }
                        csi = instantiate_struct(r, sti, &inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_NONNULL_DANGLING;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(rp.tail_name, "new_unchecked") ||
                         mb_str_eq_cstr(rp.tail_name, "from") ||
                         mb_str_eq_cstr(rp.tail_name, "from_ref") ||
                         mb_str_eq_cstr(rp.tail_name, "from_mut")) && e->arg_count == 1u) {
                        MbType *pt = resolve_expr(r, e->args[0], NULL);
                        MbStr nn_name;
                        int32_t nn_si;
                        if (pt == NULL || (pt->kind != MB_TY_RAW_PTR && pt->kind != MB_TY_REF && pt->kind != MB_TY_SLICE) || sti < 0) { return NULL; }
                        nn_si = instantiate_struct(r, sti, &pt->inner, 1u, e->span, &nn_name);
                        if (nn_si < 0) { return NULL; }
                        e->rt_method = MB_RT_NONNULL_NEW;
                        e->resolved_struct_idx = nn_si;
                        e->resolved_enum_idx = -1;
                        e->resolved_ty = make_named_ty(r, nn_name, nn_si, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(rp.tail_name, "new") && e->arg_count == 1u) {
                        MbType *pt = resolve_expr(r, e->args[0], NULL);
                        MbStr nn_name;
                        MbStr opt_name;
                        int32_t nn_si;
                        int32_t opt_ei;
                        MbType *nn_ty;
                        if (pt == NULL || pt->kind != MB_TY_RAW_PTR || sti < 0) { return NULL; }
                        nn_si = instantiate_struct(r, sti, &pt->inner, 1u, e->span, &nn_name);
                        if (nn_si < 0) { return NULL; }
                        nn_ty = make_named_ty(r, nn_name, nn_si, false, false, e->span);
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &nn_ty, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_NONNULL_NEW;
                        e->resolved_struct_idx = nn_si;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "memchr") && mb_str_eq_cstr(rp.tail_name, "memchr") &&
                    e->arg_count == 2u) {
                    MbType *u8_t = make_prim_ty(r, MB_PRIM_U8, e->span);
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], u8_t) == NULL) { return NULL; }
                    if (resolve_expr(r, e->args[1], make_slice_ty(r, u8_t, false, e->span)) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &us, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_MEMCHR;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                /* core::simd::Simd::<T, N>::from_array / splat / from_slice / from_ne_bytes / from_le_bytes */
                {
                    bool is_simd_call = mb_str_eq_cstr(rp.item_name, "Simd");
                    MbType *simd_el = NULL;
                    size_t simd_n = 0u;
                    if (!is_simd_call) {
                        int32_t tai = find_alias_in(r, rp.mod_id, rp.item_name);
                        if (tai < 0) { tai = find_alias_in(r, 0, rp.item_name); }
                        if (tai >= 0 && get_alias(r, (size_t)tai)->item->generic_count == 0u) {
                            MbType *at = mb_clone_type_subst(r->arena, get_alias(r, (size_t)tai)->item->alias_ty, NULL);
                            if (resolve_type(r, at, get_alias(r, (size_t)tai)->mod_id, r->cur_self_ty) &&
                                is_simd_struct_ty(r, at, &simd_el, &simd_n)) {
                                is_simd_call = true;
                            }
                        }
                    }
                    if (is_simd_call && e->arg_count == 1u) {
                        if (e->callee->type_arg_count == 2u) {
                            MbType *t0 = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                            MbType *t1 = mb_clone_type_subst(r->arena, e->callee->type_args[1], NULL);
                            if (resolve_type(r, t0, r->cur_mod_id, r->cur_self_ty) &&
                                resolve_type(r, t1, r->cur_mod_id, r->cur_self_ty) &&
                                t1->kind == MB_TY_CONST_VAL) {
                                simd_el = t0;
                                simd_n = t1->array_len;
                            }
                        }
                        if (simd_el == NULL && is_simd_struct_ty(r, expected, &simd_el, &simd_n)) {
                            /* inferred from expected type */
                        }
                        if (simd_el == NULL && r->cur_fn != NULL &&
                            is_simd_struct_ty(r, r->cur_fn->ret_ty, &simd_el, &simd_n)) {
                            /* inferred from enclosing fn return type */
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "from_array")) {
                            MbType *arr_hint = (simd_el != NULL) ? make_array_ty(r, simd_el, simd_n, e->span) : NULL;
                            MbType *at = resolve_expr(r, e->args[0], arr_hint);
                            MbStr sname;
                            int32_t ssi;
                            if (at == NULL || at->kind != MB_TY_ARRAY) {
                                r_error(r, e->args[0]->span, "Simd::from_array requires an array argument");
                                return NULL;
                            }
                            ssi = ensure_simd_struct(r, at->inner, at->array_len, e->span, &sname);
                            if (ssi < 0) { return NULL; }
                            e->rt_method = MB_RT_SIMD_FROM_ARRAY;
                            e->resolved_struct_idx = ssi;
                            e->resolved_array_len = at->array_len;
                            e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "splat")) {
                            MbType *vt = resolve_expr(r, e->args[0], simd_el);
                            MbStr sname;
                            int32_t ssi;
                            if (vt == NULL) { return NULL; }
                            if (simd_el == NULL) { simd_el = vt; }
                            if (simd_n == 0u) {
                                /* Infer lane count from `&rows[lane][from..]` outer array length when inside `columns<S>` */
                                const MbExpr *a0 = e->args[0];
                                if (a0->kind == MB_EXPR_UNARY && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL && a0->lhs->resolved_ty != NULL) {
                                    const MbType *rt = a0->lhs->resolved_ty;
                                    if (rt->kind == MB_TY_REF && rt->inner != NULL) { rt = rt->inner; }
                                    if (rt->kind == MB_TY_ARRAY && rt->array_len > 0u) {
                                        simd_n = rt->array_len;
                                    }
                                }
                            }
                            if (simd_n == 0u) { simd_n = 4u; }
                            ssi = ensure_simd_struct(r, simd_el, simd_n, e->span, &sname);
                            if (ssi < 0) { return NULL; }
                            e->rt_method = MB_RT_SIMD_SPLAT;
                            e->resolved_struct_idx = ssi;
                            e->resolved_array_len = simd_n;
                            e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "from_slice")) {
                            MbType *sl_hint = (simd_el != NULL) ? make_slice_ty(r, simd_el, false, e->span) : NULL;
                            MbType *st = resolve_expr(r, e->args[0], sl_hint);
                            MbStr sname;
                            int32_t ssi;
                            if (st == NULL) { return NULL; }
                            if (simd_el == NULL) {
                                if (st->kind == MB_TY_SLICE) { simd_el = st->inner; }
                                else if (st->kind == MB_TY_REF && st->inner != NULL && st->inner->kind == MB_TY_ARRAY) {
                                    simd_el = st->inner->inner;
                                    if (simd_n == 0u) { simd_n = st->inner->array_len; }
                                } else {
                                    simd_el = make_prim_ty(r, MB_PRIM_U32, e->span);
                                }
                            }
                            if (simd_n == 0u) {
                                /* Infer lane count from `&rows[lane][from..]` outer array length when inside `columns<S>` */
                                const MbExpr *a0 = e->args[0];
                                if (a0->kind == MB_EXPR_UNARY && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL && a0->lhs->resolved_ty != NULL) {
                                    const MbType *rt = a0->lhs->resolved_ty;
                                    if (rt->kind == MB_TY_REF && rt->inner != NULL) { rt = rt->inner; }
                                    if (rt->kind == MB_TY_ARRAY && rt->array_len > 0u) {
                                        simd_n = rt->array_len;
                                    }
                                }
                            }
                            if (simd_n == 0u) { simd_n = 4u; }
                            ssi = ensure_simd_struct(r, simd_el, simd_n, e->span, &sname);
                            if (ssi < 0) { return NULL; }
                            e->rt_method = MB_RT_SIMD_FROM_SLICE;
                            e->resolved_struct_idx = ssi;
                            e->resolved_array_len = simd_n;
                            e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "from_ne_bytes") ||
                            mb_str_eq_cstr(rp.tail_name, "from_le_bytes")) {
                            MbType *bt = resolve_expr(r, e->args[0], NULL);
                            MbStr sname;
                            int32_t ssi;
                            if (bt == NULL) { return NULL; }
                            if (simd_el == NULL) { simd_el = make_prim_ty(r, MB_PRIM_U32, e->span); }
                            if (simd_n == 0u) {
                                /* Infer lane count from `&rows[lane][from..]` outer array length when inside `columns<S>` */
                                const MbExpr *a0 = e->args[0];
                                if (a0->kind == MB_EXPR_UNARY && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL) { a0 = a0->lhs; }
                                if (a0->kind == MB_EXPR_INDEX && a0->lhs != NULL && a0->lhs->resolved_ty != NULL) {
                                    const MbType *rt = a0->lhs->resolved_ty;
                                    if (rt->kind == MB_TY_REF && rt->inner != NULL) { rt = rt->inner; }
                                    if (rt->kind == MB_TY_ARRAY && rt->array_len > 0u) {
                                        simd_n = rt->array_len;
                                    }
                                }
                            }
                            if (simd_n == 0u) { simd_n = 4u; }
                            ssi = ensure_simd_struct(r, simd_el, simd_n, e->span, &sname);
                            if (ssi < 0) { return NULL; }
                            e->rt_method = mb_str_eq_cstr(rp.tail_name, "from_ne_bytes")
                                               ? MB_RT_SIMD_FROM_NE_BYTES : MB_RT_SIMD_FROM_LE_BYTES;
                            e->resolved_struct_idx = ssi;
                            e->resolved_array_len = simd_n;
                            e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                if (mb_str_eq_cstr(rp.tail_name, "swizzle") && e->arg_count == 1u) {
                    MbType *bt = resolve_expr(r, e->args[0], NULL);
                    size_t by = 0u;
                    if (bt == NULL || !is_simd_struct_ty(r, bt, NULL, NULL)) { return NULL; }
                    if (e->callee->type_arg_count >= 1u) {
                        MbType *t0 = mb_clone_type_subst(r->arena, e->callee->type_args[0], NULL);
                        if (resolve_type(r, t0, r->cur_mod_id, r->cur_self_ty) && t0->kind == MB_TY_CONST_VAL) {
                            by = t0->array_len;
                        }
                    }
                    e->rt_method = MB_RT_SIMD_SWIZZLE_BYTES;
                    e->resolved_array_len = by;
                    e->resolved_ty = bt;
                    return bt;
                }
                if (mb_str_eq_cstr(rp.item_name, "Write") &&
                    (mb_str_eq_cstr(rp.tail_name, "write_fmt") || mb_str_eq_cstr(rp.tail_name, "write_str"))) {
                    int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                    MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    MbType *args2[2];
                    MbStr cname;
                    int32_t idx;
                    size_t i;
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        if (resolve_expr(r, e->args[i], NULL) == NULL) { return NULL; }
                    }
                    args2[0] = unit_t;
                    args2[1] = unit_t;
                    idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                    if (idx < 0) { return NULL; }
                    e->rt_method = MB_RT_FMT_WRITE;
                    e->resolved_enum_idx = idx;
                    e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(rp.item_name, "f32") || mb_str_eq_cstr(rp.item_name, "f64")) &&
                    mb_str_eq_cstr(rp.tail_name, "from_bits") && e->arg_count == 1u) {
                    bool is_f64 = mb_str_eq_cstr(rp.item_name, "f64");
                    MbType *bits_t = make_prim_ty(r, is_f64 ? MB_PRIM_U64 : MB_PRIM_U32, e->span);
                    if (resolve_expr(r, e->args[0], bits_t) == NULL) { return NULL; }
                    e->rt_method = MB_RT_FLOAT_FROM_BITS;
                    e->resolved_ty = make_prim_ty(r, is_f64 ? MB_PRIM_F64 : MB_PRIM_F32, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(rp.item_name, "char") && mb_str_eq_cstr(rp.tail_name, "from_u32") &&
                    e->arg_count == 1u) {
                    MbType *ch_t = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_U32, e->span)) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &ch_t, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_CHAR_FROM_U32;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                /* Primitive associated conversions: u64::from(x), <u16>::from_le_bytes(arr), etc. */
                {
                    MbPrimKind dst_pk = MB_PRIM_NONE;
                    if (mb_str_eq_cstr(rp.item_name, "__qtype") && e->callee->cast_ty != NULL) {
                        MbType *qt = mb_clone_type_subst(r->arena, e->callee->cast_ty, NULL);
                        if (resolve_type(r, qt, r->cur_mod_id, r->cur_self_ty) && qt->kind == MB_TY_PRIM) {
                            dst_pk = qt->prim;
                        }
                    }
                    if (dst_pk == MB_PRIM_NONE) {
                        if (mb_str_eq_cstr(rp.item_name, "u8")) { dst_pk = MB_PRIM_U8; }
                        else if (mb_str_eq_cstr(rp.item_name, "u16")) { dst_pk = MB_PRIM_U16; }
                        else if (mb_str_eq_cstr(rp.item_name, "u32")) { dst_pk = MB_PRIM_U32; }
                        else if (mb_str_eq_cstr(rp.item_name, "u64")) { dst_pk = MB_PRIM_U64; }
                        else if (mb_str_eq_cstr(rp.item_name, "u128")) { dst_pk = MB_PRIM_U128; }
                        else if (mb_str_eq_cstr(rp.item_name, "usize")) { dst_pk = MB_PRIM_USIZE; }
                        else if (mb_str_eq_cstr(rp.item_name, "i8")) { dst_pk = MB_PRIM_I8; }
                        else if (mb_str_eq_cstr(rp.item_name, "i16")) { dst_pk = MB_PRIM_I16; }
                        else if (mb_str_eq_cstr(rp.item_name, "i32")) { dst_pk = MB_PRIM_I32; }
                        else if (mb_str_eq_cstr(rp.item_name, "i64")) { dst_pk = MB_PRIM_I64; }
                        else if (mb_str_eq_cstr(rp.item_name, "i128")) { dst_pk = MB_PRIM_I128; }
                        else if (mb_str_eq_cstr(rp.item_name, "isize")) { dst_pk = MB_PRIM_ISIZE; }
                        else if (mb_str_eq_cstr(rp.item_name, "f32")) { dst_pk = MB_PRIM_F32; }
                        else if (mb_str_eq_cstr(rp.item_name, "f64")) { dst_pk = MB_PRIM_F64; }
                    }
                    if (dst_pk != MB_PRIM_NONE && e->arg_count == 1u) {
                        if (mb_str_eq_cstr(rp.tail_name, "from")) {
                            if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                            e->rt_method = MB_RT_INT_FROM;
                            e->resolved_ty = make_prim_ty(r, dst_pk, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "try_from")) {
                            MbType *dst_t = make_prim_ty(r, dst_pk, e->span);
                            MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                            MbType *rargs[2];
                            MbStr rname;
                            int32_t res_ei;
                            if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                            rargs[0] = dst_t;
                            rargs[1] = unit_t;
                            res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                      rargs, 2u, e->span, &rname);
                            if (res_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_INT_TRY_FROM;
                            e->resolved_enum_idx = res_ei;
                            e->rt_extra_ty = dst_t;
                            e->resolved_ty = make_named_ty(r, rname, res_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "from_le") || mb_str_eq_cstr(rp.tail_name, "to_le")) {
                            if (resolve_expr(r, e->args[0], make_prim_ty(r, dst_pk, e->span)) == NULL) { return NULL; }
                            e->rt_method = mb_str_eq_cstr(rp.tail_name, "from_le") ? MB_RT_INT_FROM_LE : MB_RT_INT_TO_LE;
                            e->resolved_ty = make_prim_ty(r, dst_pk, e->span);
                            return e->resolved_ty;
                        }
                        if (mb_str_eq_cstr(rp.tail_name, "from_le_bytes") || mb_str_eq_cstr(rp.tail_name, "from_ne_bytes") ||
                            mb_str_eq_cstr(rp.tail_name, "from_be_bytes")) {
                            size_t nbytes = (dst_pk == MB_PRIM_U8 || dst_pk == MB_PRIM_I8) ? 1u :
                                            (dst_pk == MB_PRIM_U16 || dst_pk == MB_PRIM_I16) ? 2u :
                                            (dst_pk == MB_PRIM_U32 || dst_pk == MB_PRIM_I32) ? 4u :
                                            (dst_pk == MB_PRIM_U128 || dst_pk == MB_PRIM_I128) ? 16u : 8u;
                            MbType *exp_arr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            exp_arr->kind = MB_TY_ARRAY;
                            exp_arr->inner = make_prim_ty(r, MB_PRIM_U8, e->span);
                            exp_arr->array_len = nbytes;
                            exp_arr->span = e->span;
                            exp_arr->resolved_sym_idx = -1;
                            exp_arr->closure_id = -1;
                            exp_arr->dyn_trait_idx = -1;
                            if (resolve_expr(r, e->args[0], exp_arr) == NULL) { return NULL; }
                            e->rt_method = mb_str_eq_cstr(rp.tail_name, "from_be_bytes")
                                               ? MB_RT_INT_FROM_BE_BYTES
                                               : (mb_str_eq_cstr(rp.tail_name, "from_le_bytes")
                                                      ? MB_RT_INT_FROM_LE_BYTES
                                                      : MB_RT_INT_FROM_NE_BYTES);
                            e->resolved_ty = make_prim_ty(r, dst_pk, e->span);
                            return e->resolved_ty;
                        }
                    }
                }

                /* Enum tuple variant constructor */
                {
                    int32_t eti = find_enum_tmpl_in(r, rp.mod_id, rp.item_name);
                    if (eti < 0) { eti = find_enum_tmpl_in(r, 0, rp.item_name); }
                    if (eti >= 0 && find_enum_variant(get_enum_tmpl(r, (size_t)eti)->item, rp.tail_name) >= 0) {
                        return resolve_enum_ctor_call(r, e, eti, rp.tail_name,
                                                      e->callee->type_args, e->callee->type_arg_count, expected);
                    }
                }

                /* Trait UFCS call: `Trait::method(recv, args...)` -> `recv.method(args...)`
                 * (only when `rp.item_name` is NOT a struct/enum/type-alias in scope, e.g. `blaze_blake3::Hasher`) */
                if (e->arg_count >= 1u &&
                    find_struct_tmpl_in(r, rp.mod_id, rp.item_name) < 0 &&
                    find_enum_tmpl_in(r, rp.mod_id, rp.item_name) < 0 &&
                    find_alias_in(r, rp.mod_id, rp.item_name) < 0) {
                    int32_t tri = find_trait_in(r, rp.mod_id, rp.item_name);
                    if (tri < 0) { tri = find_trait_in(r, 0, rp.item_name); }
                    if (tri >= 0) {
                        e->kind = MB_EXPR_METHOD_CALL;
                        e->lhs = e->args[0];
                        e->name = rp.tail_name;
                        e->args = (e->arg_count > 1u) ? (e->args + 1u) : NULL;
                        e->arg_count -= 1u;
                        return resolve_expr(r, e, expected);
                    }
                }

                /* Associated function on Type (struct, enum, primitive, or Self) */
                {
                    MbType *target_ty = NULL;
                    if (mb_str_eq_cstr(rp.item_name, "__qtype") && e->cast_ty != NULL &&
                    mb_str_eq_cstr(rp.tail_name, "cmp")) {
                    MbType *qt = mb_clone_type_subst(r->arena, e->cast_ty, NULL);
                    if (resolve_type(r, qt, r->cur_mod_id, r->cur_self_ty) &&
                        qt->kind == MB_TY_PRIM && qt->prim == MB_PRIM_STR) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                        if (cs >= 0) {
                            MbType *str_ref = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                            MbType *fp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            fp->kind = MB_TY_FN_PTR;
                            fp->inner = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                            fp->type_arg_count = 2u;
                            fp->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                            fp->type_args[0] = str_ref;
                            fp->type_args[1] = str_ref;
                            fp->span = e->span;
                            fp->resolved_sym_idx = -1;
                            fp->closure_id = -1;
                            fp->dyn_trait_idx = -1;
                            e->rt_method = MB_RT_STR_CMP;
                            e->resolved_ty = fp;
                            return fp;
                        }
                    }
                }
                if (mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL) {
                        target_ty = r->cur_self_ty;
                    } else {
                        /* Check primitive type name like `i64::zero()` */
                        MbType *probe = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        probe->span = e->callee->span;
                        probe->resolved_sym_idx = -1;
                        probe->closure_id = -1;
                        if (mb_str_eq_cstr(rp.item_name, "i64")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_I64; }
                        else if (mb_str_eq_cstr(rp.item_name, "u64")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_U64; }
                        else if (mb_str_eq_cstr(rp.item_name, "i32")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_I32; }
                        else if (mb_str_eq_cstr(rp.item_name, "u32")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_U32; }
                        else if (mb_str_eq_cstr(rp.item_name, "i16")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_I16; }
                        else if (mb_str_eq_cstr(rp.item_name, "u16")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_U16; }
                        else if (mb_str_eq_cstr(rp.item_name, "i8")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_I8; }
                        else if (mb_str_eq_cstr(rp.item_name, "u8")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_U8; }
                        else if (mb_str_eq_cstr(rp.item_name, "u128")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_U128; }
                        else if (mb_str_eq_cstr(rp.item_name, "i128")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_I128; }
                        else if (mb_str_eq_cstr(rp.item_name, "usize")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_USIZE; }
                        else if (mb_str_eq_cstr(rp.item_name, "isize")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_ISIZE; }
                        else if (mb_str_eq_cstr(rp.item_name, "f32")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_F32; }
                        else if (mb_str_eq_cstr(rp.item_name, "f64")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_F64; }
                        else if (mb_str_eq_cstr(rp.item_name, "char")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_CHAR; }
                        else if (mb_str_eq_cstr(rp.item_name, "bool")) { probe->kind = MB_TY_PRIM; probe->prim = MB_PRIM_BOOL; }
                        else {
                            probe->kind = MB_TY_NAMED;
                            probe->name = rp.item_name;
                            probe->type_args = e->callee->type_args;
                            probe->type_arg_count = e->callee->type_arg_count;
                            /* If generic struct or generic type alias with no turbofish, try inferring from expected type (including Result/Option payload) or call arguments */
                            if (probe->type_arg_count == 0u) {
                                int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                                int32_t tai = find_alias_in(r, rp.mod_id, rp.item_name);
                                if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                                if (tai < 0) { tai = find_alias_in(r, 0, rp.item_name); }
                                if (expected != NULL && expected->kind == MB_TY_NAMED) {
                                    MbType *cand_exp = expected;
                                    if (cand_exp->is_enum_ty && cand_exp->resolved_sym_idx >= 0) {
                                        MbItem *een = get_enum(r, (size_t)cand_exp->resolved_sym_idx);
                                        int32_t ok_vi = een->is_result_enum
                                                            ? find_enum_variant(een, mb_str_from_cstr("Ok"))
                                                            : (een->is_option_enum
                                                                   ? find_enum_variant(een, mb_str_from_cstr("Some"))
                                                                   : -1);
                                        if (ok_vi >= 0 && een->variants[ok_vi].tuple_count == 1u &&
                                            een->variants[ok_vi].tuple_tys[0] != NULL &&
                                            een->variants[ok_vi].tuple_tys[0]->kind == MB_TY_NAMED) {
                                            cand_exp = een->variants[ok_vi].tuple_tys[0];
                                        }
                                    }
                                    if ((sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->generic_count > 0u) ||
                                        (tai >= 0 && get_alias(r, (size_t)tai)->item->generic_count > 0u)) {
                                        probe = cand_exp;
                                    }
                                } else if (e->arg_count > 0u &&
                                           ((sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->generic_count > 0u) ||
                                            (tai >= 0 && get_alias(r, (size_t)tai)->item->generic_count > 0u))) {
                                    /* Infer type args on `GenericStruct::fn(args)` or `GenericAlias::fn(args)` from call arguments */
                                    MbItem *al = (tai >= 0) ? get_alias(r, (size_t)tai)->item : NULL;
                                    MbStr target_base_name = (al != NULL && al->alias_ty != NULL && al->alias_ty->kind == MB_TY_NAMED)
                                                                 ? al->alias_ty->name
                                                                 : rp.item_name;
                                    size_t ii;
                                    for (ii = 0u; ii < r->impls.len; ii += 1u) {
                                        MbImplRec *ir = get_impl(r, ii);
                                        MbItem *imp = ir->item;
                                        MbItem *m = NULL;
                                        size_t mj;
                                        if (imp->impl_target_ty == NULL || imp->impl_target_ty->kind != MB_TY_NAMED) {
                                            continue;
                                        }
                                        if (!mb_str_eq(imp->impl_target_ty->name, target_base_name) &&
                                            !mb_str_eq(imp->impl_target_ty->name, rp.item_name)) {
                                            continue;
                                        }
                                        for (mj = 0u; mj < imp->method_count; mj += 1u) {
                                            if (mb_str_eq(imp->methods[mj]->name, rp.tail_name) &&
                                                imp->methods[mj]->self_kind == MB_SELF_NONE &&
                                                imp->methods[mj]->param_count == e->arg_count) {
                                                m = imp->methods[mj];
                                                break;
                                            }
                                        }
                                        if (m == NULL) { continue; }
                                        {
                                            size_t gc = (al != NULL) ? al->generic_count : imp->generic_count;
                                            MbGenericParam *gps = (al != NULL) ? al->generics : imp->generics;
                                            MbType **inferred = (MbType **)mb_arena_alloc_array(r->arena, gc > 0u ? gc : 1u, sizeof(MbType *), 8u);
                                            size_t a;
                                            bool all_ok = true;
                                            for (a = 0u; a < e->arg_count; a += 1u) {
                                                MbType *at = resolve_expr(r, e->args[a], NULL);
                                                if (at == NULL) { return NULL; }
                                                (void)unify_type_pattern(r, m->params[a].ty, at, gps, gc, inferred, ir->mod_id);
                                            }
                                            for (a = 0u; a < gc; a += 1u) {
                                                if (inferred[a] == NULL) { all_ok = false; break; }
                                            }
                                            if (all_ok && gc > 0u) {
                                                probe->type_args = inferred;
                                                probe->type_arg_count = gc;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if (probe->type_arg_count == 0u && probe->resolved_sym_idx < 0 &&
                                    sti >= 0 && get_struct_tmpl(r, (size_t)sti)->item->generic_count > 0u &&
                                    r->cur_self_ty != NULL && r->cur_self_ty->kind == MB_TY_NAMED &&
                                    !r->cur_self_ty->is_enum_ty && r->cur_self_ty->resolved_sym_idx >= 0) {
                                    MbStr base_cn = get_struct_tmpl(r, (size_t)sti)->c_name;
                                    const MbItem *self_st = get_struct(r, (size_t)r->cur_self_ty->resolved_sym_idx);
                                    size_t fi_k;
                                    for (fi_k = 0u; fi_k < self_st->field_count; fi_k += 1u) {
                                        MbType *fty = self_st->fields[fi_k].ty;
                                        if (fty != NULL && fty->kind == MB_TY_NAMED && !fty->is_enum_ty &&
                                            fty->name.len > base_cn.len + 2u &&
                                            memcmp(fty->name.ptr, base_cn.ptr, base_cn.len) == 0 &&
                                            fty->name.ptr[base_cn.len] == '_' &&
                                            fty->name.ptr[base_cn.len + 1u] == '_') {
                                            probe = fty;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if (resolve_type(r, probe, rp.mod_id, r->cur_self_ty)) {
                            target_ty = probe;
                        }
                    }

                    if (target_ty != NULL) {
                        int32_t fi = -1;
                        /* Infer generic method type arguments for associated functions like Finder::new<N>(needle: &N) */
                        {
                            size_t ii;
                            for (ii = 0u; ii < r->impls.len && fi < 0; ii += 1u) {
                                MbImplRec *ir = get_impl(r, ii);
                                MbItem *imp = ir->item;
                                MbItem *m = NULL;
                                size_t mj;
                                for (mj = 0u; mj < imp->method_count; mj += 1u) {
                                    if (mb_str_eq(imp->methods[mj]->name, rp.tail_name) &&
                                        imp->methods[mj]->self_kind == MB_SELF_NONE &&
                                        imp->methods[mj]->generic_count > 0u) {
                                        m = imp->methods[mj];
                                        break;
                                    }
                                }
                                if (m == NULL || e->arg_count != m->param_count) { continue; }
                                if (imp->generic_count == 0u) {
                                    MbType *rt = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                                    if (!resolve_type(r, rt, ir->mod_id, NULL) || !mb_type_eq(rt, target_ty)) {
                                        continue;
                                    }
                                } else {
                                    MbType **ib = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
                                    if (!unify_type_pattern(r, imp->impl_target_ty, target_ty,
                                                            imp->generics, imp->generic_count, ib, ir->mod_id)) {
                                        continue;
                                    }
                                }
                                {
                                    MbType **inferred = (MbType **)mb_arena_alloc_array(
                                        r->arena, m->generic_count, sizeof(MbType *), 8u);
                                    size_t a;
                                    bool all_ok = true;
                                    for (a = 0u; a < e->arg_count; a += 1u) {
                                        MbType *at = resolve_expr(r, e->args[a], NULL);
                                        if (at == NULL) { return NULL; }
                                        (void)unify_type_pattern(r, m->params[a].ty, at,
                                                                 m->generics, m->generic_count, inferred, ir->mod_id);
                                    }
                                    if (expected != NULL && m->ret_ty != NULL) {
                                    (void)unify_type_pattern(r, m->ret_ty, expected,
                                                             m->generics, m->generic_count, inferred, ir->mod_id);
                                }
                                for (a = 0u; a < m->generic_count; a += 1u) {
                                        if (inferred[a] == NULL) { all_ok = false; break; }
                                    }
                                    if (all_ok) {
                                        fi = find_or_instantiate_method(r, target_ty, rp.tail_name,
                                                                        inferred, m->generic_count, e->span);
                                    }
                                    break;
                                }
                            }
                        }
                        if (fi < 0) {
                            fi = find_or_instantiate_method(r, target_ty, rp.tail_name, NULL, 0u, e->span);
                        }
                        if (fi >= 0) {
                            const MbItem *fn = get_fn(r, (size_t)fi)->item;
                            size_t i;
                            if (fn->self_kind != MB_SELF_NONE) {
                                if (e->arg_count == fn->param_count + 1u) {
                                    e->kind = MB_EXPR_METHOD_CALL;
                                    e->lhs = e->args[0];
                                    e->name = rp.tail_name;
                                    e->args = (e->arg_count > 1u) ? (e->args + 1u) : NULL;
                                    e->arg_count -= 1u;
                                    return resolve_expr(r, e, expected);
                                }
                                r_error_sym(r, e->span, "method requires receiver 'self'", rp.tail_name);
                                return NULL;
                            }
                            if (e->arg_count != fn->param_count) {
                                r_error_sym(r, e->span, "wrong number of arguments for associated function", rp.tail_name);
                                return NULL;
                            }
                            for (i = 0u; i < e->arg_count; i += 1u) {
                                MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
                                if (at == NULL || !mb_type_compat(fn->params[i].ty, at)) {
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
                }

                /* Concrete enum variant lookup when `Self` resolved to mangled c_name (e.g. `pointer__PointerError::Alloc`) */
                {
                    MbStr ename = rp.item_name;
                    int32_t cei;
                    if (mb_str_eq_cstr(ename, "Self") && r->cur_self_ty != NULL && r->cur_self_ty->name.len > 0u) {
                        ename = r->cur_self_ty->name;
                    }
                    cei = find_concrete_enum(r, ename);
                    if (cei >= 0) {
                        const MbItem *en = get_enum(r, (size_t)cei);
                        int32_t vi = find_enum_variant(en, rp.tail_name);
                        if (vi >= 0) {
                            const MbVariantDecl *vd = &en->variants[vi];
                            size_t ai;
                            if (vd->kind != MB_VAR_TUPLE || e->arg_count != vd->tuple_count) {
                                r_error_sym(r, e->span, "wrong argument count for enum variant", rp.tail_name);
                                return NULL;
                            }
                            for (ai = 0u; ai < e->arg_count; ai += 1u) {
                                MbType *at = resolve_expr(r, e->args[ai], vd->tuple_tys[ai]);
                                if (at == NULL || !mb_type_compat(vd->tuple_tys[ai], at)) {
                                    r_error(r, e->args[ai]->span, "argument type mismatch in enum variant constructor");
                                    return NULL;
                                }
                            }
                            e->resolved_enum_idx = cei;
                            e->resolved_variant_idx = vi;
                            e->resolved_ty = make_named_ty(r, en->name, cei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }

                r_error_sym2(r, e->span, "unknown associated function or variant", rp.item_name, "::", rp.tail_name);
                return NULL;
            }

            /* General fn-pointer expression callee: e.g. `(self.table().allocate)(hdr, layout)` */
            {
                MbType *ct = resolve_expr(r, e->callee, NULL);
                if (ct != NULL && ct->kind == MB_TY_FN_PTR) {
                    size_t i;
                    if (e->arg_count != ct->type_arg_count) {
                        r_error(r, e->span, "argument count mismatch in fn pointer call");
                        return NULL;
                    }
                    for (i = 0u; i < e->arg_count; i += 1u) {
                        MbType *at = resolve_expr(r, e->args[i], ct->type_args[i]);
                        if (at == NULL) { return NULL; }
                        if (!mb_type_compat(ct->type_args[i], at)) {
                            r_error(r, e->args[i]->span, "argument type mismatch in fn pointer call");
                            return NULL;
                        }
                    }
                    e->resolved_ty = (ct->inner != NULL) ? ct->inner : make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
            }

            r_error(r, e->span, "callee must be a function, closure, or Type::func path");
            return NULL;
        }

        case MB_EXPR_METHOD_CALL: {
            MbType *lhs_expected = NULL;
            MbType *recv_ty;
            MbType *base_ty;
            bool recv_is_ptr = false;
            bool recv_is_mut = false;

            if (e->pre_resolved && e->resolved_ty != NULL) {
                return e->resolved_ty;
            }

            if (expected != NULL && e->lhs != NULL && e->lhs->kind == MB_EXPR_METHOD_CALL &&
                mb_str_eq_cstr(e->lhs->name, "try_into") &&
                (mb_str_eq_cstr(e->name, "unwrap") || mb_str_eq_cstr(e->name, "expect"))) {
                lhs_expected = expected;
            }
            if (lhs_expected == NULL && e->lhs != NULL && e->lhs->kind == MB_EXPR_RANGE &&
                mb_str_eq_cstr(e->name, "step_by") && e->arg_count == 1u) {
                lhs_expected = make_prim_ty(r, MB_PRIM_USIZE, e->lhs->span);
            }
            if (lhs_expected == NULL && e->lhs != NULL && e->lhs->kind == MB_EXPR_ARRAY_LIT &&
                mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u &&
                e->args[0] != NULL && e->args[0]->kind == MB_EXPR_CLOSURE &&
                e->args[0]->closure_param_count == 1u &&
                expr_uses_ident_in_index(e->args[0]->lhs, e->args[0]->closure_params[0].name)) {
                lhs_expected = make_array_ty(r, make_prim_ty(r, MB_PRIM_USIZE, e->lhs->span),
                                             e->lhs->elem_count, e->lhs->span);
            }
            recv_ty = resolve_expr(r, e->lhs, lhs_expected);

            if (recv_ty == NULL) {
                return NULL;
            }

            /* Built-in `(a..b).contains(&x)`, `(a..b).rev()`, `(a..b).find(pred)` */
            if (e->lhs->kind == MB_EXPR_RANGE && mb_str_eq_cstr(e->name, "contains") && e->arg_count == 1u) {
                MbType *ref_el = make_ref_ty(r, recv_ty, false, e->span);
                if (resolve_expr(r, e->args[0], ref_el) == NULL) { return NULL; }
                e->rt_method = MB_RT_RANGE_CONTAINS;
                e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                return e->resolved_ty;
            }
            if (e->lhs->kind == MB_EXPR_RANGE && mb_str_eq_cstr(e->name, "rev") && e->arg_count == 0u) {
                e->rt_method = MB_RT_RANGE_REV;
                e->resolved_ty = recv_ty;
                return recv_ty;
            }
            if (e->lhs->kind == MB_EXPR_RANGE && mb_str_eq_cstr(e->name, "step_by") && e->arg_count == 1u) {
                if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) { return NULL; }
                e->rt_method = MB_RT_RANGE_STEP_BY;
                e->resolved_ty = recv_ty;
                return recv_ty;
            }
            if (e->lhs->kind == MB_EXPR_RANGE && mb_str_eq_cstr(e->name, "for_each") && e->arg_count == 1u) {
                MbType *ft = resolve_expr(r, e->args[0], NULL);
                if (ft == NULL) { return NULL; }
                if (ft->closure_id >= 0) {
                    if (!synthesize_closure_fn(r, ft->closure_id, &recv_ty, 1u)) { return NULL; }
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                }
                e->rt_method = MB_RT_RANGE_FOR_EACH;
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                return e->resolved_ty;
            }
            if (e->lhs->kind == MB_EXPR_RANGE && mb_str_eq_cstr(e->name, "find") && e->arg_count == 1u) {
                MbType *ref_el = make_ref_ty(r, recv_ty, false, e->span);
                MbType *ft = resolve_expr(r, e->args[0], NULL);
                MbStr opt_name;
                int32_t opt_ei;
                if (ft == NULL || ft->closure_id < 0) {
                    r_error(r, e->args[0]->span, "Range::find requires a closure predicate");
                    return NULL;
                }
                if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                          &recv_ty, 1u, e->span, &opt_name);
                if (opt_ei < 0) { return NULL; }
                e->rt_method = MB_RT_RANGE_FIND;
                e->resolved_closure_call_id = ft->closure_id;
                e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                e->resolved_enum_idx = opt_ei;
                e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                return e->resolved_ty;
            }

            /* Built-in .len(), .as_ptr(), .as_mut_ptr() on slices, &str, and arrays */
            if (mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
                if (recv_ty->kind == MB_TY_SLICE ||
                    (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                     recv_ty->inner->kind == MB_TY_PRIM && recv_ty->inner->prim == MB_PRIM_STR)) {
                    e->is_slice_len = true;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                    recv_ty->inner->kind == MB_TY_SLICE) {
                    e->is_slice_len = true;
                    e->receiver_is_ptr = true;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (recv_ty->kind == MB_TY_ARRAY ||
                    (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL && recv_ty->inner->kind == MB_TY_ARRAY)) {
                    const MbType *at = (recv_ty->kind == MB_TY_ARRAY) ? recv_ty : recv_ty->inner;
                    e->is_slice_len = true;
                    e->is_array_index = true;
                    e->resolved_array_len = at->array_len;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
            }
            /* Built-in array (&[T; N] or [T; N]) .as_slice() / .as_mut_slice() and .copy_from_slice(...) */
            {
                MbType *arr_ty = (recv_ty->kind == MB_TY_ARRAY) ? recv_ty
                                 : ((recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                                     recv_ty->inner->kind == MB_TY_ARRAY)
                                        ? recv_ty->inner
                                        : NULL);
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "chunks_exact") || mb_str_eq_cstr(e->name, "chunks_exact_mut") ||
                     mb_str_eq_cstr(e->name, "chunks")) &&
                    e->arg_count == 1u) {
                    bool is_m = mb_str_eq_cstr(e->name, "chunks_exact_mut");
                    bool is_ch = mb_str_eq_cstr(e->name, "chunks");
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_ch ? "Chunks" : (is_m ? "ChunksExactMut" : "ChunksExact")));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0 || resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) {
                        return NULL;
                    }
                    csi = instantiate_struct(r, sti, &arr_ty->inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = is_ch ? MB_RT_SLICE_CHUNKS : (is_m ? MB_RT_SLICE_CHUNKS_EXACT_MUT : MB_RT_SLICE_CHUNKS_EXACT);
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL && mb_str_eq_cstr(e->name, "contains") && e->arg_count == 1u) {
                    MbType *ref_el = make_ref_ty(r, arr_ty->inner, false, e->span);
                    if (resolve_expr(r, e->args[0], ref_el) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_CONTAINS;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL && mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    MbType *el_t = arr_ty->inner;
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *ret_el;
                    MbType *ret_hint = (expected != NULL && expected->kind == MB_TY_ARRAY) ? expected->inner : NULL;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "array::map requires a closure argument");
                        return NULL;
                    }
                    if (!synthesize_closure_fn_ret(r, ft->closure_id, &el_t, 1u, ret_hint)) { return NULL; }
                    ret_el = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                    e->rt_method = MB_RT_ARRAY_MAP;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = make_array_ty(r, ret_el, arr_ty->array_len, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "split_at") || mb_str_eq_cstr(e->name, "split_at_mut")) &&
                    e->arg_count == 1u) {
                    bool is_m = mb_str_eq_cstr(e->name, "split_at_mut");
                    MbType *sub_sl = make_slice_ty(r, arr_ty->inner, is_m, e->span);
                    MbType *pair_els[2];
                    MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbStr tname;
                    int32_t tsi;
                    if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) { return NULL; }
                    pair_els[0] = sub_sl;
                    pair_els[1] = sub_sl;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    e->rt_method = MB_RT_SLICE_SPLIT_AT;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_struct_idx = tsi;
                    e->resolved_ty = tup;
                    return tup;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "get") || mb_str_eq_cstr(e->name, "get_mut")) &&
                    e->arg_count == 1u) {
                    bool is_gm = mb_str_eq_cstr(e->name, "get_mut");
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbType *res_inner = (e->args[0]->kind == MB_EXPR_RANGE)
                                            ? make_slice_ty(r, arr_ty->inner, is_gm, e->span)
                                            : make_ref_ty(r, arr_ty->inner, is_gm, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &res_inner, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = (e->args[0]->kind == MB_EXPR_RANGE)
                                       ? (is_gm ? MB_RT_SLICE_GET_MUT_RANGE : MB_RT_SLICE_GET_RANGE)
                                       : (is_gm ? MB_RT_SLICE_GET_MUT : MB_RT_SLICE_GET);
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "first") || mb_str_eq_cstr(e->name, "last")) &&
                    e->arg_count == 0u) {
                    MbType *ref_el = make_ref_ty(r, arr_ty->inner, false, e->span);
                    MbStr opt_name;
                    int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &ref_el, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "first") ? MB_RT_SLICE_FIRST : MB_RT_SLICE_LAST;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "get_unchecked") || mb_str_eq_cstr(e->name, "get_unchecked_mut")) &&
                    e->arg_count == 1u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "get_unchecked_mut");
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    if (e->args[0]->kind == MB_EXPR_RANGE) {
                        e->rt_method = MB_RT_SLICE_GET_UNCHECKED_RANGE;
                        e->resolved_ty = make_slice_ty(r, arr_ty->inner, want_mut, e->span);
                    } else {
                        e->rt_method = MB_RT_SLICE_GET_UNCHECKED;
                        e->resolved_ty = make_ref_ty(r, arr_ty->inner, want_mut, e->span);
                    }
                    return e->resolved_ty;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "as_ptr") || mb_str_eq_cstr(e->name, "as_mut_ptr")) &&
                    e->arg_count == 0u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "as_mut_ptr");
                    e->rt_method = want_mut ? MB_RT_SLICE_AS_MUT_PTR : MB_RT_SLICE_AS_PTR;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_ty = make_raw_ptr_ty(r, arr_ty->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL && mb_str_eq_cstr(e->name, "fill") && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], arr_ty->inner) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_FILL;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (arr_ty != NULL &&
                    (mb_str_eq_cstr(e->name, "as_slice") || mb_str_eq_cstr(e->name, "as_mut_slice") ||
                     mb_str_eq_cstr(e->name, "as_ref")) &&
                    e->arg_count == 0u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "as_mut_slice");
                    e->rt_method = MB_RT_ARRAY_AS_SLICE;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_ty->array_len;
                    e->resolved_ty = make_slice_ty(r, arr_ty->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
            }
            if (recv_ty->kind == MB_TY_ARRAY && mb_str_eq_cstr(e->name, "copy_from_slice") && e->arg_count == 1u) {
                MbType *want = make_slice_ty(r, recv_ty->inner, false, e->span);
                if (resolve_expr(r, e->args[0], want) == NULL) {
                    return NULL;
                }
                e->rt_method = MB_RT_SLICE_COPY_FROM_SLICE;
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                return e->resolved_ty;
            }
            if (mb_str_eq_cstr(e->name, "as_ptr") && e->arg_count == 0u && recv_ty->kind == MB_TY_SLICE) {
                e->rt_method = MB_RT_SLICE_AS_PTR;
                e->resolved_ty = make_raw_ptr_ty(r, recv_ty->inner, false, e->span);
                return e->resolved_ty;
            }
            if (mb_str_eq_cstr(e->name, "as_mut_ptr") && e->arg_count == 0u &&
                recv_ty->kind == MB_TY_SLICE && recv_ty->is_mut) {
                e->rt_method = MB_RT_SLICE_AS_MUT_PTR;
                e->resolved_ty = make_raw_ptr_ty(r, recv_ty->inner, true, e->span);
                return e->resolved_ty;
            }
            /* Built-in array ([T; N] or &[T; N]) .iter() / .into_iter() / .iter_mut() */
            {
                MbType *arr_t = (recv_ty->kind == MB_TY_ARRAY) ? recv_ty
                                : ((recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                                    recv_ty->inner->kind == MB_TY_ARRAY)
                                       ? recv_ty->inner
                                       : NULL);
                if (arr_t != NULL &&
                    (mb_str_eq_cstr(e->name, "iter") || mb_str_eq_cstr(e->name, "into_iter") ||
                     mb_str_eq_cstr(e->name, "iter_mut")) &&
                    e->arg_count == 0u) {
                    const char *tname_c = mb_str_eq_cstr(e->name, "iter_mut") ? "IterMut"
                                        : (mb_str_eq_cstr(e->name, "into_iter") && recv_ty->kind == MB_TY_ARRAY) ? "CopiedIter"
                                        : "Iter";
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr(tname_c));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &arr_t->inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_ITER;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_t->array_len;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (arr_t != NULL &&
                    (mb_str_eq_cstr(e->name, "as_chunks") || mb_str_eq_cstr(e->name, "as_chunks_mut")) &&
                    e->arg_count == 0u && e->type_arg_count == 1u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "as_chunks_mut");
                    if (e->type_args[0]->kind != MB_TY_CONST_VAL) {
                        if (!resolve_type(r, e->type_args[0], r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    }
                    if (e->type_args[0]->kind == MB_TY_CONST_VAL && e->type_args[0]->array_len > 0u) {
                        uint64_t n = e->type_args[0]->array_len;
                        MbType *chunk_arr = make_array_ty(r, arr_t->inner, n, e->span);
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbStr tname;
                        int32_t tsi;
                        pair_els[0] = make_slice_ty(r, chunk_arr, want_mut, e->span);
                        pair_els[1] = make_slice_ty(r, arr_t->inner, want_mut, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        e->rt_method = MB_RT_SLICE_AS_CHUNKS;
                        e->is_array_index = true;
                        e->resolved_array_len = arr_t->array_len;
                        e->rt_extra_ty = chunk_arr;
                        e->resolved_struct_idx = tsi;
                        e->resolved_ty = tup;
                        return e->resolved_ty;
                    }
                }
            }
            if (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL && recv_ty->inner->kind == MB_TY_SLICE) {
                MbExpr *dr = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                dr->kind = MB_EXPR_UNARY;
                dr->span = e->lhs->span;
                dr->un_op = MB_UN_DEREF;
                dr->lhs = e->lhs;
                dr->resolved_ty = recv_ty->inner;
                dr->pre_resolved = true;
                e->lhs = dr;
                recv_ty = recv_ty->inner;
            }
            if (recv_ty->kind == MB_TY_SLICE) {
                if ((mb_str_eq_cstr(e->name, "as_chunks") || mb_str_eq_cstr(e->name, "as_chunks_mut")) &&
                    e->arg_count == 0u && e->type_arg_count == 1u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "as_chunks_mut");
                    if (e->type_args[0]->kind != MB_TY_CONST_VAL) {
                        if (!resolve_type(r, e->type_args[0], r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    }
                    if (e->type_args[0]->kind == MB_TY_CONST_VAL && e->type_args[0]->array_len > 0u) {
                        uint64_t n = e->type_args[0]->array_len;
                        MbType *chunk_arr = make_array_ty(r, recv_ty->inner, n, e->span);
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbStr tname;
                        int32_t tsi;
                        pair_els[0] = make_slice_ty(r, chunk_arr, want_mut, e->span);
                        pair_els[1] = make_slice_ty(r, recv_ty->inner, want_mut, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        e->rt_method = MB_RT_SLICE_AS_CHUNKS;
                        e->is_array_index = false;
                        e->resolved_array_len = n;
                        e->rt_extra_ty = chunk_arr;
                        e->resolved_struct_idx = tsi;
                        e->resolved_ty = tup;
                        return e->resolved_ty;
                    }
                }
                if ((mb_str_eq_cstr(e->name, "split_first") || mb_str_eq_cstr(e->name, "split_last") ||
                     mb_str_eq_cstr(e->name, "split_first_mut") || mb_str_eq_cstr(e->name, "split_last_mut")) &&
                    e->arg_count == 0u) {
                    bool is_m = mb_str_eq_cstr(e->name, "split_first_mut") || mb_str_eq_cstr(e->name, "split_last_mut");
                    bool is_first = mb_str_eq_cstr(e->name, "split_first") || mb_str_eq_cstr(e->name, "split_first_mut");
                    MbType *pair_els[2];
                    MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbStr tname;
                    MbStr opt_name;
                    int32_t tsi;
                    int32_t opt_ei;
                    pair_els[0] = make_ref_ty(r, recv_ty->inner, is_m, e->span);
                    pair_els[1] = make_slice_ty(r, recv_ty->inner, is_m, e->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &tup, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = is_first ? MB_RT_SLICE_SPLIT_FIRST : MB_RT_SLICE_SPLIT_LAST;
                    e->resolved_struct_idx = tsi;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "as_ref") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_ITER_FROM_FN;
                    e->resolved_ty = recv_ty;
                    return recv_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_empty") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_SLICE_IS_EMPTY;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "first") || mb_str_eq_cstr(e->name, "last")) && e->arg_count == 0u) {
                    MbType *ref_el = make_ref_ty(r, recv_ty->inner, false, e->span);
                    MbStr opt_name;
                    int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &ref_el, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "first") ? MB_RT_SLICE_FIRST : MB_RT_SLICE_LAST;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "fill") && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], recv_ty->inner) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_FILL;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "eq_ignore_ascii_case") && e->arg_count == 1u &&
                    recv_ty->inner != NULL && recv_ty->inner->kind == MB_TY_PRIM &&
                    recv_ty->inner->prim == MB_PRIM_U8) {
                    MbType *want = make_slice_ty(r, recv_ty->inner, false, e->span);
                    if (resolve_expr(r, e->args[0], want) == NULL) { return NULL; }
                    e->rt_method = MB_RT_EQ_IGNORE_ASCII_CASE;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "starts_with") || mb_str_eq_cstr(e->name, "ends_with")) &&
                    e->arg_count == 1u) {
                    MbType *want = make_slice_ty(r, recv_ty->inner, false, e->span);
                    if (resolve_expr(r, e->args[0], want) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "starts_with")
                                       ? MB_RT_SLICE_STARTS_WITH
                                       : MB_RT_SLICE_ENDS_WITH;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "cmp") && e->arg_count == 1u &&
                    recv_ty->inner != NULL && recv_ty->inner->kind == MB_TY_PRIM &&
                    recv_ty->inner->prim == MB_PRIM_U8) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                    MbType *want = make_slice_ty(r, recv_ty->inner, false, e->span);
                    if (cs < 0 || resolve_expr(r, e->args[0], want) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_CMP;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "iter") || mb_str_eq_cstr(e->name, "iter_mut")) && e->arg_count == 0u) {
                    const char *tname_c = mb_str_eq_cstr(e->name, "iter_mut") ? "IterMut"
                                        : (mb_str_eq_cstr(e->name, "into_iter") && recv_ty->kind == MB_TY_ARRAY) ? "CopiedIter"
                                        : "Iter";
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr(tname_c));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &recv_ty->inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_ITER;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "get_unchecked") || mb_str_eq_cstr(e->name, "get_unchecked_mut")) &&
                    e->arg_count == 1u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "get_unchecked_mut");
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (e->args[0]->kind == MB_EXPR_RANGE) {
                        if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                        e->rt_method = MB_RT_SLICE_GET_UNCHECKED_RANGE;
                        e->resolved_ty = make_slice_ty(r, recv_ty->inner, want_mut, e->span);
                        return e->resolved_ty;
                    }
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_GET_UNCHECKED;
                    e->resolved_ty = make_ref_ty(r, recv_ty->inner, want_mut, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "get") || mb_str_eq_cstr(e->name, "get_mut")) && e->arg_count == 1u) {
                    bool want_mut = mb_str_eq_cstr(e->name, "get_mut");
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (e->args[0]->kind == MB_EXPR_RANGE) {
                        MbType *sub_sl = make_slice_ty(r, recv_ty->inner, want_mut, e->span);
                        MbStr opt_name;
                        int32_t opt_ei;
                        if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &sub_sl, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = want_mut ? MB_RT_SLICE_GET_MUT_RANGE : MB_RT_SLICE_GET_RANGE;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    {
                        MbType *ref_el = make_ref_ty(r, recv_ty->inner, want_mut, e->span);
                        MbStr opt_name;
                        int32_t opt_ei;
                        if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &ref_el, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = want_mut ? MB_RT_SLICE_GET_MUT : MB_RT_SLICE_GET;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if ((mb_str_eq_cstr(e->name, "first_chunk") || mb_str_eq_cstr(e->name, "last_chunk")) &&
                    e->arg_count == 0u && e->type_arg_count == 1u) {
                    if (e->type_args[0]->kind != MB_TY_CONST_VAL) {
                        if (!resolve_type(r, e->type_args[0], r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    }
                    if (e->type_args[0]->kind == MB_TY_CONST_VAL) {
                        uint64_t n = e->type_args[0]->array_len;
                        MbType *arr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbType *ref_arr;
                        MbStr opt_name;
                        int32_t opt_ei;
                        arr->kind = MB_TY_ARRAY;
                        arr->span = e->span;
                        arr->inner = recv_ty->inner;
                        arr->array_len = n;
                        arr->resolved_sym_idx = -1;
                        arr->closure_id = -1;
                        arr->dyn_trait_idx = -1;
                        ref_arr = make_ref_ty(r, arr, recv_ty->is_mut, e->span);
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &ref_arr, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "first_chunk")
                                           ? MB_RT_SLICE_FIRST_CHUNK : MB_RT_SLICE_LAST_CHUNK;
                        e->resolved_array_len = n;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(e->name, "try_into") && e->arg_count == 0u) {
                    MbType *arr_t = NULL;
                    MbType *err_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    if (e->type_arg_count == 1u && e->type_args[0] != NULL &&
                        (e->type_args[0]->kind == MB_TY_ARRAY ||
                         (e->type_args[0]->kind == MB_TY_REF && e->type_args[0]->inner != NULL &&
                          e->type_args[0]->inner->kind == MB_TY_ARRAY))) {
                        arr_t = e->type_args[0];
                    } else if (expected != NULL &&
                               (expected->kind == MB_TY_ARRAY ||
                                (expected->kind == MB_TY_REF && expected->inner != NULL &&
                                 expected->inner->kind == MB_TY_ARRAY))) {
                        arr_t = expected;
                    } else if (expected != NULL && expected->kind == MB_TY_NAMED && expected->is_enum_ty &&
                               expected->resolved_sym_idx >= 0) {
                        const MbItem *en_e = get_enum(r, (size_t)expected->resolved_sym_idx);
                        if (en_e->is_result_enum && en_e->variants[0].tuple_count == 1u &&
                            (en_e->variants[0].tuple_tys[0]->kind == MB_TY_ARRAY ||
                             (en_e->variants[0].tuple_tys[0]->kind == MB_TY_REF &&
                              en_e->variants[0].tuple_tys[0]->inner != NULL &&
                              en_e->variants[0].tuple_tys[0]->inner->kind == MB_TY_ARRAY))) {
                            arr_t = en_e->variants[0].tuple_tys[0];
                            if (en_e->variants[1].tuple_count == 1u) {
                                err_t = en_e->variants[1].tuple_tys[0];
                            }
                        }
                    }
                    if (arr_t != NULL) {
                        MbType *res_args[2];
                        MbStr res_name;
                        int32_t res_ei;
                        uint64_t alen = (arr_t->kind == MB_TY_REF) ? arr_t->inner->array_len : arr_t->array_len;
                        res_args[0] = arr_t;
                        res_args[1] = err_t;
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  res_args, 2u, e->span, &res_name);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_SLICE_TRY_INTO_ARR;
                        e->resolved_array_len = alen;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(e->name, "copy_within") && e->arg_count == 2u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (resolve_expr(r, e->args[0], NULL) == NULL ||
                        resolve_expr(r, e->args[1], us) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_COPY_WITHIN;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "swap") && e->arg_count == 2u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (resolve_expr(r, e->args[0], us) == NULL ||
                        resolve_expr(r, e->args[1], us) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_SWAP;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "sort_unstable") || mb_str_eq_cstr(e->name, "sort")) && e->arg_count == 0u) {
                    e->rt_method = MB_RT_SLICE_SORT_UNSTABLE;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "chunks_exact") || mb_str_eq_cstr(e->name, "chunks_exact_mut") ||
                     mb_str_eq_cstr(e->name, "chunks")) &&
                    e->arg_count == 1u) {
                    bool is_m = mb_str_eq_cstr(e->name, "chunks_exact_mut");
                    bool is_ch = mb_str_eq_cstr(e->name, "chunks");
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_ch ? "Chunks" : (is_m ? "ChunksExactMut" : "ChunksExact")));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0 || resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) {
                        return NULL;
                    }
                    csi = instantiate_struct(r, sti, &recv_ty->inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = is_ch ? MB_RT_SLICE_CHUNKS : (is_m ? MB_RT_SLICE_CHUNKS_EXACT_MUT : MB_RT_SLICE_CHUNKS_EXACT);
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "split_first_chunk") || mb_str_eq_cstr(e->name, "split_first_chunk_mut") ||
                     mb_str_eq_cstr(e->name, "split_last_chunk") || mb_str_eq_cstr(e->name, "split_last_chunk_mut")) &&
                    e->arg_count == 0u && e->type_arg_count == 1u) {
                    bool is_last = (mb_str_eq_cstr(e->name, "split_last_chunk") || mb_str_eq_cstr(e->name, "split_last_chunk_mut"));
                    bool is_m = (mb_str_eq_cstr(e->name, "split_first_chunk_mut") || mb_str_eq_cstr(e->name, "split_last_chunk_mut"));
                    MbType *ca = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                    if (resolve_type(r, ca, r->cur_mod_id, r->cur_self_ty) && ca->kind == MB_TY_CONST_VAL) {
                    uint64_t n = ca->array_len;
                    MbType *arr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbType *ref_arr;
                    MbType *rest_sl = make_slice_ty(r, recv_ty->inner, is_m, e->span);
                    MbType *pair_els[2];
                    MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbStr tname;
                    MbStr opt_name;
                    int32_t tsi;
                    int32_t opt_ei;
                    arr->kind = MB_TY_ARRAY;
                    arr->span = e->span;
                    arr->inner = recv_ty->inner;
                    arr->array_len = n;
                    arr->resolved_sym_idx = -1;
                    arr->closure_id = -1;
                    arr->dyn_trait_idx = -1;
                    ref_arr = make_ref_ty(r, arr, is_m, e->span);
                    pair_els[0] = is_last ? rest_sl : ref_arr;
                    pair_els[1] = is_last ? ref_arr : rest_sl;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &tup, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = is_last ? MB_RT_SLICE_SPLIT_LAST_CHUNK : MB_RT_SLICE_SPLIT_FIRST_CHUNK;
                    e->resolved_array_len = n;
                    e->resolved_struct_idx = tsi;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(e->name, "split") && e->arg_count == 1u) {
                    MbType *ref_el = make_ref_ty(r, recv_ty->inner, false, e->span);
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *sargs[2];
                    MbStr sname;
                    int32_t ssi;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "slice::split requires a closure predicate");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                    sargs[0] = recv_ty->inner;
                    sargs[1] = ft;
                    ssi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("SliceSplit")),
                                             sargs, 2u, e->span, &sname);
                    if (ssi < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_SPLIT;
                    e->resolved_struct_idx = ssi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "utf8_chunks") && e->arg_count == 0u) {
                    int32_t uci = find_concrete_struct(r, mb_str_from_cstr("MbUtf8Chunks"));
                    if (uci < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_UTF8_CHUNKS;
                    e->resolved_struct_idx = uci;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbUtf8Chunks"), uci, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "split_at") || mb_str_eq_cstr(e->name, "split_at_mut")) &&
                    e->arg_count == 1u) {
                    bool is_m = mb_str_eq_cstr(e->name, "split_at_mut") || recv_ty->is_mut;
                    MbType *sub_sl = make_slice_ty(r, recv_ty->inner, is_m, e->span);
                    MbType *pair_els[2];
                    MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbStr tname;
                    int32_t tsi;
                    if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) { return NULL; }
                    pair_els[0] = sub_sl;
                    pair_els[1] = sub_sl;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    e->rt_method = MB_RT_SLICE_SPLIT_AT;
                    e->resolved_struct_idx = tsi;
                    e->resolved_ty = tup;
                    return tup;
                }
                if ((mb_str_eq_cstr(e->name, "split_at_checked") || mb_str_eq_cstr(e->name, "split_at_mut_checked")) &&
                    e->arg_count == 1u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbType *pair_els[2];
                    MbStr tname;
                    MbStr opt_name;
                    int32_t tsi;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    pair_els[0] = recv_ty;
                    pair_els[1] = recv_ty;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = recv_ty;
                    tup->type_args[1] = recv_ty;
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &tup, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_SPLIT_AT_CHECKED;
                    e->resolved_struct_idx = tsi;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "copy_from_slice") && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], make_slice_ty(r, recv_ty->inner, false, e->span)) == NULL) {
                        return NULL;
                    }
                    e->rt_method = MB_RT_SLICE_COPY_FROM_SLICE;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "partition_point") && e->arg_count == 1u) {
                    MbType *ref_el = make_ref_ty(r, recv_ty->inner, false, e->span);
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "partition_point requires a closure predicate");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                    e->rt_method = MB_RT_SLICE_PARTITION_POINT;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "contains") && e->arg_count == 1u) {
                    MbType *ref_el = make_ref_ty(r, recv_ty->inner, false, e->span);
                    if (resolve_expr(r, e->args[0], ref_el) == NULL) { return NULL; }
                    e->rt_method = MB_RT_SLICE_CONTAINS;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "windows") && e->arg_count == 1u) {
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("Windows"));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0 || resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) {
                        return NULL;
                    }
                    csi = instantiate_struct(r, sti, &recv_ty->inner, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_WINDOWS;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in `&str` methods: starts_with, ends_with, find, strip_suffix, get(range), is_empty */
            if (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                recv_ty->inner->kind == MB_TY_PRIM && recv_ty->inner->prim == MB_PRIM_STR) {
                MbType *str_ref = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                if (mb_str_eq_cstr(e->name, "is_empty") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_SLICE_IS_EMPTY;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_STR_IS_ASCII;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "as_bytes") || mb_str_eq_cstr(e->name, "as_ref")) && e->arg_count == 0u) {
                    e->rt_method = MB_RT_STR_AS_BYTES;
                    e->resolved_ty = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "bytes") && e->arg_count == 0u) {
                    MbType *u8_t = make_prim_ty(r, MB_PRIM_U8, e->span);
                    int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("CopiedIter"));
                    MbStr cname;
                    int32_t csi;
                    if (sti < 0) { return NULL; }
                    csi = instantiate_struct(r, sti, &u8_t, 1u, e->span, &cname);
                    if (csi < 0) { return NULL; }
                    e->rt_method = MB_RT_SLICE_ITER;
                    e->resolved_struct_idx = csi;
                    e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "chars") && e->arg_count == 0u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbChars"));
                    if (cs < 0) { return NULL; }
                    e->rt_method = MB_RT_STR_CHARS;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbChars"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "char_indices") && e->arg_count == 0u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbCharIndices"));
                    if (cs < 0) { return NULL; }
                    e->rt_method = MB_RT_STR_CHAR_INDICES;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbCharIndices"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "lines") && e->arg_count == 0u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbLines"));
                    if (cs < 0) { return NULL; }
                    e->rt_method = MB_RT_STR_LINES;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbLines"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "split") || mb_str_eq_cstr(e->name, "rsplit")) && e->arg_count == 1u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbStrSplitIter"));
                    if (cs < 0 || resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "rsplit") ? MB_RT_STR_RSPLIT : MB_RT_STR_SPLIT;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbStrSplitIter"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "trim_start_matches") || mb_str_eq_cstr(e->name, "trim_end_matches")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "trim_start_matches")
                                       ? MB_RT_STR_TRIM_START_MATCHES
                                       : MB_RT_STR_TRIM_END_MATCHES;
                    e->resolved_ty = str_ref;
                    return str_ref;
                }
                if (mb_str_eq_cstr(e->name, "eq_ignore_ascii_case") && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], str_ref) == NULL) { return NULL; }
                    e->rt_method = MB_RT_EQ_IGNORE_ASCII_CASE;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "split_at") && e->arg_count == 1u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    MbType *tup;
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    pair_els[0] = str_ref;
                    pair_els[1] = str_ref;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = str_ref;
                    tup->type_args[1] = str_ref;
                    e->rt_method = MB_RT_STR_SPLIT_AT;
                    e->resolved_struct_idx = tsi;
                    e->resolved_ty = tup;
                    return tup;
                }
                if ((mb_str_eq_cstr(e->name, "starts_with") || mb_str_eq_cstr(e->name, "ends_with") ||
                     mb_str_eq_cstr(e->name, "contains")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "starts_with")
                                       ? MB_RT_STR_STARTS_WITH
                                       : (mb_str_eq_cstr(e->name, "ends_with")
                                              ? MB_RT_STR_ENDS_WITH
                                              : MB_RT_STR_CONTAINS);
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "trim") || mb_str_eq_cstr(e->name, "trim_ascii") ||
                     mb_str_eq_cstr(e->name, "trim_start") || mb_str_eq_cstr(e->name, "trim_ascii_start") ||
                     mb_str_eq_cstr(e->name, "trim_end") || mb_str_eq_cstr(e->name, "trim_ascii_end")) &&
                    e->arg_count == 0u) {
                    if (mb_str_eq_cstr(e->name, "trim_start") || mb_str_eq_cstr(e->name, "trim_ascii_start")) {
                        e->rt_method = MB_RT_STR_TRIM_START;
                    } else if (mb_str_eq_cstr(e->name, "trim_end") || mb_str_eq_cstr(e->name, "trim_ascii_end")) {
                        e->rt_method = MB_RT_STR_TRIM_END;
                    } else {
                        e->rt_method = MB_RT_STR_TRIM;
                    }
                    e->resolved_ty = str_ref;
                    return str_ref;
                }
                if ((mb_str_eq_cstr(e->name, "split_once") || mb_str_eq_cstr(e->name, "rsplit_once")) && e->arg_count == 1u) {
                    MbType *pair[2];
                    MbStr tname;
                    int32_t tsi;
                    MbType *tup;
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    pair[0] = str_ref;
                    pair[1] = str_ref;
                    tsi = ensure_tuple_struct(r, pair, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = str_ref;
                    tup->type_args[1] = str_ref;
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &tup, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "rsplit_once") ? MB_RT_STR_RSPLIT_ONCE : MB_RT_STR_SPLIT_ONCE;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "find") || mb_str_eq_cstr(e->name, "rfind")) && e->arg_count == 1u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &us, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "rfind") ? MB_RT_STR_RFIND : MB_RT_STR_FIND;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "strip_prefix") || mb_str_eq_cstr(e->name, "strip_suffix")) &&
                    e->arg_count == 1u) {
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &str_ref, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "strip_prefix")
                                       ? MB_RT_STR_STRIP_PREFIX
                                       : MB_RT_STR_STRIP_SUFFIX;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "get") && e->arg_count == 1u && e->args[0]->kind == MB_EXPR_RANGE) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &str_ref, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_STR_GET_RANGE;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "cmp") || mb_str_eq_cstr(e->name, "partial_cmp")) && e->arg_count == 1u) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                    MbType *ord_ty;
                    if (cs < 0 || resolve_expr(r, e->args[0], str_ref) == NULL) { return NULL; }
                    ord_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                    if (mb_str_eq_cstr(e->name, "cmp")) {
                        e->rt_method = MB_RT_STR_CMP;
                        e->resolved_struct_idx = cs;
                        e->resolved_ty = ord_ty;
                    } else {
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &ord_ty, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_STR_PARTIAL_CMP;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    }
                    return e->resolved_ty;
                }
            }

            /* Built-in array ([T; N] or &[T; N]) range methods: arr.get(range), arr.get_mut(range) */
            {
                MbType *arr_t = (recv_ty->kind == MB_TY_ARRAY) ? recv_ty
                                : ((recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                                    recv_ty->inner->kind == MB_TY_ARRAY)
                                       ? recv_ty->inner
                                       : NULL);
                if (arr_t != NULL &&
                    (mb_str_eq_cstr(e->name, "get") || mb_str_eq_cstr(e->name, "get_mut")) &&
                    e->arg_count == 1u && e->args[0]->kind == MB_EXPR_RANGE) {
                    bool want_mut = mb_str_eq_cstr(e->name, "get_mut");
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    MbType *sub_sl = make_slice_ty(r, arr_t->inner, want_mut, e->span);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &sub_sl, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = want_mut ? MB_RT_SLICE_GET_MUT_RANGE : MB_RT_SLICE_GET_RANGE;
                    e->is_array_index = true;
                    e->resolved_array_len = arr_t->array_len;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in raw pointer methods: is_null, add, sub, read, write, cast */
            if (recv_ty->kind == MB_TY_RAW_PTR) {
                MbType *usize_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                if (recv_ty->inner != NULL && recv_ty->inner->kind == MB_TY_SLICE &&
                    mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_ITER_LEN;
                    e->resolved_ty = usize_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "cast") && e->arg_count == 0u && e->type_arg_count == 1u) {
                    MbType *dst = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                    if (!resolve_type(r, dst, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    e->rt_method = MB_RT_PTR_CAST;
                    e->resolved_ty = make_raw_ptr_ty(r, dst, recv_ty->is_mut, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "cast_mut") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_PTR_CAST_MUT;
                    e->resolved_ty = make_raw_ptr_ty(r, recv_ty->inner, true, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "cast_const") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_PTR_CAST_CONST;
                    e->resolved_ty = make_raw_ptr_ty(r, recv_ty->inner, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "offset_from") || mb_str_eq_cstr(e->name, "offset_from_unsigned") ||
                     mb_str_eq_cstr(e->name, "byte_offset_from") ||
                     mb_str_eq_cstr(e->name, "byte_offset_from_unsigned")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], recv_ty) == NULL) { return NULL; }
                    if (mb_str_eq_cstr(e->name, "offset_from_unsigned")) {
                        e->rt_method = MB_RT_PTR_OFFSET_FROM_UNSIGNED;
                        e->resolved_ty = usize_ty;
                    } else if (mb_str_eq_cstr(e->name, "offset_from")) {
                        e->rt_method = MB_RT_PTR_OFFSET_FROM;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_ISIZE, e->span);
                    } else if (mb_str_eq_cstr(e->name, "byte_offset_from_unsigned")) {
                        e->rt_method = MB_RT_PTR_BYTE_OFFSET_FROM_UNSIGNED;
                        e->resolved_ty = usize_ty;
                    } else {
                        e->rt_method = MB_RT_PTR_BYTE_OFFSET_FROM;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_ISIZE, e->span);
                    }
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "addr") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_PTR_ADDR;
                    e->resolved_ty = usize_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_null") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_PTR_IS_NULL;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "add") || mb_str_eq_cstr(e->name, "sub") ||
                     mb_str_eq_cstr(e->name, "wrapping_add") || mb_str_eq_cstr(e->name, "wrapping_sub") ||
                     mb_str_eq_cstr(e->name, "offset") || mb_str_eq_cstr(e->name, "wrapping_offset")) &&
                    e->arg_count == 1u) {
                    bool is_signed = mb_str_eq_cstr(e->name, "offset") || mb_str_eq_cstr(e->name, "wrapping_offset");
                    MbType *want_idx = is_signed ? make_prim_ty(r, MB_PRIM_ISIZE, e->span) : usize_ty;
                    if (resolve_expr(r, e->args[0], want_idx) == NULL) { return NULL; }
                    e->rt_method = (mb_str_eq_cstr(e->name, "sub") || mb_str_eq_cstr(e->name, "wrapping_sub"))
                                       ? MB_RT_PTR_SUB
                                       : MB_RT_PTR_ADD;
                    e->resolved_ty = recv_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "byte_add") || mb_str_eq_cstr(e->name, "byte_sub") ||
                     mb_str_eq_cstr(e->name, "wrapping_byte_add") || mb_str_eq_cstr(e->name, "wrapping_byte_sub")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], usize_ty) == NULL) { return NULL; }
                    e->rt_method = (mb_str_eq_cstr(e->name, "byte_sub") || mb_str_eq_cstr(e->name, "wrapping_byte_sub"))
                                       ? MB_RT_PTR_BYTE_SUB
                                       : MB_RT_PTR_BYTE_ADD;
                    e->resolved_ty = recv_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "read") || mb_str_eq_cstr(e->name, "read_unaligned")) && e->arg_count == 0u) {
                    e->rt_method = MB_RT_PTR_READ;
                    e->resolved_ty = recv_ty->inner;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "write") || mb_str_eq_cstr(e->name, "write_unaligned")) && e->arg_count == 1u) {
                    MbType *vt;
                    if (!recv_ty->is_mut) {
                        r_error(r, e->span, "cannot call 'write' on '*const' pointer");
                        return NULL;
                    }
                    vt = resolve_expr(r, e->args[0], recv_ty->inner);
                    if (vt == NULL || !mb_type_compat(recv_ty->inner, vt)) {
                        r_error(r, e->args[0]->span, "value type mismatch in pointer write");
                        return NULL;
                    }
                    e->rt_method = MB_RT_PTR_WRITE;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    return e->resolved_ty;
                }
            }

            /* Auto-deref multi-level references `&&T` / `&mut &T` -> `&T` before method dispatch */
            while (recv_ty->kind == MB_TY_REF && recv_ty->inner != NULL &&
                   recv_ty->inner->kind == MB_TY_REF) {
                MbExpr *deref = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                deref->kind = MB_EXPR_UNARY;
                deref->span = e->lhs->span;
                deref->un_op = MB_UN_DEREF;
                deref->lhs = e->lhs;
                deref->resolved_ty = recv_ty->inner;
                deref->resolved_fn_idx = -1;
                deref->resolved_struct_idx = -1;
                deref->resolved_enum_idx = -1;
                deref->resolved_variant_idx = -1;
                deref->resolved_closure_call_id = -1;
                deref->resolved_dyn_trait_idx = -1;
                deref->resolved_dyn_method_idx = -1;
                e->lhs = deref;
                recv_ty = recv_ty->inner;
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

            /* Built-in dynamic dispatch on `&dyn Trait` / `&mut dyn Trait` */
            if (base_ty != NULL && base_ty->kind == MB_TY_DYN_TRAIT && base_ty->dyn_trait_idx >= 0) {
                MbDynTraitRec *dt = get_dyn_trait(r, (size_t)base_ty->dyn_trait_idx);
                MbItem *tr = dt->trait_item;
                size_t m;
                for (m = 0u; m < tr->method_count; m += 1u) {
                    if (mb_str_eq(tr->methods[m]->name, e->name)) {
                        MbItem *tm = tr->methods[m];
                        size_t ai;
                        if (e->arg_count != tm->param_count) {
                            r_error_sym(r, e->span, "wrong number of arguments for dyn method", e->name);
                            return NULL;
                        }
                        for (ai = 0u; ai < e->arg_count; ai += 1u) {
                            MbType *pt = mb_clone_type_subst(r->arena, tm->params[ai].ty, NULL);
                            MbType *at;
                            if (!resolve_type(r, pt, r->cur_mod_id, NULL)) { return NULL; }
                            at = resolve_expr(r, e->args[ai], pt);
                            if (at == NULL || !mb_type_compat(pt, at)) {
                                r_error(r, e->args[ai]->span, "argument type mismatch in dyn method call");
                                return NULL;
                            }
                        }
                        e->resolved_dyn_trait_idx = base_ty->dyn_trait_idx;
                        e->resolved_dyn_method_idx = (int32_t)m;
                        if (tm->ret_ty == NULL) {
                            e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        } else {
                            MbType *rt = mb_clone_type_subst(r->arena, tm->ret_ty, NULL);
                            if (!resolve_type(r, rt, r->cur_mod_id, NULL)) { return NULL; }
                            e->resolved_ty = rt;
                        }
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(dt->name, "Write") &&
                    (mb_str_eq_cstr(e->name, "write_str") || mb_str_eq_cstr(e->name, "write_char") ||
                     mb_str_eq_cstr(e->name, "write_fmt")) &&
                    e->arg_count == 1u) {
                    int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                    MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                    MbType *args2[2];
                    MbStr cname;
                    int32_t idx;
                    if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                    args2[0] = unit_t;
                    args2[1] = unit_t;
                    idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                    if (idx < 0) { return NULL; }
                    e->rt_method = MB_RT_FMT_WRITE_STR;
                    e->resolved_enum_idx = idx;
                    e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                    return e->resolved_ty;
                }
                /* Fall through to blanket trait impls (e.g. `impl<P: Put + ?Sized> Writes for P {}`) */
            }

            /* Built-in float primitive methods (f32 / f64) */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && mb_prim_is_float(base_ty->prim)) {
                if ((mb_str_eq_cstr(e->name, "is_nan") || mb_str_eq_cstr(e->name, "is_infinite") ||
                     mb_str_eq_cstr(e->name, "is_finite") || mb_str_eq_cstr(e->name, "is_sign_negative") ||
                     mb_str_eq_cstr(e->name, "is_sign_positive")) && e->arg_count == 0u) {
                    e->rt_method = mb_str_eq_cstr(e->name, "is_nan") ? MB_RT_FLOAT_IS_NAN
                                 : mb_str_eq_cstr(e->name, "is_infinite") ? MB_RT_FLOAT_IS_INFINITE
                                 : mb_str_eq_cstr(e->name, "is_finite") ? MB_RT_FLOAT_IS_FINITE
                                 : mb_str_eq_cstr(e->name, "is_sign_negative") ? MB_RT_FLOAT_IS_SIGN_NEG
                                 : MB_RT_FLOAT_IS_SIGN_POS;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "abs") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_ABS;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "to_bits") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_TO_BITS;
                    e->resolved_ty = make_prim_ty(r, (base_ty->prim == MB_PRIM_F32) ? MB_PRIM_U32 : MB_PRIM_U64, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in integer primitive methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && mb_prim_is_int(base_ty->prim)) {
                MbPrimKind pk = base_ty->prim;
                if (mb_str_eq_cstr(e->name, "is_power_of_two") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_INT_IS_POW2;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "wrapping_neg") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_INT_WRAPPING_NEG;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "checked_add") || mb_str_eq_cstr(e->name, "checked_sub") ||
                     mb_str_eq_cstr(e->name, "checked_mul")) && e->arg_count == 1u) {
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &base_ty, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "checked_add") ? MB_RT_INT_CHECKED_ADD :
                                   mb_str_eq_cstr(e->name, "checked_sub") ? MB_RT_INT_CHECKED_SUB : MB_RT_INT_CHECKED_MUL;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_multiple_of") && e->arg_count == 1u) {
                    MbType *self_t = make_prim_ty(r, pk, e->span);
                    if (resolve_expr(r, e->args[0], self_t) == NULL) { return NULL; }
                    e->rt_method = MB_RT_INT_IS_MULTIPLE_OF;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "cmp") || mb_str_eq_cstr(e->name, "partial_cmp")) && e->arg_count == 1u) {
                    MbType *self_t = make_prim_ty(r, pk, e->span);
                    MbType *ref_self = make_ref_ty(r, self_t, false, e->span);
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbOrdering"));
                    MbType *ord_ty;
                    if (cs < 0 || resolve_expr(r, e->args[0], ref_self) == NULL) { return NULL; }
                    ord_ty = make_named_ty(r, mb_str_from_cstr("MbOrdering"), cs, false, false, e->span);
                    if (mb_str_eq_cstr(e->name, "cmp")) {
                        e->rt_method = MB_RT_PRIM_CMP;
                        e->resolved_struct_idx = cs;
                        e->resolved_ty = ord_ty;
                    } else {
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &ord_ty, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_PRIM_PARTIAL_CMP;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    }
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "overflowing_add") || mb_str_eq_cstr(e->name, "overflowing_sub") ||
                     mb_str_eq_cstr(e->name, "overflowing_mul")) && e->arg_count == 1u) {
                    MbType *self_t = make_prim_ty(r, pk, e->span);
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    MbType *tup;
                    if (resolve_expr(r, e->args[0], self_t) == NULL) { return NULL; }
                    pair_els[0] = self_t;
                    pair_els[1] = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    e->rt_method = mb_str_eq_cstr(e->name, "overflowing_add")
                                       ? MB_RT_INT_OVERFLOWING_ADD
                                       : (mb_str_eq_cstr(e->name, "overflowing_sub")
                                              ? MB_RT_INT_OVERFLOWING_SUB
                                              : MB_RT_INT_OVERFLOWING_MUL);
                    e->resolved_struct_idx = tsi;
                    e->resolved_ty = tup;
                    return tup;
                }
                if (mb_str_eq_cstr(e->name, "unsigned_abs") && e->arg_count == 0u && mb_prim_is_signed(pk)) {
                    MbPrimKind upk = (pk == MB_PRIM_I8) ? MB_PRIM_U8 :
                                     (pk == MB_PRIM_I16) ? MB_PRIM_U16 :
                                     (pk == MB_PRIM_I32) ? MB_PRIM_U32 :
                                     (pk == MB_PRIM_I64) ? MB_PRIM_U64 :
                                     (pk == MB_PRIM_I128) ? MB_PRIM_U128 : MB_PRIM_USIZE;
                    e->rt_method = MB_RT_INT_UNSIGNED_ABS;
                    e->resolved_ty = make_prim_ty(r, upk, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "wrapping_shl") || mb_str_eq_cstr(e->name, "wrapping_shr") ||
                     mb_str_eq_cstr(e->name, "unchecked_shl") || mb_str_eq_cstr(e->name, "unchecked_shr")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_U32, e->span)) == NULL) { return NULL; }
                    e->rt_method = (mb_str_eq_cstr(e->name, "wrapping_shl") || mb_str_eq_cstr(e->name, "unchecked_shl"))
                                       ? MB_RT_INT_WRAPPING_SHL
                                       : MB_RT_INT_WRAPPING_SHR;
                    e->resolved_ty = make_prim_ty(r, pk, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "wrapping_add") || mb_str_eq_cstr(e->name, "wrapping_sub") ||
                     mb_str_eq_cstr(e->name, "wrapping_mul") || mb_str_eq_cstr(e->name, "saturating_add") ||
                     mb_str_eq_cstr(e->name, "saturating_sub") || mb_str_eq_cstr(e->name, "saturating_mul") ||
                     mb_str_eq_cstr(e->name, "min") || mb_str_eq_cstr(e->name, "max")) && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                    if (mb_str_eq_cstr(e->name, "wrapping_add")) { e->rt_method = MB_RT_INT_WRAPPING_ADD; }
                    else if (mb_str_eq_cstr(e->name, "wrapping_sub")) { e->rt_method = MB_RT_INT_WRAPPING_SUB; }
                    else if (mb_str_eq_cstr(e->name, "wrapping_mul")) { e->rt_method = MB_RT_INT_WRAPPING_MUL; }
                    else if (mb_str_eq_cstr(e->name, "saturating_add")) { e->rt_method = MB_RT_INT_SATURATING_ADD; }
                    else if (mb_str_eq_cstr(e->name, "saturating_sub")) { e->rt_method = MB_RT_INT_SATURATING_SUB; }
                    else if (mb_str_eq_cstr(e->name, "saturating_mul")) { e->rt_method = MB_RT_INT_SATURATING_MUL; }
                    else if (mb_str_eq_cstr(e->name, "min")) { e->rt_method = MB_RT_INT_MIN; }
                    else { e->rt_method = MB_RT_INT_MAX; }
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "div_ceil") || mb_str_eq_cstr(e->name, "next_multiple_of")) &&
                    e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "div_ceil")
                                       ? MB_RT_INT_DIV_CEIL : MB_RT_INT_NEXT_MULTIPLE_OF;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "rotate_left") || mb_str_eq_cstr(e->name, "rotate_right")) && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_U32, e->span)) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "rotate_left") ? MB_RT_INT_ROTATE_LEFT : MB_RT_INT_ROTATE_RIGHT;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "to_le") || mb_str_eq_cstr(e->name, "from_le") ||
                     mb_str_eq_cstr(e->name, "to_be") || mb_str_eq_cstr(e->name, "from_be") ||
                     mb_str_eq_cstr(e->name, "swap_bytes")) &&
                    e->arg_count == 0u) {
                    e->rt_method = (mb_str_eq_cstr(e->name, "to_le") || mb_str_eq_cstr(e->name, "from_le"))
                                       ? MB_RT_INT_TO_LE_METH
                                       : MB_RT_INT_SWAP_BYTES_METH;
                    e->resolved_ty = make_prim_ty(r, pk, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "to_ne_bytes") || mb_str_eq_cstr(e->name, "to_le_bytes") ||
                     mb_str_eq_cstr(e->name, "to_be_bytes")) &&
                    e->arg_count == 0u) {
                    uint64_t nbytes = (base_ty->prim == MB_PRIM_U128 || base_ty->prim == MB_PRIM_I128) ? 16u :
                                      (base_ty->prim == MB_PRIM_U64 || base_ty->prim == MB_PRIM_I64 ||
                                       base_ty->prim == MB_PRIM_USIZE || base_ty->prim == MB_PRIM_ISIZE) ? 8u :
                                      (base_ty->prim == MB_PRIM_U32 || base_ty->prim == MB_PRIM_I32) ? 4u :
                                      (base_ty->prim == MB_PRIM_U16 || base_ty->prim == MB_PRIM_I16) ? 2u : 1u;
                    e->rt_method = mb_str_eq_cstr(e->name, "to_be_bytes") ? MB_RT_INT_TO_BE_BYTES : MB_RT_INT_TO_NE_BYTES;
                    e->resolved_ty = make_array_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), nbytes, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "reverse_bits") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_INT_REVERSE_BITS;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "next_power_of_two") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_INT_NEXT_POW2;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "checked_next_power_of_two") && e->arg_count == 0u) {
                    MbStr opt_name;
                    int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &base_ty, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_INT_CHECKED_NEXT_POW2;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "leading_zeros") || mb_str_eq_cstr(e->name, "trailing_zeros") ||
                     mb_str_eq_cstr(e->name, "count_ones")) && e->arg_count == 0u) {
                    e->rt_method = mb_str_eq_cstr(e->name, "leading_zeros") ? MB_RT_INT_LEADING_ZEROS :
                                   mb_str_eq_cstr(e->name, "trailing_zeros") ? MB_RT_INT_TRAILING_ZEROS : MB_RT_INT_COUNT_ONES;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_U32, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "widen_to") || mb_str_eq_cstr(e->name, "truncate_to")) &&
                    e->arg_count == 0u && e->type_arg_count == 1u) {
                    MbType *dst = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                    if (!resolve_type(r, dst, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                    e->rt_method = MB_RT_INT_CAST_UNSIGNED;
                    e->resolved_ty = dst;
                    return dst;
                }
                if ((mb_str_eq_cstr(e->name, "cast_signed") || mb_str_eq_cstr(e->name, "cast_unsigned")) && e->arg_count == 0u) {
                    MbPrimKind out_pk = pk;
                    if (mb_str_eq_cstr(e->name, "cast_signed")) {
                        if (pk == MB_PRIM_U8) { out_pk = MB_PRIM_I8; }
                        else if (pk == MB_PRIM_U16) { out_pk = MB_PRIM_I16; }
                        else if (pk == MB_PRIM_U32) { out_pk = MB_PRIM_I32; }
                        else if (pk == MB_PRIM_U64) { out_pk = MB_PRIM_I64; }
                        else if (pk == MB_PRIM_U128) { out_pk = MB_PRIM_I128; }
                        else if (pk == MB_PRIM_USIZE) { out_pk = MB_PRIM_ISIZE; }
                        e->rt_method = MB_RT_INT_CAST_SIGNED;
                    } else {
                        if (pk == MB_PRIM_I8) { out_pk = MB_PRIM_U8; }
                        else if (pk == MB_PRIM_I16) { out_pk = MB_PRIM_U16; }
                        else if (pk == MB_PRIM_I32) { out_pk = MB_PRIM_U32; }
                        else if (pk == MB_PRIM_I64) { out_pk = MB_PRIM_U64; }
                        else if (pk == MB_PRIM_I128) { out_pk = MB_PRIM_U128; }
                        else if (pk == MB_PRIM_ISIZE) { out_pk = MB_PRIM_USIZE; }
                        e->rt_method = MB_RT_INT_CAST_UNSIGNED;
                    }
                    e->resolved_ty = make_prim_ty(r, out_pk, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in `bool::then_some(val)` */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && base_ty->prim == MB_PRIM_BOOL &&
                mb_str_eq_cstr(e->name, "then_some") && e->arg_count == 1u) {
                MbType *vt = resolve_expr(r, e->args[0], NULL);
                MbStr opt_name;
                int32_t opt_ei;
                if (vt == NULL) { return NULL; }
                opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                          &vt, 1u, e->span, &opt_name);
                if (opt_ei < 0) { return NULL; }
                e->rt_method = MB_RT_BOOL_THEN_SOME;
                e->resolved_enum_idx = opt_ei;
                e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                return e->resolved_ty;
            }

            /* Built-in `bool::then` and `bool::then_some` */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && base_ty->prim == MB_PRIM_BOOL) {
                if (mb_str_eq_cstr(e->name, "then") && e->arg_count == 1u) {
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *ret_t;
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (ft == NULL || ft->closure_id < 0) { return NULL; }
                    if (!synthesize_closure_fn(r, ft->closure_id, NULL, 0u)) { return NULL; }
                    ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &ret_t, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_BOOL_THEN;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "then_some") && e->arg_count == 1u) {
                    MbType *vt = resolve_expr(r, e->args[0], NULL);
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (vt == NULL) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &vt, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_BOOL_THEN_SOME;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in `f32` / `f64` math methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && mb_prim_is_float(base_ty->prim)) {
                if ((mb_str_eq_cstr(e->name, "min") || mb_str_eq_cstr(e->name, "max")) && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "min") ? MB_RT_FLOAT_MIN : MB_RT_FLOAT_MAX;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "abs") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_ABS;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "floor") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_FLOOR;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "round") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_ROUND;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (mb_str_eq_cstr(e->name, "to_bits") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FLOAT_TO_BITS;
                    e->resolved_ty = make_prim_ty(r, base_ty->prim == MB_PRIM_F32 ? MB_PRIM_U32 : MB_PRIM_U64, e->span);
                    return e->resolved_ty;
                }
                if ((mb_str_eq_cstr(e->name, "to_be_bytes") || mb_str_eq_cstr(e->name, "to_le_bytes") ||
                     mb_str_eq_cstr(e->name, "to_ne_bytes")) && e->arg_count == 0u) {
                    uint64_t nbytes = (base_ty->prim == MB_PRIM_F32) ? 4u : 8u;
                    e->rt_method = mb_str_eq_cstr(e->name, "to_be_bytes")
                                       ? MB_RT_INT_TO_BE_BYTES
                                       : MB_RT_INT_TO_NE_BYTES;
                    e->resolved_ty = make_array_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), nbytes, e->span);
                    return e->resolved_ty;
                }
            }

            /* Built-in `char` / `u8` ASCII & UTF-8 methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM &&
                (base_ty->prim == MB_PRIM_CHAR || base_ty->prim == MB_PRIM_U8) &&
                e->arg_count == 0u) {
                if (mb_str_eq_cstr(e->name, "is_ascii_graphic")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_GRAPHIC;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_lowercase")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_LOWER;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_uppercase")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_UPPER;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_punctuation")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_PUNCT;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_alphabetic")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_ALPHA;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_alphanumeric")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_ALNUM;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_digit")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_DIGIT;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_hexdigit")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_HEX;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_control")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_CTRL;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "is_ascii_whitespace")) {
                    e->rt_method = MB_RT_CHAR_IS_ASCII_WS;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "to_ascii_lowercase") ||
                    mb_str_eq_cstr(e->name, "to_ascii_uppercase")) {
                    e->rt_method = mb_str_eq_cstr(e->name, "to_ascii_lowercase")
                                       ? MB_RT_CHAR_TO_ASCII_LOWER
                                       : MB_RT_CHAR_TO_ASCII_UPPER;
                    e->resolved_ty = make_prim_ty(r, base_ty->prim, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(e->name, "len_utf8")) {
                    e->rt_method = MB_RT_CHAR_LEN_UTF8;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (base_ty->prim == MB_PRIM_CHAR &&
                    (mb_str_eq_cstr(e->name, "escape_debug") || mb_str_eq_cstr(e->name, "escape_default"))) {
                    int32_t cs = find_concrete_struct(r, mb_str_from_cstr("MbEscapeDebug"));
                    if (cs < 0) { return NULL; }
                    e->rt_method = MB_RT_CHAR_ESCAPE_DEBUG;
                    e->resolved_struct_idx = cs;
                    e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbEscapeDebug"), cs, false, false, e->span);
                    return e->resolved_ty;
                }
            }
            if (base_ty != NULL && base_ty->kind == MB_TY_PRIM && base_ty->prim == MB_PRIM_CHAR &&
                mb_str_eq_cstr(e->name, "encode_utf8") && e->arg_count == 1u) {
                MbType *dst_ty = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), true, e->span);
                if (resolve_expr(r, e->args[0], dst_ty) == NULL) { return NULL; }
                e->rt_method = MB_RT_CHAR_ENCODE_UTF8;
                e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), true, e->span);
                return e->resolved_ty;
            }

            /* Built-in Option<T> / Result<T, E> methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_NAMED && base_ty->is_enum_ty && base_ty->resolved_sym_idx >= 0) {
                const MbItem *en = get_enum(r, (size_t)base_ty->resolved_sym_idx);
                if (en->is_option_enum) {
                    MbType *inner_t = en->variants[1].tuple_tys[0];
                    if ((mb_str_eq_cstr(e->name, "is_some") || mb_str_eq_cstr(e->name, "is_none")) && e->arg_count == 0u) {
                        e->rt_method = mb_str_eq_cstr(e->name, "is_some") ? MB_RT_OPT_IS_SOME : MB_RT_OPT_IS_NONE;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if (((mb_str_eq_cstr(e->name, "unwrap") || mb_str_eq_cstr(e->name, "unwrap_unchecked")) && e->arg_count == 0u) ||
                        (mb_str_eq_cstr(e->name, "expect") && e->arg_count == 1u)) {
                        if (e->arg_count == 1u && resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_OPT_UNWRAP;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = inner_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "unwrap_or") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], inner_t) == NULL) { return NULL; }
                        e->rt_method = MB_RT_OPT_UNWRAP_OR;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = inner_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "unwrap_or_default") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_OPT_UNWRAP_OR_DEFAULT;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = inner_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "copied") && e->arg_count == 0u && inner_t->kind == MB_TY_REF) {
                        MbType *val_t = inner_t->inner;
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &val_t, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_OPT_COPIED;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "is_some_and") || mb_str_eq_cstr(e->name, "is_none_or")) && e->arg_count == 1u) {
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &inner_t, 1u)) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "is_some_and") ? MB_RT_OPT_IS_SOME_AND : MB_RT_OPT_IS_NONE_OR;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "or_else") && e->arg_count == 1u) {
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, NULL, 0u)) { return NULL; }
                        e->rt_method = MB_RT_OPT_OR_ELSE;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "map_or") && e->arg_count == 2u) {
                        MbType *ft = resolve_expr(r, e->args[1], NULL);
                        MbType *ret_t;
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &inner_t, 1u)) { return NULL; }
                        ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        if (resolve_expr(r, e->args[0], ret_t) == NULL) { return NULL; }
                        e->rt_method = MB_RT_OPT_MAP_OR;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = ret_t;
                        return ret_t;
                    }
                    if (mb_str_eq_cstr(e->name, "map_or_else") && e->arg_count == 2u) {
                        MbType *dt = resolve_expr(r, e->args[0], NULL);
                        MbType *ft = resolve_expr(r, e->args[1], NULL);
                        MbType *ret_t;
                        if (dt == NULL || dt->closure_id < 0 || ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, dt->closure_id, NULL, 0u)) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &inner_t, 1u)) { return NULL; }
                        ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        e->rt_method = MB_RT_OPT_MAP_OR_ELSE;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_alt_fn_idx = get_closure(r, (size_t)dt->closure_id)->fn_idx;
                        e->resolved_ty = ret_t;
                        return ret_t;
                    }
                    if (mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *ot = resolve_expr(r, e->args[0], NULL);
                        if (ot != NULL && ot->kind == MB_TY_NAMED && ot->is_enum_ty && ot->resolved_sym_idx >= 0 &&
                            get_enum(r, (size_t)ot->resolved_sym_idx)->is_option_enum) {
                            const MbItem *oen = get_enum(r, (size_t)ot->resolved_sym_idx);
                            MbType *pair_els[2];
                            MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                            MbStr tname;
                            MbStr opt_name;
                            int32_t tsi;
                            int32_t opt_ei;
                            pair_els[0] = inner_t;
                            pair_els[1] = oen->variants[1].tuple_tys[0];
                            tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                            if (tsi < 0) { return NULL; }
                            tup->kind = MB_TY_TUPLE;
                            tup->span = e->span;
                            tup->name = tname;
                            tup->resolved_sym_idx = tsi;
                            tup->closure_id = -1;
                            tup->dyn_trait_idx = -1;
                            tup->type_arg_count = 2u;
                            tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                            tup->type_args[0] = pair_els[0];
                            tup->type_args[1] = pair_els[1];
                            opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &tup, 1u, e->span, &opt_name);
                            if (opt_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_OPT_ZIP;
                            e->resolved_struct_idx = tsi;
                            e->resolved_enum_idx = opt_ei;
                            e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "and_then") && e->arg_count == 1u) {
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *ret_t;
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &inner_t, 1u)) { return NULL; }
                        ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        if (ret_t == NULL || ret_t->kind != MB_TY_NAMED || !ret_t->is_enum_ty ||
                            ret_t->resolved_sym_idx < 0) { return NULL; }
                        e->rt_method = MB_RT_OPT_AND_THEN;
                        e->resolved_enum_idx = ret_t->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = ret_t;
                        return ret_t;
                    }
                    if (mb_str_eq_cstr(e->name, "filter") && e->arg_count == 1u) {
                        MbType *ref_in = make_ref_ty(r, inner_t, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_in, 1u)) { return NULL; }
                        e->rt_method = MB_RT_OPT_FILTER;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "ok_or") && e->arg_count == 1u) {
                        MbType *et = resolve_expr(r, e->args[0], NULL);
                        MbType *res_args[2];
                        MbStr res_name;
                        int32_t res_ei;
                        if (et == NULL) { return NULL; }
                        res_args[0] = inner_t;
                        res_args[1] = et;
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  res_args, 2u, e->span, &res_name);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_OPT_OK_OR;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                        MbType *ret_t = NULL;
                        MbStr opt_name;
                        int32_t opt_ei;
                        int32_t direct_fi = -1;
                        if (e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count >= 2u) {
                            MbResolvedPath rp;
                            if (resolve_mod_path(r, r->cur_mod_id, e->args[0]->path_segs, e->args[0]->path_seg_count, &rp) && rp.has_tail) {
                                int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                                if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                                if (sti >= 0) {
                                    MbStr cname;
                                    int32_t csi = instantiate_struct(r, sti, NULL, 0u, e->args[0]->span, &cname);
                                    if (csi >= 0) {
                                        MbType *tt = make_named_ty(r, cname, csi, false, false, e->args[0]->span);
                                        direct_fi = find_or_instantiate_method(r, tt, rp.tail_name, NULL, 0u, e->args[0]->span);
                                    }
                                }
                            }
                        } else if (e->args[0]->kind == MB_EXPR_IDENT) {
                            MbStr pref_fn = make_prefixed_name(r->arena, get_mod(r, r->cur_mod_id)->prefix, e->args[0]->name);
                            direct_fi = find_concrete_free_fn(r, pref_fn);
                            if (direct_fi < 0) { direct_fi = find_concrete_free_fn(r, e->args[0]->name); }
                        }
                        if (direct_fi >= 0) {
                            ret_t = get_fn(r, (size_t)direct_fi)->item->ret_ty;
                            opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &ret_t, 1u, e->span, &opt_name);
                            if (opt_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_OPT_MAP;
                            e->resolved_enum_idx = opt_ei;
                            e->resolved_closure_call_id = -1;
                            e->resolved_fn_idx = direct_fi;
                            e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                        {
                            MbType *ft = resolve_expr(r, e->args[0], NULL);
                            MbType *ret_hint = NULL;
                            if (ft == NULL || ft->closure_id < 0) { return NULL; }
                            if (expected != NULL && expected->kind == MB_TY_NAMED && expected->is_enum_ty &&
                                expected->resolved_sym_idx >= 0) {
                                const MbItem *een = get_enum(r, (size_t)expected->resolved_sym_idx);
                                if (een->is_option_enum) { ret_hint = een->variants[1].tuple_tys[0]; }
                            }
                            if (!synthesize_closure_fn_ret(r, ft->closure_id, &inner_t, 1u, ret_hint)) { return NULL; }
                            ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                            opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &ret_t, 1u, e->span, &opt_name);
                            if (opt_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_OPT_MAP;
                            e->resolved_enum_idx = opt_ei;
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                            e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                } else if (en->is_result_enum) {
                    MbType *ok_t = en->variants[0].tuple_tys[0];
                    if ((mb_str_eq_cstr(e->name, "is_ok") || mb_str_eq_cstr(e->name, "is_err")) && e->arg_count == 0u) {
                        e->rt_method = mb_str_eq_cstr(e->name, "is_ok") ? MB_RT_RES_IS_OK : MB_RT_RES_IS_ERR;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                        return e->resolved_ty;
                    }
                    if (((mb_str_eq_cstr(e->name, "unwrap") || mb_str_eq_cstr(e->name, "unwrap_unchecked")) && e->arg_count == 0u) ||
                        (mb_str_eq_cstr(e->name, "expect") && e->arg_count == 1u)) {
                        if (e->arg_count == 1u && resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_RES_UNWRAP;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = ok_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "unwrap_or") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], ok_t) == NULL) { return NULL; }
                        e->rt_method = MB_RT_RES_UNWRAP_OR;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = ok_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "unwrap_or_else") && e->arg_count == 1u) {
                        MbType *err_t = en->variants[1].tuple_tys[0];
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn_ret(r, ft->closure_id, &err_t, 1u, ok_t)) { return NULL; }
                        e->rt_method = MB_RT_RES_UNWRAP_OR_ELSE;
                        e->resolved_enum_idx = base_ty->resolved_sym_idx;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = ok_t;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "ok") && e->arg_count == 0u) {
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &ok_t, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_RES_OK;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                        MbType *err_t = en->variants[1].tuple_tys[0];
                        if (e->args[0]->kind == MB_EXPR_IDENT && mb_str_eq_cstr(e->args[0]->name, "Some")) {
                            MbStr opt_name;
                            int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                              &ok_t, 1u, e->span, &opt_name);
                            MbType *opt_t;
                            MbType *res_args[2];
                            MbStr res_name;
                            int32_t res_ei;
                            if (opt_ei < 0) { return NULL; }
                            opt_t = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                            res_args[0] = opt_t;
                            res_args[1] = err_t;
                            res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                      res_args, 2u, e->span, &res_name);
                            if (res_ei < 0) { return NULL; }
                            e->rt_method = MB_RT_RES_MAP_SOME;
                            e->resolved_enum_idx = res_ei;
                            e->resolved_struct_idx = opt_ei;
                            e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                            return e->resolved_ty;
                        }
                        {
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *ret_hint = NULL;
                        MbType *new_ok_t;
                        MbType *res_args[2];
                        MbStr res_name;
                        int32_t res_ei;
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (expected != NULL && expected->kind == MB_TY_NAMED && expected->is_enum_ty &&
                            expected->resolved_sym_idx >= 0) {
                            const MbItem *een = get_enum(r, (size_t)expected->resolved_sym_idx);
                            if (een->is_result_enum) { ret_hint = een->variants[0].tuple_tys[0]; }
                        }
                        if (!synthesize_closure_fn_ret(r, ft->closure_id, &ok_t, 1u, ret_hint)) { return NULL; }
                        new_ok_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        res_args[0] = new_ok_t;
                        res_args[1] = err_t;
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  res_args, 2u, e->span, &res_name);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_RES_MAP;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                        return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "map_err") && e->arg_count == 1u) {
                        MbType *err_t = en->variants[1].tuple_tys[0];
                        MbType *ft;
                        MbType *new_err_t;
                        MbType *res_args[2];
                        MbStr res_name;
                        int32_t res_ei;
                        /* Allow passing an enum tuple variant constructor (e.g. `.map_err(Refused::KeyEncoding)`) */
                        if (e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count >= 2u) {
                            MbExpr *cl = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            MbParam *cp = (MbParam *)mb_arena_alloc(r->arena, sizeof(MbParam), 8u);
                            MbExpr *call = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            MbExpr *arg = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            MbExpr **cargs = (MbExpr **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbExpr *), 8u);
                            cp->name = mb_str_from_cstr("__mb_mev");
                            cp->span = e->args[0]->span;
                            arg->kind = MB_EXPR_IDENT;
                            arg->name = cp->name;
                            arg->span = e->args[0]->span;
                            arg->resolved_fn_idx = -1; arg->resolved_struct_idx = -1;
                            arg->resolved_enum_idx = -1; arg->resolved_variant_idx = -1;
                            arg->resolved_closure_id = -1; arg->resolved_closure_call_id = -1;
                            arg->resolved_try_ret_enum_idx = -1;
                            cargs[0] = arg;
                            call->kind = MB_EXPR_CALL;
                            call->callee = e->args[0];
                            call->args = cargs;
                            call->arg_count = 1u;
                            call->span = e->args[0]->span;
                            call->resolved_fn_idx = -1; call->resolved_struct_idx = -1;
                            call->resolved_enum_idx = -1; call->resolved_variant_idx = -1;
                            call->resolved_closure_id = -1; call->resolved_closure_call_id = -1;
                            call->resolved_try_ret_enum_idx = -1;
                            cl->kind = MB_EXPR_CLOSURE;
                            cl->span = e->args[0]->span;
                            cl->closure_params = cp;
                            cl->closure_param_count = 1u;
                            cl->lhs = call;
                            cl->resolved_fn_idx = -1; cl->resolved_struct_idx = -1;
                            cl->resolved_enum_idx = -1; cl->resolved_variant_idx = -1;
                            cl->resolved_closure_id = -1; cl->resolved_closure_call_id = -1;
                            cl->resolved_try_ret_enum_idx = -1;
                            e->args[0] = cl;
                        }
                        ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &err_t, 1u)) { return NULL; }
                        new_err_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        res_args[0] = ok_t;
                        res_args[1] = new_err_t;
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  res_args, 2u, e->span, &res_name);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_RES_MAP_ERR;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
            }

            /* Built-in Cell<T> / NonNull<T> / MaybeUninit<T> / Layout / Duration / Atomic* / Formatter / MbThreadLocal methods */
            if (base_ty != NULL && base_ty->kind == MB_TY_NAMED && !base_ty->is_enum_ty && base_ty->resolved_sym_idx >= 0) {
                const MbItem *st = get_struct(r, (size_t)base_ty->resolved_sym_idx);
                if (mb_str_eq_cstr(st->name, "MbUtf8Error") && e->arg_count == 0u) {
                    if (mb_str_eq_cstr(e->name, "valid_up_to")) {
                        e->rt_method = MB_RT_UTF8_ERR_VALID_UP_TO;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "error_len")) {
                        MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &us, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_UTF8_ERR_ERROR_LEN;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbEscapeDebug") && mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_ITER_LEN;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbChars")) {
                    if (mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                        MbType *ch_t = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &ch_t, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_CHARS_NEXT;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "as_str") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_CHARS_AS_STR;
                        e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "all") && e->arg_count == 1u) {
                        MbType *ch_t = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                        if (e->args[0]->kind == MB_EXPR_IDENT) {
                            MbStr pref_fn = make_prefixed_name(r->arena, get_mod(r, r->cur_mod_id)->prefix, e->args[0]->name);
                            int32_t fi = find_concrete_free_fn(r, pref_fn);
                            if (fi < 0) { fi = find_concrete_free_fn(r, e->args[0]->name); }
                            if (fi >= 0) {
                                e->rt_method = MB_RT_CHARS_ALL;
                                e->resolved_fn_idx = fi;
                                e->resolved_closure_call_id = -1;
                                e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                                return e->resolved_ty;
                            }
                        }
                        {
                            MbType *ft = resolve_expr(r, e->args[0], NULL);
                            if (ft == NULL || ft->closure_id < 0) { return NULL; }
                            if (!synthesize_closure_fn(r, ft->closure_id, &ch_t, 1u)) { return NULL; }
                            e->rt_method = MB_RT_CHARS_ALL;
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                            e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "clone") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_CHARS_CLONE;
                        e->resolved_ty = base_ty;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "rfold") && e->arg_count == 2u) {
                        MbType *acc_t = resolve_expr(r, e->args[0], NULL);
                        MbType *ft = resolve_expr(r, e->args[1], NULL);
                        MbType *cargs[2];
                        MbType *ret_t;
                        if (acc_t == NULL || ft == NULL || ft->closure_id < 0) { return NULL; }
                        /* If init is a tuple containing untyped int 0 and enclosing fn returns usize, prefer usize */
                        if (acc_t->kind == MB_TY_TUPLE && e->args[0]->kind == MB_EXPR_TUPLE &&
                            r->cur_fn != NULL && r->cur_fn->ret_ty != NULL &&
                            r->cur_fn->ret_ty->kind == MB_TY_PRIM && r->cur_fn->ret_ty->prim == MB_PRIM_USIZE &&
                            e->args[0]->elem_count >= 1u && e->args[0]->elems[0]->kind == MB_EXPR_INT &&
                            e->args[0]->elems[0]->int_suffix == MB_PRIM_NONE) {
                            MbType **nels = (MbType **)mb_arena_alloc_array(r->arena, acc_t->type_arg_count, sizeof(MbType *), 8u);
                            MbStr tname;
                            int32_t tsi;
                            size_t ti;
                            e->args[0]->elems[0]->resolved_ty = r->cur_fn->ret_ty;
                            nels[0] = r->cur_fn->ret_ty;
                            for (ti = 1u; ti < acc_t->type_arg_count; ti += 1u) {
                                nels[ti] = acc_t->type_args[ti];
                            }
                            tsi = ensure_tuple_struct(r, nels, acc_t->type_arg_count, e->args[0]->span, &tname);
                            if (tsi < 0) { return NULL; }
                            acc_t->name = tname;
                            acc_t->resolved_sym_idx = tsi;
                            acc_t->type_args = nels;
                        }
                        cargs[0] = acc_t;
                        cargs[1] = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                        if (!synthesize_closure_fn(r, ft->closure_id, cargs, 2u)) { return NULL; }
                        ret_t = get_fn(r, (size_t)get_closure(r, (size_t)ft->closure_id)->fn_idx)->item->ret_ty;
                        e->rt_method = MB_RT_CHARS_RFOLD;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = ret_t;
                        return ret_t;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbStrSplitIter")) {
                    if (mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                        MbType *str_r = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &str_r, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_STR_SPLIT_NEXT;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbLines")) {
                    if (mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                        MbType *str_r = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &str_r, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_LINES_NEXT;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbCharIndices")) {
                    if (mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                        MbType *pair_els[2];
                        MbStr tname;
                        MbStr opt_name;
                        int32_t tsi;
                        int32_t opt_ei;
                        MbType *tup;
                        pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        pair_els[1] = make_prim_ty(r, MB_PRIM_CHAR, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &tup, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_CHAR_INDICES_NEXT;
                        e->resolved_struct_idx = tsi;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "Windows__", 9u) == 0 && st->field_count >= 1u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    if (mb_str_eq_cstr(e->name, "filter") && e->arg_count == 1u) {
                        MbType *win_sl = make_slice_ty(r, st->fields[0].ty->inner, false, e->span);
                        MbType *ref_sl = make_ref_ty(r, win_sl, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_sl, 1u)) { return NULL; }
                        e->rt_method = MB_RT_ITER_FROM_FN;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "count") && e->arg_count == 0u &&
                        e->lhs != NULL && e->lhs->kind == MB_EXPR_METHOD_CALL &&
                        mb_str_eq_cstr(e->lhs->name, "filter") && e->lhs->resolved_fn_idx >= 0) {
                        e->rt_method = MB_RT_WIN_FILTER_COUNT;
                        e->resolved_fn_idx = e->lhs->resolved_fn_idx;
                        e->resolved_closure_call_id = e->lhs->resolved_closure_call_id;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len >= 7u && memcmp(st->name.ptr, "NonZero", 7u) == 0 &&
                    st->field_count == 1u && mb_str_eq_cstr(e->name, "get") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_CELL_GET;
                    e->resolved_ty = st->fields[0].ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbLayout")) {
                    if (mb_str_eq_cstr(e->name, "size") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_LAYOUT_SIZE;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "align") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_LAYOUT_ALIGN;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "pad_to_align") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_LAYOUT_PAD;
                        e->resolved_ty = base_ty;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "extend") && e->arg_count == 1u) {
                        MbType *pair_els[2];
                        MbStr tname;
                        int32_t tsi;
                        MbType *tup;
                        MbType *args2[2];
                        MbStr rname;
                        int32_t rei;
                        if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                        pair_els[0] = base_ty;
                        pair_els[1] = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        args2[0] = tup;
                        args2[1] = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        rei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                               args2, 2u, e->span, &rname);
                        if (rei < 0) { return NULL; }
                        e->rt_method = MB_RT_LAYOUT_EXTEND;
                        e->resolved_struct_idx = tsi;
                        e->resolved_enum_idx = rei;
                        e->resolved_ty = make_named_ty(r, rname, rei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbSimdMask") && mb_str_eq_cstr(e->name, "to_bitmask") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_SIMD_TO_BITMASK;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_U64, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbDuration") && mb_str_eq_cstr(e->name, "as_nanos") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_DUR_AS_NANOS;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_U128, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbDuration") && mb_str_eq_cstr(e->name, "saturating_sub") && e->arg_count == 1u) {
                    if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                    e->rt_method = MB_RT_DUR_SAT_SUB;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbOrdering") && mb_str_eq_cstr(e->name, "then_with") && e->arg_count == 1u) {
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) { return NULL; }
                    if (!synthesize_closure_fn_ret(r, ft->closure_id, NULL, 0u, base_ty)) { return NULL; }
                    e->rt_method = MB_RT_ORD_THEN_WITH;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = base_ty;
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbFmtFormatter")) {
                    if ((mb_str_eq_cstr(e->name, "write_str") || mb_str_eq_cstr(e->name, "write_char") ||
                         mb_str_eq_cstr(e->name, "write_fmt")) && e->arg_count == 1u) {
                        int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                        MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        MbType *args2[2];
                        MbStr cname;
                        int32_t idx;
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        args2[0] = unit_t;
                        args2[1] = unit_t;
                        idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                        if (idx < 0) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "write_str")
                                           ? MB_RT_FMT_WRITE_STR
                                           : MB_RT_FMT_DEBUG_FINISH;
                        e->resolved_enum_idx = idx;
                        e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "debug_tuple") || mb_str_eq_cstr(e->name, "debug_struct") ||
                        mb_str_eq_cstr(e->name, "debug_list") || mb_str_eq_cstr(e->name, "debug_set") ||
                        mb_str_eq_cstr(e->name, "debug_map") || mb_str_eq_cstr(e->name, "field") ||
                        mb_str_eq_cstr(e->name, "field_with") || mb_str_eq_cstr(e->name, "entry") ||
                        mb_str_eq_cstr(e->name, "entries") || mb_str_eq_cstr(e->name, "key") ||
                        mb_str_eq_cstr(e->name, "value")) {
                        size_t ai;
                        for (ai = 0u; ai < e->arg_count; ai += 1u) {
                            if (resolve_expr(r, e->args[ai], NULL) == NULL) { return NULL; }
                        }
                        e->rt_method = MB_RT_FMT_DEBUG_BUILDER;
                        e->resolved_ty = make_ref_ty(r, base_ty, true, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "finish") || mb_str_eq_cstr(e->name, "finish_non_exhaustive")) &&
                        e->arg_count == 0u) {
                        int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                        MbType *unit_t = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        MbType *args2[2];
                        MbStr cname;
                        int32_t idx;
                        args2[0] = unit_t;
                        args2[1] = unit_t;
                        idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                        if (idx < 0) { return NULL; }
                        e->rt_method = MB_RT_FMT_DEBUG_FINISH;
                        e->resolved_enum_idx = idx;
                        e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbString") &&
                    mb_str_eq_cstr(e->name, "as_str") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_STRING_AS_STR;
                    e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbFmtArguments") &&
                    mb_str_eq_cstr(e->name, "as_str") && e->arg_count == 0u) {
                    MbType *str_t = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), false, e->span);
                    MbStr opt_name;
                    int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                      &str_t, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_FMT_ARGS_AS_STR;
                    e->resolved_enum_idx = opt_ei;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (mb_str_eq_cstr(st->name, "MbFmtArguments") &&
                    mb_str_eq_cstr(e->name, "estimated_capacity") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_FMT_ARGS_ESTIMATED_CAPACITY;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    return e->resolved_ty;
                }
                if (is_simd_struct_ty(r, base_ty, NULL, NULL)) {
                    MbType *el_t = st->fields[0].ty->inner;
                    size_t lanes = st->fields[0].ty->array_len;
                    if (mb_str_eq_cstr(e->name, "to_array") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_SIMD_TO_ARRAY;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = make_array_ty(r, el_t, lanes, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "as_array") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_SIMD_AS_ARRAY;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = make_ref_ty(r, make_array_ty(r, el_t, lanes, e->span), false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "to_ne_bytes") && e->arg_count == 0u) {
                        size_t esz = (el_t->kind == MB_TY_PRIM && (el_t->prim == MB_PRIM_U8 || el_t->prim == MB_PRIM_I8)) ? 1u :
                                     (el_t->kind == MB_TY_PRIM && (el_t->prim == MB_PRIM_U16 || el_t->prim == MB_PRIM_I16)) ? 2u :
                                     (el_t->kind == MB_TY_PRIM && (el_t->prim == MB_PRIM_U64 || el_t->prim == MB_PRIM_I64)) ? 8u : 4u;
                        MbStr bname;
                        int32_t bsi = ensure_simd_struct(r, make_prim_ty(r, MB_PRIM_U8, e->span), lanes * esz, e->span, &bname);
                        if (bsi < 0) { return NULL; }
                        e->rt_method = MB_RT_SIMD_TO_NE_BYTES;
                        e->resolved_struct_idx = bsi;
                        e->resolved_array_len = lanes * esz;
                        e->resolved_ty = make_named_ty(r, bname, bsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "interleave") && e->arg_count == 1u) {
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbStr tname;
                        int32_t tsi;
                        if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                        pair_els[0] = base_ty;
                        pair_els[1] = base_ty;
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        e->rt_method = MB_RT_SIMD_INTERLEAVE;
                        e->resolved_struct_idx = tsi;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = tup;
                        return tup;
                    }
                    if (mb_str_eq_cstr(e->name, "cast") && e->arg_count == 0u) {
                        MbType *dst_el = NULL;
                        if (e->type_arg_count == 1u && e->type_args[0] != NULL) {
                            dst_el = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                            if (!resolve_type(r, dst_el, r->cur_mod_id, r->cur_self_ty)) { return NULL; }
                        } else if (expected != NULL) {
                            MbType *eel = NULL;
                            size_t elanes = 0u;
                            if (is_simd_struct_ty(r, expected, &eel, &elanes)) {
                                dst_el = eel;
                            }
                        }
                        if (dst_el != NULL) {
                            MbStr sname;
                            int32_t ssi = ensure_simd_struct(r, dst_el, lanes, e->span, &sname);
                            if (ssi < 0) { return NULL; }
                            e->rt_method = MB_RT_SIMD_CAST;
                            e->resolved_struct_idx = ssi;
                            e->resolved_array_len = lanes;
                            e->resolved_ty = make_named_ty(r, sname, ssi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "reduce_sum") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_SIMD_REDUCE_SUM;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = st->fields[0].ty->inner;
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "simd_eq") || mb_str_eq_cstr(e->name, "simd_ne")) && e->arg_count == 1u) {
                        int32_t mcs = find_concrete_struct(r, mb_str_from_cstr("MbSimdMask"));
                        if (resolve_expr(r, e->args[0], base_ty) == NULL || mcs < 0) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "simd_eq") ? MB_RT_SIMD_EQ : MB_RT_SIMD_NE;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = make_named_ty(r, mb_str_from_cstr("MbSimdMask"), mcs, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "swizzle_dyn") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                        e->rt_method = MB_RT_SIMD_SWIZZLE_DYN;
                        e->resolved_array_len = lanes;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "rotate_elements_left") ||
                         mb_str_eq_cstr(e->name, "rotate_elements_right")) && e->arg_count == 0u) {
                        size_t shift = 1u;
                        if (e->type_arg_count >= 1u) {
                            MbType *t0 = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                            if (resolve_type(r, t0, r->cur_mod_id, r->cur_self_ty) && t0->kind == MB_TY_CONST_VAL) {
                                shift = t0->array_len;
                            }
                        }
                        e->rt_method = mb_str_eq_cstr(e->name, "rotate_elements_left")
                                           ? MB_RT_SIMD_ROTATE_LEFT : MB_RT_SIMD_ROTATE_RIGHT;
                        e->resolved_array_len = shift;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                }
                if (mb_str_eq_cstr(st->name, "MbAtomicU8") || mb_str_eq_cstr(st->name, "MbAtomicU32") ||
                    mb_str_eq_cstr(st->name, "MbAtomicU64") ||
                    mb_str_eq_cstr(st->name, "MbAtomicUsize") || mb_str_eq_cstr(st->name, "MbAtomicIsize") ||
                    mb_str_eq_cstr(st->name, "MbAtomicBool")) {
                    MbPrimKind pk = mb_str_eq_cstr(st->name, "MbAtomicU8") ? MB_PRIM_U8 :
                                    mb_str_eq_cstr(st->name, "MbAtomicU32") ? MB_PRIM_U32 :
                                    mb_str_eq_cstr(st->name, "MbAtomicU64") ? MB_PRIM_U64 :
                                    mb_str_eq_cstr(st->name, "MbAtomicUsize") ? MB_PRIM_USIZE :
                                    mb_str_eq_cstr(st->name, "MbAtomicIsize") ? MB_PRIM_ISIZE : MB_PRIM_BOOL;
                    MbType *vt = make_prim_ty(r, pk, e->span);
                    if (mb_str_eq_cstr(e->name, "load") && e->arg_count >= 1u) {
                        if (resolve_expr(r, e->args[0], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_ATOMIC_LOAD;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "store") && e->arg_count >= 2u) {
                        if (resolve_expr(r, e->args[0], vt) == NULL || resolve_expr(r, e->args[1], NULL) == NULL) { return NULL; }
                        e->rt_method = MB_RT_ATOMIC_STORE;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "fetch_add") || mb_str_eq_cstr(e->name, "fetch_sub") ||
                         mb_str_eq_cstr(e->name, "swap") || mb_str_eq_cstr(e->name, "fetch_and") ||
                         mb_str_eq_cstr(e->name, "fetch_or") || mb_str_eq_cstr(e->name, "fetch_xor")) &&
                        e->arg_count >= 2u) {
                        if (resolve_expr(r, e->args[0], vt) == NULL || resolve_expr(r, e->args[1], NULL) == NULL) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "fetch_add") ? MB_RT_ATOMIC_FETCH_ADD :
                                       mb_str_eq_cstr(e->name, "fetch_sub") ? MB_RT_ATOMIC_FETCH_SUB :
                                       mb_str_eq_cstr(e->name, "swap") ? MB_RT_ATOMIC_SWAP :
                                       mb_str_eq_cstr(e->name, "fetch_and") ? MB_RT_ATOMIC_FETCH_AND :
                                       mb_str_eq_cstr(e->name, "fetch_or") ? MB_RT_ATOMIC_FETCH_OR : MB_RT_ATOMIC_FETCH_XOR;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "compare_exchange") ||
                         mb_str_eq_cstr(e->name, "compare_exchange_weak")) && e->arg_count >= 4u) {
                        int32_t eti = find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result"));
                        MbType *args2[2];
                        MbStr cname;
                        int32_t idx;
                        if (resolve_expr(r, e->args[0], vt) == NULL ||
                            resolve_expr(r, e->args[1], vt) == NULL ||
                            resolve_expr(r, e->args[2], NULL) == NULL ||
                            resolve_expr(r, e->args[3], NULL) == NULL) { return NULL; }
                        args2[0] = vt;
                        args2[1] = vt;
                        idx = instantiate_enum(r, eti, args2, 2u, e->span, &cname);
                        if (idx < 0) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "compare_exchange")
                                           ? MB_RT_ATOMIC_CAS : MB_RT_ATOMIC_CAS_WEAK;
                        e->resolved_ty = make_named_ty(r, cname, idx, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 12u && memcmp(st->name.ptr, "UnsafeCell__", 12u) == 0 && st->field_count == 1u) {
                    MbType *vt = st->fields[0].ty;
                    if (mb_str_eq_cstr(e->name, "get") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_UNSAFE_CELL_GET;
                        e->resolved_ty = make_raw_ptr_ty(r, vt, true, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "into_inner") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_CELL_GET;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 6u && memcmp(st->name.ptr, "Cell__", 6u) == 0 && st->field_count == 1u) {
                    MbType *vt = st->fields[0].ty;
                    if (mb_str_eq_cstr(e->name, "get") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_CELL_GET;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "set") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], vt) == NULL) { return NULL; }
                        e->rt_method = MB_RT_CELL_SET;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "replace") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], vt) == NULL) { return NULL; }
                        e->rt_method = MB_RT_CELL_REPLACE;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "NonNull__", 9u) == 0 && st->field_count == 1u) {
                    if (mb_str_eq_cstr(e->name, "as_ptr") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_NONNULL_AS_PTR;
                        e->resolved_ty = st->fields[0].ty;
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "as_ref") || mb_str_eq_cstr(e->name, "as_mut")) &&
                        e->arg_count == 0u && st->fields[0].ty != NULL &&
                        st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                        bool is_mut = mb_str_eq_cstr(e->name, "as_mut");
                        e->rt_method = MB_RT_NONNULL_AS_REF;
                        if (st->fields[0].ty->inner != NULL && st->fields[0].ty->inner->kind == MB_TY_SLICE) {
                            e->resolved_ty = make_slice_ty(r, st->fields[0].ty->inner->inner, is_mut, e->span);
                        } else {
                            e->resolved_ty = make_ref_ty(r, st->fields[0].ty->inner, is_mut, e->span);
                        }
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "cast") && e->arg_count == 0u &&
                        (e->type_arg_count == 1u || e->type_arg_count == 0u)) {
                        if (e->type_arg_count == 0u) {
                            if (expected != NULL && expected->kind == MB_TY_NAMED && !expected->is_enum_ty &&
                                expected->resolved_sym_idx >= 0 && expected->name.len > 9u &&
                                memcmp(expected->name.ptr, "NonNull__", 9u) == 0) {
                                e->rt_method = MB_RT_NONNULL_CAST;
                                e->resolved_struct_idx = expected->resolved_sym_idx;
                                e->resolved_ty = expected;
                                return expected;
                            }
                            {
                                int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("NonNull"));
                                MbType *dst = (st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR &&
                                               st->fields[0].ty->inner != NULL && st->fields[0].ty->inner->kind == MB_TY_SLICE)
                                                  ? st->fields[0].ty->inner->inner
                                                  : make_prim_ty(r, MB_PRIM_U8, e->span);
                                MbStr cname;
                                int32_t csi;
                                if (sti < 0) { return NULL; }
                                csi = instantiate_struct(r, sti, &dst, 1u, e->span, &cname);
                                if (csi < 0) { return NULL; }
                                e->rt_method = MB_RT_NONNULL_CAST;
                                e->resolved_struct_idx = csi;
                                e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                        {
                        MbType *dst = mb_clone_type_subst(r->arena, e->type_args[0], NULL);
                        int32_t sti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("NonNull"));
                        MbStr cname;
                        int32_t csi;
                        if (!resolve_type(r, dst, r->cur_mod_id, r->cur_self_ty) || sti < 0) { return NULL; }
                        csi = instantiate_struct(r, sti, &dst, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_NONNULL_CAST;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "addr") && e->arg_count == 0u) {
                        int32_t cs = find_concrete_struct(r, mb_str_from_cstr("NonZeroUsize"));
                        if (cs >= 0) {
                            e->rt_method = MB_RT_NONNULL_CAST;
                            e->resolved_struct_idx = cs;
                            e->resolved_ty = make_named_ty(r, mb_str_from_cstr("NonZeroUsize"), cs, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if ((mb_str_eq_cstr(e->name, "add") || mb_str_eq_cstr(e->name, "sub") ||
                         mb_str_eq_cstr(e->name, "offset") || mb_str_eq_cstr(e->name, "byte_add") ||
                         mb_str_eq_cstr(e->name, "byte_sub")) && e->arg_count == 1u) {
                        MbPrimKind arg_pk = mb_str_eq_cstr(e->name, "offset") ? MB_PRIM_ISIZE : MB_PRIM_USIZE;
                        if (resolve_expr(r, e->args[0], make_prim_ty(r, arg_pk, e->args[0]->span)) == NULL) { return NULL; }
                        if (mb_str_eq_cstr(e->name, "add")) { e->rt_method = MB_RT_NONNULL_ADD; }
                        else if (mb_str_eq_cstr(e->name, "sub")) { e->rt_method = MB_RT_NONNULL_SUB; }
                        else if (mb_str_eq_cstr(e->name, "offset")) { e->rt_method = MB_RT_NONNULL_OFFSET; }
                        else if (mb_str_eq_cstr(e->name, "byte_add")) { e->rt_method = MB_RT_NONNULL_BYTE_ADD; }
                        else { e->rt_method = MB_RT_NONNULL_BYTE_SUB; }
                        e->resolved_struct_idx = base_ty->resolved_sym_idx;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                }
                if (st->name.len > 10u && memcmp(st->name.ptr, "OnceLock__", 10u) == 0 && st->field_count >= 2u) {
                    MbType *vt = st->fields[0].ty;
                    if (mb_str_eq_cstr(e->name, "get") && e->arg_count == 0u) {
                        MbType *ref_vt = make_ref_ty(r, vt, false, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &ref_vt, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_ONCELOCK_GET;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "set") && e->arg_count == 1u) {
                        MbType *r_args[2];
                        MbStr res_name;
                        int32_t res_ei;
                        if (resolve_expr(r, e->args[0], vt) == NULL) { return NULL; }
                        r_args[0] = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                        r_args[1] = vt;
                        res_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")),
                                                  r_args, 2u, e->span, &res_name);
                        if (res_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_ONCELOCK_SET;
                        e->resolved_enum_idx = res_ei;
                        e->resolved_ty = make_named_ty(r, res_name, res_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "get_or_init") && e->arg_count == 1u) {
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL) { return NULL; }
                        if (ft->closure_id >= 0) {
                            if (!synthesize_closure_fn(r, ft->closure_id, NULL, 0u)) { return NULL; }
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        }
                        e->rt_method = MB_RT_ONCELOCK_GET_OR_INIT;
                        e->resolved_ty = make_ref_ty(r, vt, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 13u && memcmp(st->name.ptr, "MaybeUninit__", 13u) == 0 && st->field_count == 1u) {
                    MbType *vt = st->fields[0].ty;
                    if (mb_str_eq_cstr(e->name, "write") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], vt) == NULL) { return NULL; }
                        e->rt_method = MB_RT_MAYBEUNINIT_WRITE;
                        e->resolved_ty = make_ref_ty(r, vt, true, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "assume_init") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_MAYBEUNINIT_ASSUME_INIT;
                        e->resolved_ty = vt;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "as_ptr") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_MAYBEUNINIT_AS_PTR;
                        e->resolved_ty = make_raw_ptr_ty(r, vt, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "as_mut_ptr") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_MAYBEUNINIT_AS_MUT_PTR;
                        e->resolved_ty = make_raw_ptr_ty(r, vt, true, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 8u && memcmp(st->name.ptr, "Chunks__", 8u) == 0 && st->field_count == 3u) {
                    if (mb_str_eq_cstr(e->name, "enumerate") && e->arg_count == 0u) {
                        int32_t esti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("EnumChunks"));
                        MbStr cname;
                        int32_t csi;
                        if (esti < 0) { return NULL; }
                        csi = instantiate_struct(r, esti, &st->fields[0].ty->inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_SLICE_CHUNKS;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if ((st->name.len > 13u && memcmp(st->name.ptr, "ChunksExact__", 13u) == 0) ||
                    (st->name.len > 16u && memcmp(st->name.ptr, "ChunksExactMut__", 16u) == 0)) {
                    bool is_m = (st->name.len > 16u && memcmp(st->name.ptr, "ChunksExactMut__", 16u) == 0);
                    if ((mb_str_eq_cstr(e->name, "into_remainder") || mb_str_eq_cstr(e->name, "remainder")) &&
                        e->arg_count == 0u && st->field_count >= 1u &&
                        st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                        e->rt_method = MB_RT_CHUNKS_REMAINDER;
                        e->resolved_ty = make_slice_ty(r, st->fields[0].ty->inner, is_m, e->span);
                        return e->resolved_ty;
                    }
                    if (is_m && mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *bt_arg = resolve_expr(r, e->args[0], NULL);
                        MbType *b_el = NULL;
                        bool b_is_arr = false;
                        size_t b_arr_len = 0u;
                        if (bt_arg == NULL) { return NULL; }
                        if (bt_arg->kind == MB_TY_SLICE) {
                            b_el = bt_arg->inner;
                        } else if (bt_arg->kind == MB_TY_REF && bt_arg->inner != NULL &&
                                   bt_arg->inner->kind == MB_TY_ARRAY) {
                            b_el = bt_arg->inner->inner;
                            b_is_arr = true;
                            b_arr_len = bt_arg->inner->array_len;
                        } else if (bt_arg->kind == MB_TY_ARRAY) {
                            b_el = bt_arg->inner;
                            b_is_arr = true;
                            b_arr_len = bt_arg->array_len;
                        }
                        if (b_el != NULL) {
                            MbType *zargs[2];
                            MbStr zname;
                            int32_t zsi;
                            zargs[0] = b_el;
                            zargs[1] = st->fields[0].ty->inner;
                            zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipChunksMutImm")),
                                                     zargs, 2u, e->span, &zname);
                            if (zsi < 0) { return NULL; }
                            e->rt_method = MB_RT_ITER_ZIP;
                            e->is_array_index = b_is_arr;
                            e->resolved_array_len = b_arr_len;
                            e->resolved_struct_idx = zsi;
                            e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if (!is_m && mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *bt_arg = resolve_expr(r, e->args[0], NULL);
                        if (bt_arg != NULL && bt_arg->kind == MB_TY_NAMED && !bt_arg->is_enum_ty &&
                            bt_arg->resolved_sym_idx >= 0) {
                            const MbItem *bst = get_struct(r, (size_t)bt_arg->resolved_sym_idx);
                            if (bst->name.len > 13u && memcmp(bst->name.ptr, "ChunksExact__", 13u) == 0 &&
                                bst->field_count >= 3u && bst->fields[0].ty->kind == MB_TY_RAW_PTR) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipChunks")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (st->name.len > 11u && memcmp(st->name.ptr, "Enumerate__", 11u) == 0 && st->field_count >= 1u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    if (mb_str_eq_cstr(e->name, "filter") && e->arg_count == 1u) {
                        MbType *el_t = st->fields[0].ty->inner;
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbType *ref_tup;
                        MbStr tname;
                        int32_t tsi;
                        MbType *ft;
                        MbType *fargs[2];
                        MbStr fname;
                        int32_t fsi;
                        pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        pair_els[1] = make_ref_ty(r, el_t, false, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        ref_tup = make_ref_ty(r, tup, false, e->span);
                        ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "Enumerate::filter requires a closure predicate");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_tup, 1u)) { return NULL; }
                        fargs[0] = el_t;
                        fargs[1] = ft;
                        fsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("EnumFilterIter")),
                                                 fargs, 2u, e->span, &fname);
                        if (fsi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_FILTER;
                        e->resolved_struct_idx = fsi;
                        e->resolved_ty = make_named_ty(r, fname, fsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 16u && memcmp(st->name.ptr, "EnumFilterIter__", 16u) == 0 && st->field_count == 3u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR &&
                    st->fields[2].ty != NULL && st->fields[2].ty->closure_id >= 0) {
                    if (mb_str_eq_cstr(e->name, "nth") && e->arg_count == 1u) {
                        MbType *el_t = st->fields[0].ty->inner;
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbStr tname;
                        MbStr opt_name;
                        int32_t tsi;
                        int32_t opt_ei;
                        if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) { return NULL; }
                        pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        pair_els[1] = make_ref_ty(r, el_t, false, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &tup, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_NTH;
                        e->resolved_fn_idx = get_closure(r, (size_t)st->fields[2].ty->closure_id)->fn_idx;
                        e->resolved_struct_idx = tsi;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (((st->name.len > 12u && memcmp(st->name.ptr, "FilterIter__", 12u) == 0) ||
                     (st->name.len > 15u && memcmp(st->name.ptr, "TakeWhileIter__", 15u) == 0) ||
                     (st->name.len > 18u && memcmp(st->name.ptr, "RevTakeWhileIter__", 18u) == 0)) &&
                    st->field_count == 3u && st->fields[2].ty != NULL && st->fields[2].ty->closure_id >= 0) {
                    if (mb_str_eq_cstr(e->name, "count") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_ITER_COUNT;
                        e->resolved_fn_idx = get_closure(r, (size_t)st->fields[2].ty->closure_id)->fn_idx;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                }
                if (((st->name.len > 18u && memcmp(st->name.ptr, "ZipTakeWhileIter__", 18u) == 0) ||
                     (st->name.len > 21u && memcmp(st->name.ptr, "RevZipTakeWhileIter__", 21u) == 0)) &&
                    st->field_count == 5u && st->fields[4].ty != NULL && st->fields[4].ty->closure_id >= 0) {
                    if (mb_str_eq_cstr(e->name, "count") && e->arg_count == 0u) {
                        MbType *pair_els[2];
                        MbStr tname;
                        int32_t tsi;
                        pair_els[0] = make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                        pair_els[1] = make_ref_ty(r, st->fields[2].ty->inner, false, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_COUNT;
                        e->resolved_fn_idx = get_closure(r, (size_t)st->fields[4].ty->closure_id)->fn_idx;
                        e->resolved_struct_idx = tsi;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                }
                if (((st->name.len > 9u && memcmp(st->name.ptr, "ZipIter__", 9u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "RevZipIter__", 12u) == 0)) &&
                    (mb_str_eq_cstr(e->name, "all") || mb_str_eq_cstr(e->name, "any")) && e->arg_count == 1u &&
                    st->field_count >= 4u) {
                    bool is_any = mb_str_eq_cstr(e->name, "any");
                    bool is_zm = (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0);
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    MbType *tup;
                    MbType *ft;
                    pair_els[0] = make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                    pair_els[1] = make_ref_ty(r, st->fields[2].ty->inner, is_zm, e->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) { return NULL; }
                    if (!synthesize_closure_fn(r, ft->closure_id, &tup, 1u)) { return NULL; }
                    e->rt_method = is_any ? MB_RT_ITER_ANY : MB_RT_ITER_ALL;
                    e->resolved_struct_idx = tsi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                    e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                    return e->resolved_ty;
                }
                if (((st->name.len > 9u && memcmp(st->name.ptr, "ZipIter__", 9u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "RevZipIter__", 12u) == 0)) &&
                    st->field_count == 4u) {
                    bool is_rev = (st->name.len > 12u && memcmp(st->name.ptr, "RevZipIter__", 12u) == 0);
                    bool is_zm = (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0);
                    if (mb_str_eq_cstr(e->name, "enumerate") && e->arg_count == 0u) {
                        MbType *zargs[2];
                        MbStr zname;
                        int32_t zsi;
                        zargs[0] = st->fields[0].ty->inner;
                        zargs[1] = st->fields[2].ty->inner;
                        zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_zm ? "EnumZipIterMut" : "EnumZipIter")),
                                                 zargs, 2u, e->span, &zname);
                        if (zsi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_ZIP;
                        e->resolved_struct_idx = zsi;
                        e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "take_while") && e->arg_count == 1u) {
                        MbType *a_el = st->fields[0].ty->inner;
                        MbType *b_el = st->fields[2].ty->inner;
                        MbType *pair_els[2];
                        MbType *tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        MbType *ref_tup;
                        MbStr tname;
                        int32_t tsi;
                        MbType *ft;
                        MbType *zargs[3];
                        MbStr zname;
                        int32_t zsi;
                        pair_els[0] = make_ref_ty(r, a_el, false, e->span);
                        pair_els[1] = make_ref_ty(r, b_el, false, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        ref_tup = make_ref_ty(r, tup, false, e->span);
                        ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_tup, 1u)) { return NULL; }
                        zargs[0] = a_el;
                        zargs[1] = b_el;
                        zargs[2] = ft;
                        zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_rev ? "RevZipTakeWhileIter" : "ZipTakeWhileIter")),
                                                 zargs, 3u, e->span, &zname);
                        if (zsi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_TAKE_WHILE;
                        e->resolved_struct_idx = zsi;
                        e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (((st->name.len > 13u && memcmp(st->name.ptr, "ChunksExact__", 13u) == 0) ||
                     (st->name.len > 16u && memcmp(st->name.ptr, "ChunksExactMut__", 16u) == 0) ||
                     (st->name.len > 6u && memcmp(st->name.ptr, "Iter__", 6u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0)) &&
                    mb_str_eq_cstr(e->name, "by_ref") && e->arg_count == 0u) {
                    e->rt_method = MB_RT_ITER_FROM_FN;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "RevIter__", 9u) == 0 && st->field_count == 2u) {
                    if (mb_str_eq_cstr(e->name, "take") && e->arg_count == 1u) {
                        MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                        e->rt_method = MB_RT_ITER_TAKE;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "take_while") && e->arg_count == 1u) {
                        MbType *el_t = st->fields[0].ty->inner;
                        MbType *ref_ref_el = make_ref_ty(r, make_ref_ty(r, el_t, false, e->span), false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *fargs[2];
                        MbStr fname;
                        int32_t fsi;
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "RevIter::take_while requires a closure predicate");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_ref_el, 1u)) { return NULL; }
                        fargs[0] = el_t;
                        fargs[1] = ft;
                        fsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("RevTakeWhileIter")),
                                                 fargs, 2u, e->span, &fname);
                        if (fsi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_TAKE_WHILE;
                        e->resolved_struct_idx = fsi;
                        e->resolved_ty = make_named_ty(r, fname, fsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *bt_arg = resolve_expr(r, e->args[0], NULL);
                        if (bt_arg != NULL && bt_arg->kind == MB_TY_NAMED && !bt_arg->is_enum_ty &&
                            bt_arg->resolved_sym_idx >= 0) {
                            const MbItem *bst = get_struct(r, (size_t)bt_arg->resolved_sym_idx);
                            if (bst->name.len > 9u && memcmp(bst->name.ptr, "RevIter__", 9u) == 0 && bst->field_count == 2u) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("RevZipIter")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (((st->name.len > 11u && memcmp(st->name.ptr, "Enumerate__", 11u) == 0) ||
                     (st->name.len > 14u && memcmp(st->name.ptr, "EnumerateMut__", 14u) == 0)) &&
                    st->field_count >= 2u &&
                    (mb_str_eq_cstr(e->name, "take") || mb_str_eq_cstr(e->name, "skip")) && e->arg_count == 1u) {
                    MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    if (resolve_expr(r, e->args[0], us) == NULL) { return NULL; }
                    e->rt_method = mb_str_eq_cstr(e->name, "skip") ? MB_RT_ITER_SKIP : MB_RT_ITER_TAKE;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (st->name.len > 11u && memcmp(st->name.ptr, "ZipMutMut__", 11u) == 0 && st->field_count == 4u) {
                    if (mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *ct_arg = resolve_expr(r, e->args[0], NULL);
                        if (ct_arg != NULL && ct_arg->kind == MB_TY_ARRAY) {
                            MbType *zargs[3];
                            MbStr zname;
                            int32_t zsi;
                            zargs[0] = st->fields[0].ty->inner;
                            zargs[1] = st->fields[2].ty->inner;
                            zargs[2] = ct_arg->inner;
                            zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipMutMutArr")),
                                                     zargs, 3u, e->span, &zname);
                            if (zsi < 0) { return NULL; }
                            e->rt_method = MB_RT_ITER_ZIP;
                            e->is_array_index = true;
                            e->resolved_array_len = ct_arg->array_len;
                            e->resolved_struct_idx = zsi;
                            e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0 && st->field_count >= 1u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    if (mb_str_eq_cstr(e->name, "enumerate") && e->arg_count == 0u) {
                        int32_t esti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("EnumerateMut"));
                        MbStr cname;
                        int32_t csi;
                        if (esti < 0) { return NULL; }
                        csi = instantiate_struct(r, esti, &st->fields[0].ty->inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_SLICE_ITER;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *bt_arg = resolve_expr(r, e->args[0], NULL);
                        if (bt_arg == NULL) { return NULL; }
                        if (bt_arg->kind == MB_TY_ARRAY || bt_arg->kind == MB_TY_SLICE) {
                            MbType *zargs[2];
                            MbStr zname;
                            int32_t zsi;
                            zargs[0] = st->fields[0].ty->inner;
                            zargs[1] = bt_arg->inner;
                            zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(
                                                         bt_arg->kind == MB_TY_ARRAY ? "ZipMutArr" : "ZipMutSlice")),
                                                     zargs, 2u, e->span, &zname);
                            if (zsi < 0) { return NULL; }
                            e->rt_method = MB_RT_ITER_ZIP;
                            e->is_array_index = (bt_arg->kind == MB_TY_ARRAY);
                            e->resolved_array_len = (bt_arg->kind == MB_TY_ARRAY) ? bt_arg->array_len : 0u;
                            e->resolved_struct_idx = zsi;
                            e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                            return e->resolved_ty;
                        }
                        if (bt_arg->kind == MB_TY_NAMED && !bt_arg->is_enum_ty && bt_arg->resolved_sym_idx >= 0) {
                            const MbItem *bst = get_struct(r, (size_t)bt_arg->resolved_sym_idx);
                            if (bst->name.len > 6u && memcmp(bst->name.ptr, "Iter__", 6u) == 0 &&
                                bst->field_count >= 2u && bst->fields[0].ty->kind == MB_TY_RAW_PTR) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipMutSlice")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                            if (bst->name.len > 9u && memcmp(bst->name.ptr, "IterMut__", 9u) == 0 &&
                                bst->field_count >= 2u && bst->fields[0].ty->kind == MB_TY_RAW_PTR) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipMutMut")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                            if (bst->name.len > 13u && memcmp(bst->name.ptr, "ChunksExact__", 13u) == 0 &&
                                bst->field_count >= 3u && bst->fields[0].ty->kind == MB_TY_RAW_PTR) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipMutChunks")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                    }
                }
                if (mb_str_eq_cstr(e->name, "into_iter") && e->arg_count == 0u &&
                    ((st->name.len > 6u && memcmp(st->name.ptr, "Iter__", 6u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "RevIter__", 9u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "MapIter__", 9u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "FilterIter__", 12u) == 0) ||
                     (st->name.len > 15u && memcmp(st->name.ptr, "FilterAdapter__", 15u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "SliceSplit__", 12u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "ZipIter__", 9u) == 0) ||
                     (st->name.len > 7u && memcmp(st->name.ptr, "Range__", 7u) == 0) ||
                     mb_str_eq_cstr(st->name, "MbChars") || mb_str_eq_cstr(st->name, "MbCharIndices") ||
                     mb_str_eq_cstr(st->name, "MbLines") || mb_str_eq_cstr(st->name, "MbStrSplitIter") ||
                     mb_str_eq_cstr(st->name, "MbUtf8Chunks"))) {
                    e->rt_method = MB_RT_ITER_FROM_FN;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (((st->name.len > 6u && memcmp(st->name.ptr, "Iter__", 6u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0)) && st->field_count >= 2u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    bool is_mut_it = (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0);
                    bool is_cop_it = (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0);
                    if (mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                        MbType *el_out = is_cop_it
                                             ? st->fields[0].ty->inner
                                             : make_ref_ty(r, st->fields[0].ty->inner, is_mut_it, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &el_out, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_NEXT;
                        e->for_bind_by_val = is_cop_it;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "len") && e->arg_count == 0u) {
                        e->rt_method = MB_RT_ITER_LEN;
                        e->resolved_ty = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "size_hint") && e->arg_count == 0u) {
                        MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        MbStr opt_name;
                        int32_t opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                          &us, 1u, e->span, &opt_name);
                        MbType *pair_els[2];
                        MbStr tname;
                        int32_t tsi;
                        MbType *tup;
                        if (opt_ei < 0) { return NULL; }
                        pair_els[0] = us;
                        pair_els[1] = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                        if (tsi < 0) { return NULL; }
                        tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                        tup->kind = MB_TY_TUPLE;
                        tup->span = e->span;
                        tup->name = tname;
                        tup->resolved_sym_idx = tsi;
                        tup->closure_id = -1;
                        tup->dyn_trait_idx = -1;
                        tup->type_arg_count = 2u;
                        tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                        tup->type_args[0] = pair_els[0];
                        tup->type_args[1] = pair_els[1];
                        e->rt_method = MB_RT_ITER_SIZE_HINT;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_struct_idx = tsi;
                        e->resolved_ty = tup;
                        return tup;
                    }
                }
                if (((st->name.len > 6u && memcmp(st->name.ptr, "Iter__", 6u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0)) && st->field_count >= 1u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    if ((mb_str_eq_cstr(e->name, "copied") || mb_str_eq_cstr(e->name, "cloned")) && e->arg_count == 0u) {
                        MbStr cname;
                        int32_t csi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("CopiedIter")),
                                                         &st->fields[0].ty->inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_COPIED;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "enumerate") && e->arg_count == 0u) {
                        int32_t esti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("Enumerate"));
                        MbStr cname;
                        int32_t csi;
                        if (esti < 0) { return NULL; }
                        csi = instantiate_struct(r, esti, &st->fields[0].ty->inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_SLICE_ITER;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "find") && e->arg_count == 1u) {
                        MbType *el_t = st->fields[0].ty->inner;
                        bool is_cop = (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0);
                        MbType *ref_el = make_ref_ty(r, el_t, false, e->span);
                        MbType *opt_inner = is_cop ? el_t : ref_el;
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbStr opt_name;
                        int32_t opt_ei;
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "Iter::find requires a closure predicate");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &opt_inner, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_FIND;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "fold") && e->arg_count == 2u) {
                        MbType *acc_t = resolve_expr(r, e->args[0], NULL);
                        MbType *ft = resolve_expr(r, e->args[1], NULL);
                        MbType *cargs[2];
                        if (acc_t == NULL || ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->span, "Iter::fold requires an initial accumulator and closure");
                            return NULL;
                        }
                        cargs[0] = acc_t;
                        cargs[1] = make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                        if (!synthesize_closure_fn(r, ft->closure_id, cargs, 2u)) { return NULL; }
                        e->rt_method = MB_RT_ITER_FOLD;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = get_fn(r, (size_t)e->resolved_fn_idx)->item->ret_ty;
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "take") && e->arg_count == 1u) {
                        if (resolve_expr(r, e->args[0], make_prim_ty(r, MB_PRIM_USIZE, e->span)) == NULL) { return NULL; }
                        e->rt_method = MB_RT_ITER_TAKE;
                        e->resolved_ty = base_ty;
                        return base_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "rev") && e->arg_count == 0u) {
                        int32_t rsti = find_struct_tmpl_in(r, 0, mb_str_from_cstr("RevIter"));
                        MbStr cname;
                        int32_t csi;
                        if (rsti < 0) { return NULL; }
                        csi = instantiate_struct(r, rsti, &st->fields[0].ty->inner, 1u, e->span, &cname);
                        if (csi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_REV;
                        e->resolved_struct_idx = csi;
                        e->resolved_ty = make_named_ty(r, cname, csi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if ((mb_str_eq_cstr(e->name, "filter") || mb_str_eq_cstr(e->name, "take_while")) && e->arg_count == 1u) {
                        bool is_tw = mb_str_eq_cstr(e->name, "take_while");
                        MbType *el_t = st->fields[0].ty->inner;
                        MbType *ref_el = make_ref_ty(r, el_t, false, e->span);
                        MbType *ref_ref_el = make_ref_ty(r, ref_el, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *fargs[2];
                        MbStr fname;
                        int32_t fsi;
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "Iter::filter/take_while requires a closure predicate");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_ref_el, 1u)) { return NULL; }
                        fargs[0] = el_t;
                        fargs[1] = ft;
                        fsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_tw ? "TakeWhileIter" : "FilterIter")),
                                                 fargs, 2u, e->span, &fname);
                        if (fsi < 0) { return NULL; }
                        e->rt_method = is_tw ? MB_RT_ITER_TAKE_WHILE : MB_RT_ITER_FILTER;
                        e->resolved_struct_idx = fsi;
                        e->resolved_ty = make_named_ty(r, fname, fsi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "zip") && e->arg_count == 1u) {
                        MbType *bt_arg = resolve_expr(r, e->args[0], NULL);
                        MbType *b_el = NULL;
                        if (bt_arg == NULL) { return NULL; }
                        if (bt_arg->kind == MB_TY_SLICE) {
                            b_el = bt_arg->inner;
                        } else if (bt_arg->kind == MB_TY_NAMED && !bt_arg->is_enum_ty && bt_arg->resolved_sym_idx >= 0) {
                            const MbItem *bst = get_struct(r, (size_t)bt_arg->resolved_sym_idx);
                            if (bst->name.len > 6u && memcmp(bst->name.ptr, "Iter__", 6u) == 0 && bst->field_count == 2u) {
                                b_el = bst->fields[0].ty->inner;
                            } else if (bst->name.len > 9u && memcmp(bst->name.ptr, "IterMut__", 9u) == 0 && bst->field_count == 2u) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipIterMut")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            } else if (bst->name.len > 16u && memcmp(bst->name.ptr, "ChunksExactMut__", 16u) == 0 &&
                                       bst->field_count >= 3u && bst->fields[0].ty->kind == MB_TY_RAW_PTR) {
                                MbType *zargs[2];
                                MbStr zname;
                                int32_t zsi;
                                zargs[0] = st->fields[0].ty->inner;
                                zargs[1] = bst->fields[0].ty->inner;
                                zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipImmChunksMut")),
                                                         zargs, 2u, e->span, &zname);
                                if (zsi < 0) { return NULL; }
                                e->rt_method = MB_RT_ITER_ZIP;
                                e->resolved_struct_idx = zsi;
                                e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                                return e->resolved_ty;
                            }
                        }
                        if (b_el != NULL) {
                            MbType *zargs[2];
                            MbStr zname;
                            int32_t zsi;
                            bool b_is_mut = (bt_arg->kind == MB_TY_SLICE && bt_arg->is_mut);
                            zargs[0] = st->fields[0].ty->inner;
                            zargs[1] = b_el;
                            zsi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(b_is_mut ? "ZipIterMut" : "ZipIter")),
                                                     zargs, 2u, e->span, &zname);
                            if (zsi < 0) { return NULL; }
                            e->rt_method = MB_RT_ITER_ZIP;
                            e->resolved_struct_idx = zsi;
                            e->resolved_ty = make_named_ty(r, zname, zsi, false, false, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if (mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                        MbType *ref_el = make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *margs[2];
                        MbStr mname;
                        int32_t msi;
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "Iter::map requires a closure argument");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                        margs[0] = base_ty;
                        margs[1] = ft;
                        msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                                 margs, 2u, e->span, &mname);
                        if (msi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_MAP;
                        e->resolved_struct_idx = msi;
                        e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    if (mb_str_eq_cstr(e->name, "sum") && e->arg_count == 0u) {
                        MbType *sum_t = (expected != NULL && expected->kind == MB_TY_PRIM)
                                            ? expected
                                            : st->fields[0].ty->inner;
                        e->rt_method = MB_RT_ITER_SUM;
                        e->resolved_ty = sum_t;
                        return sum_t;
                    }
                    if ((mb_str_eq_cstr(e->name, "all") || mb_str_eq_cstr(e->name, "any")) && e->arg_count == 1u) {
                        bool is_any = mb_str_eq_cstr(e->name, "any");
                        if (!is_any && e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count == 2u &&
                            mb_str_eq_cstr(e->args[0]->path_segs[0], "u8") &&
                            mb_str_eq_cstr(e->args[0]->path_segs[1], "is_ascii")) {
                            e->rt_method = MB_RT_ITER_ALL_ASCII;
                            e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                            return e->resolved_ty;
                        }
                        /* Wrap method-path predicate (e.g. `u8::is_ascii_digit`) in synthetic closure `|__mb_px| __mb_px.method()` */
                        if (e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count == 2u) {
                            MbExpr *cl = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            MbParam *cp = (MbParam *)mb_arena_alloc(r->arena, sizeof(MbParam), 8u);
                            MbExpr *mc = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            MbExpr *arg = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            cp->name = mb_str_from_cstr("__mb_px");
                            cp->span = e->args[0]->span;
                            arg->kind = MB_EXPR_IDENT;
                            arg->name = cp->name;
                            arg->span = e->args[0]->span;
                            arg->resolved_fn_idx = -1; arg->resolved_struct_idx = -1;
                            arg->resolved_enum_idx = -1; arg->resolved_variant_idx = -1;
                            arg->resolved_closure_id = -1; arg->resolved_closure_call_id = -1;
                            arg->resolved_try_ret_enum_idx = -1;
                            mc->kind = MB_EXPR_METHOD_CALL;
                            mc->lhs = arg;
                            mc->name = e->args[0]->path_segs[1];
                            mc->span = e->args[0]->span;
                            mc->resolved_fn_idx = -1; mc->resolved_struct_idx = -1;
                            mc->resolved_enum_idx = -1; mc->resolved_variant_idx = -1;
                            mc->resolved_closure_id = -1; mc->resolved_closure_call_id = -1;
                            mc->resolved_try_ret_enum_idx = -1;
                            cl->kind = MB_EXPR_CLOSURE;
                            cl->span = e->args[0]->span;
                            cl->closure_params = cp;
                            cl->closure_param_count = 1u;
                            cl->lhs = mc;
                            cl->resolved_fn_idx = -1; cl->resolved_struct_idx = -1;
                            cl->resolved_enum_idx = -1; cl->resolved_variant_idx = -1;
                            cl->resolved_closure_id = -1; cl->resolved_closure_call_id = -1;
                            cl->resolved_try_ret_enum_idx = -1;
                            e->args[0] = cl;
                        }
                        {
                            MbType *ref_el = make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                            MbType *ft = resolve_expr(r, e->args[0], NULL);
                            if (ft == NULL || ft->closure_id < 0) {
                                r_error(r, e->args[0]->span, "Iter::all/any requires a closure predicate");
                                return NULL;
                            }
                            if (!synthesize_closure_fn(r, ft->closure_id, &ref_el, 1u)) { return NULL; }
                            e->rt_method = is_any ? MB_RT_ITER_ANY : MB_RT_ITER_ALL;
                            e->resolved_closure_call_id = ft->closure_id;
                            e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                            e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                            return e->resolved_ty;
                        }
                    }
                    if ((mb_str_eq_cstr(e->name, "position") || mb_str_eq_cstr(e->name, "rposition")) && e->arg_count == 1u) {
                        bool is_copied_it = (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0);
                        MbType *el_arg = is_copied_it ? st->fields[0].ty->inner
                                                      : make_ref_ty(r, st->fields[0].ty->inner, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        MbType *us = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                        MbStr opt_name;
                        int32_t opt_ei;
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "Iter::position requires a closure predicate");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &el_arg, 1u)) { return NULL; }
                        opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                                  &us, 1u, e->span, &opt_name);
                        if (opt_ei < 0) { return NULL; }
                        e->rt_method = mb_str_eq_cstr(e->name, "rposition") ? MB_RT_ITER_RPOSITION : MB_RT_ITER_POSITION;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_enum_idx = opt_ei;
                        e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (mb_str_eq_cstr(e->name, "eq") && e->arg_count == 1u) {
                    /* Default Iterator::eq(self, other) for any concrete type implementing `next(&mut self) -> Option<T>` */
                    int32_t next_fi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("next"), NULL, 0u, e->span);
                    if (next_fi >= 0) {
                        MbItem *nfn = get_fn(r, (size_t)next_fi)->item;
                        if (nfn->ret_ty != NULL && nfn->ret_ty->kind == MB_TY_NAMED &&
                            nfn->ret_ty->is_enum_ty && nfn->ret_ty->resolved_sym_idx >= 0 &&
                            get_enum(r, (size_t)nfn->ret_ty->resolved_sym_idx)->is_option_enum) {
                            if (resolve_expr(r, e->args[0], base_ty) == NULL) { return NULL; }
                            e->rt_method = MB_RT_ITER_EQ;
                            e->resolved_fn_idx = next_fi;
                            e->resolved_enum_idx = nfn->ret_ty->resolved_sym_idx;
                            e->resolved_ty = make_prim_ty(r, MB_PRIM_BOOL, e->span);
                            return e->resolved_ty;
                        }
                    }
                }
                if (base_ty->closure_id >= 0 && mb_str_eq_cstr(e->name, "next") && e->arg_count == 0u) {
                    MbClosureRec *cl = get_closure(r, (size_t)base_ty->closure_id);
                    if (!synthesize_closure_fn(r, base_ty->closure_id, NULL, 0u)) { return NULL; }
                    e->resolved_fn_idx = cl->fn_idx;
                    e->is_method_self_ref = true;
                    e->resolved_ty = get_fn(r, (size_t)cl->fn_idx)->item->ret_ty;
                    return e->resolved_ty;
                }
                if (base_ty->closure_id >= 0 && mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    MbClosureRec *cl = get_closure(r, (size_t)base_ty->closure_id);
                    MbType *ret_opt;
                    MbType *item_t;
                    MbType *ft;
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (!synthesize_closure_fn(r, base_ty->closure_id, NULL, 0u)) { return NULL; }
                    ret_opt = get_fn(r, (size_t)cl->fn_idx)->item->ret_ty;
                    if (ret_opt == NULL || ret_opt->kind != MB_TY_NAMED || !ret_opt->is_enum_ty ||
                        ret_opt->resolved_sym_idx < 0 ||
                        !get_enum(r, (size_t)ret_opt->resolved_sym_idx)->is_option_enum) {
                        r_error(r, e->span, "closure iterator .map() requires Option<T> return");
                        return NULL;
                    }
                    item_t = get_enum(r, (size_t)ret_opt->resolved_sym_idx)->variants[1].tuple_tys[0];
                    ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "Iterator::map requires a closure argument");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &item_t, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 11u && memcmp(st->name.ptr, "DropGuard__", 11u) == 0 && st->field_count == 2u) {
                    /* Auto-deref `DropGuard<T, F>` method calls to its inner `.value` field */
                    MbExpr *facc = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    facc->kind = MB_EXPR_FIELD;
                    facc->span = e->lhs->span;
                    facc->lhs = e->lhs;
                    facc->name = mb_str_from_cstr("value");
                    facc->receiver_is_ptr = recv_is_ptr;
                    facc->resolved_ty = st->fields[0].ty;
                    facc->pre_resolved = true;
                    e->lhs = facc;
                    return resolve_expr(r, e, expected);
                }
                if (st->name.len > 7u && memcmp(st->name.ptr, "Range__", 7u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    MbType *item_t = st->fields[0].ty;
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "Range::map requires a closure argument");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &item_t, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 12u && memcmp(st->name.ptr, "SliceSplit__", 12u) == 0 && st->field_count >= 3u &&
                    (mb_str_eq_cstr(e->name, "filter") || mb_str_eq_cstr(e->name, "map")) && e->arg_count == 1u) {
                    MbType *sub_sl = make_slice_ty(r, st->fields[0].ty->inner, false, e->span);
                    bool is_flt = mb_str_eq_cstr(e->name, "filter");
                    MbType *arg_t = is_flt ? make_ref_ty(r, sub_sl, false, e->span) : sub_sl;
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "SliceSplit adapter requires a closure");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &arg_t, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_flt ? "FilterAdapter" : "MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 15u && memcmp(st->name.ptr, "FilterAdapter__", 15u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    int32_t direct_fi = -1;
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count >= 2u) {
                        MbResolvedPath rp;
                        if (resolve_mod_path(r, r->cur_mod_id, e->args[0]->path_segs, e->args[0]->path_seg_count, &rp) && rp.has_tail) {
                            int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                            if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                            if (sti >= 0) {
                                MbStr cname;
                                int32_t csi = instantiate_struct(r, sti, NULL, 0u, e->args[0]->span, &cname);
                                if (csi >= 0) {
                                    MbType *tt = make_named_ty(r, cname, csi, false, false, e->args[0]->span);
                                    direct_fi = find_or_instantiate_method(r, tt, rp.tail_name, NULL, 0u, e->args[0]->span);
                                }
                            }
                        }
                    } else if (e->args[0]->kind == MB_EXPR_IDENT) {
                        MbStr pref_fn = make_prefixed_name(r->arena, get_mod(r, r->cur_mod_id)->prefix, e->args[0]->name);
                        direct_fi = find_concrete_free_fn(r, pref_fn);
                        if (direct_fi < 0) { direct_fi = find_concrete_free_fn(r, e->args[0]->name); }
                    }
                    if (direct_fi >= 0) {
                        margs[0] = base_ty;
                        margs[1] = make_prim_ty(r, MB_PRIM_U8, e->span);
                        msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                                 margs, 2u, e->span, &mname);
                        if (msi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_MAP;
                        e->resolved_struct_idx = msi;
                        e->resolved_fn_idx = direct_fi;
                        e->resolved_closure_call_id = -1;
                        e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    {
                        MbType *item_t = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "FilterAdapter::map requires a closure or function");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &item_t, 1u)) { return NULL; }
                        margs[0] = base_ty;
                        margs[1] = ft;
                        msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                                 margs, 2u, e->span, &mname);
                        if (msi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_MAP;
                        e->resolved_struct_idx = msi;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "MapIter__", 9u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "sum") && e->arg_count == 0u) {
                    MbType *map_ft = st->fields[1].ty;
                    if (map_ft != NULL && map_ft->closure_id >= 0) {
                        MbClosureRec *map_cl = get_closure(r, (size_t)map_ft->closure_id);
                        MbType *out_t = get_fn(r, (size_t)map_cl->fn_idx)->item->ret_ty;
                        if (expected != NULL && expected->kind == MB_TY_PRIM) { out_t = expected; }
                        e->rt_method = MB_RT_ITER_SUM;
                        e->resolved_fn_idx = map_cl->fn_idx;
                        e->resolved_ty = out_t;
                        return out_t;
                    }
                }
                if (((st->name.len > 10u && memcmp(st->name.ptr, "EnumIter__", 10u) == 0) ||
                     (st->name.len > 11u && memcmp(st->name.ptr, "Enumerate__", 11u) == 0)) && st->field_count >= 2u &&
                    (mb_str_eq_cstr(e->name, "flat_map") || mb_str_eq_cstr(e->name, "map")) && e->arg_count == 1u) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    MbType *tup;
                    MbType *ft;
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, e->span);
                    pair_els[1] = st->fields[0].ty->inner;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, e->span, &tname);
                    if (tsi < 0) { return NULL; }
                    tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    tup->kind = MB_TY_TUPLE;
                    tup->span = e->span;
                    tup->name = tname;
                    tup->resolved_sym_idx = tsi;
                    tup->closure_id = -1;
                    tup->dyn_trait_idx = -1;
                    tup->type_arg_count = 2u;
                    tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    tup->type_args[0] = pair_els[0];
                    tup->type_args[1] = pair_els[1];
                    ft = resolve_expr(r, e->args[0], NULL);
                    if (ft == NULL || ft->closure_id < 0) { return NULL; }
                    if (!synthesize_closure_fn(r, ft->closure_id, &tup, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 11u && memcmp(st->name.ptr, "DropGuard__", 11u) == 0 && st->field_count == 2u) {
                    /* Auto-deref `DropGuard<T, F>` method calls to its inner `.value` field */
                    MbExpr *facc = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                    facc->kind = MB_EXPR_FIELD;
                    facc->span = e->lhs->span;
                    facc->lhs = e->lhs;
                    facc->name = mb_str_from_cstr("value");
                    facc->receiver_is_ptr = recv_is_ptr;
                    facc->resolved_ty = st->fields[0].ty;
                    facc->pre_resolved = true;
                    e->lhs = facc;
                    return resolve_expr(r, e, expected);
                }
                if (st->name.len > 7u && memcmp(st->name.ptr, "Range__", 7u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    MbType *item_t = st->fields[0].ty;
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "Range::map requires a closure argument");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &item_t, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 12u && memcmp(st->name.ptr, "SliceSplit__", 12u) == 0 && st->field_count >= 3u &&
                    (mb_str_eq_cstr(e->name, "filter") || mb_str_eq_cstr(e->name, "map")) && e->arg_count == 1u) {
                    MbType *sub_sl = make_slice_ty(r, st->fields[0].ty->inner, false, e->span);
                    bool is_flt = mb_str_eq_cstr(e->name, "filter");
                    MbType *arg_t = is_flt ? make_ref_ty(r, sub_sl, false, e->span) : sub_sl;
                    MbType *ft = resolve_expr(r, e->args[0], NULL);
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (ft == NULL || ft->closure_id < 0) {
                        r_error(r, e->args[0]->span, "SliceSplit adapter requires a closure");
                        return NULL;
                    }
                    if (!synthesize_closure_fn(r, ft->closure_id, &arg_t, 1u)) { return NULL; }
                    margs[0] = base_ty;
                    margs[1] = ft;
                    msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr(is_flt ? "FilterAdapter" : "MapIter")),
                                             margs, 2u, e->span, &mname);
                    if (msi < 0) { return NULL; }
                    e->rt_method = MB_RT_ITER_MAP;
                    e->resolved_struct_idx = msi;
                    e->resolved_closure_call_id = ft->closure_id;
                    e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 15u && memcmp(st->name.ptr, "FilterAdapter__", 15u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "map") && e->arg_count == 1u) {
                    int32_t direct_fi = -1;
                    MbType *margs[2];
                    MbStr mname;
                    int32_t msi;
                    if (e->args[0]->kind == MB_EXPR_PATH && e->args[0]->path_seg_count >= 2u) {
                        MbResolvedPath rp;
                        if (resolve_mod_path(r, r->cur_mod_id, e->args[0]->path_segs, e->args[0]->path_seg_count, &rp) && rp.has_tail) {
                            int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                            if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                            if (sti >= 0) {
                                MbStr cname;
                                int32_t csi = instantiate_struct(r, sti, NULL, 0u, e->args[0]->span, &cname);
                                if (csi >= 0) {
                                    MbType *tt = make_named_ty(r, cname, csi, false, false, e->args[0]->span);
                                    direct_fi = find_or_instantiate_method(r, tt, rp.tail_name, NULL, 0u, e->args[0]->span);
                                }
                            }
                        }
                    } else if (e->args[0]->kind == MB_EXPR_IDENT) {
                        MbStr pref_fn = make_prefixed_name(r->arena, get_mod(r, r->cur_mod_id)->prefix, e->args[0]->name);
                        direct_fi = find_concrete_free_fn(r, pref_fn);
                        if (direct_fi < 0) { direct_fi = find_concrete_free_fn(r, e->args[0]->name); }
                    }
                    if (direct_fi >= 0) {
                        margs[0] = base_ty;
                        margs[1] = make_prim_ty(r, MB_PRIM_U8, e->span);
                        msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                                 margs, 2u, e->span, &mname);
                        if (msi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_MAP;
                        e->resolved_struct_idx = msi;
                        e->resolved_fn_idx = direct_fi;
                        e->resolved_closure_call_id = -1;
                        e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                        return e->resolved_ty;
                    }
                    {
                        MbType *item_t = make_slice_ty(r, make_prim_ty(r, MB_PRIM_U8, e->span), false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) {
                            r_error(r, e->args[0]->span, "FilterAdapter::map requires a closure or function");
                            return NULL;
                        }
                        if (!synthesize_closure_fn(r, ft->closure_id, &item_t, 1u)) { return NULL; }
                        margs[0] = base_ty;
                        margs[1] = ft;
                        msi = instantiate_struct(r, find_struct_tmpl_in(r, 0, mb_str_from_cstr("MapIter")),
                                                 margs, 2u, e->span, &mname);
                        if (msi < 0) { return NULL; }
                        e->rt_method = MB_RT_ITER_MAP;
                        e->resolved_struct_idx = msi;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_ty = make_named_ty(r, mname, msi, false, false, e->span);
                        return e->resolved_ty;
                    }
                }
                if (st->name.len > 9u && memcmp(st->name.ptr, "MapIter__", 9u) == 0 && st->field_count == 2u &&
                    mb_str_eq_cstr(e->name, "find") && e->arg_count == 1u) {
                    MbType *iter_t = st->fields[0].ty;
                    MbType *map_ft = st->fields[1].ty;
                    MbClosureRec *iter_cl;
                    MbClosureRec *map_cl;
                    MbType *out_item_t;
                    MbType *ref_out_item;
                    MbType *pred_ft;
                    MbStr opt_name;
                    int32_t opt_ei;
                    if (iter_t->closure_id < 0 || map_ft->closure_id < 0) { return NULL; }
                    iter_cl = get_closure(r, (size_t)iter_t->closure_id);
                    map_cl = get_closure(r, (size_t)map_ft->closure_id);
                    out_item_t = get_fn(r, (size_t)map_cl->fn_idx)->item->ret_ty;
                    ref_out_item = make_ref_ty(r, out_item_t, false, e->span);
                    pred_ft = resolve_expr(r, e->args[0], NULL);
                    if (pred_ft == NULL || pred_ft->closure_id < 0) { return NULL; }
                    if (!synthesize_closure_fn(r, pred_ft->closure_id, &ref_out_item, 1u)) { return NULL; }
                    opt_ei = instantiate_enum(r, find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")),
                                              &out_item_t, 1u, e->span, &opt_name);
                    if (opt_ei < 0) { return NULL; }
                    e->rt_method = MB_RT_FROM_FN_ITER;
                    e->resolved_fn_idx = get_closure(r, (size_t)pred_ft->closure_id)->fn_idx;
                    e->resolved_closure_call_id = iter_cl->fn_idx;
                    e->resolved_struct_idx = map_cl->fn_idx;
                    e->resolved_enum_idx = opt_ei;
                    e->rt_extra_ty = get_fn(r, (size_t)iter_cl->fn_idx)->item->ret_ty;
                    e->resolved_ty = make_named_ty(r, opt_name, opt_ei, true, false, e->span);
                    return e->resolved_ty;
                }
                if (st->name.len > 15u && memcmp(st->name.ptr, "MbThreadLocal__", 15u) == 0 && st->field_count == 1u) {
                    if (mb_str_eq_cstr(e->name, "with") && e->arg_count == 1u) {
                        MbType *ref_v = make_ref_ty(r, st->fields[0].ty, false, e->span);
                        MbType *ft = resolve_expr(r, e->args[0], NULL);
                        if (ft == NULL || ft->closure_id < 0) { return NULL; }
                        if (!synthesize_closure_fn(r, ft->closure_id, &ref_v, 1u)) { return NULL; }
                        e->rt_method = MB_RT_TL_WITH;
                        e->resolved_closure_call_id = ft->closure_id;
                        e->resolved_fn_idx = get_closure(r, (size_t)ft->closure_id)->fn_idx;
                        e->resolved_ty = get_fn(r, (size_t)e->resolved_fn_idx)->item->ret_ty;
                        return e->resolved_ty;
                    }
                }
            }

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
                    if (mb_str_eq_cstr(e->name, "alloc_u8")) { e->rt_method = MB_RT_BUMP_ALLOC_U8; elem_prim = MB_PRIM_U8; }
                    else if (mb_str_eq_cstr(e->name, "alloc_u32")) { e->rt_method = MB_RT_BUMP_ALLOC_U32; elem_prim = MB_PRIM_U32; }
                    else if (mb_str_eq_cstr(e->name, "alloc_u64")) { e->rt_method = MB_RT_BUMP_ALLOC_U64; elem_prim = MB_PRIM_U64; }
                    else { e->rt_method = MB_RT_BUMP_ALLOC_I64; elem_prim = MB_PRIM_I64; }
                    e->resolved_ty = make_slice_ty(r, make_prim_ty(r, elem_prim, e->span), true, e->span);
                    return e->resolved_ty;
                }
                r_error_sym(r, e->span, "unknown method on MbBumpAlloc", e->name);
                return NULL;
            }

            /* Resolve method type args if turbofish `x.foo::<u64>(...)` */
            {
                MbType **mtargs = NULL;
                size_t i;
                int32_t fi;
                const MbItem *fn;
                if (e->type_arg_count > 0u) {
                    mtargs = (MbType **)mb_arena_alloc_array(r->arena, e->type_arg_count, sizeof(MbType *), 8u);
                    for (i = 0u; i < e->type_arg_count; i += 1u) {
                        mtargs[i] = mb_clone_type_subst(r->arena, e->type_args[i], NULL);
                        if (!resolve_type(r, mtargs[i], r->cur_mod_id, r->cur_self_ty)) {
                            return NULL;
                        }
                    }
                }
                /* If method is generic (e.g. `Found::map<U>(self, f: impl FnOnce(T) -> U)`), infer missing method type args! */
                fi = -1;
                if (e->type_arg_count == 0u) {
                    size_t ii;
                    for (ii = 0u; ii < r->impls.len && fi < 0; ii += 1u) {
                        MbImplRec *ir = get_impl(r, ii);
                        MbItem *imp = ir->item;
                        MbType **ibinds = NULL;
                        size_t j;
                        if (imp->generic_count == 0u) {
                            MbType *rt = mb_clone_type_subst(r->arena, imp->impl_target_ty, NULL);
                            if (!resolve_type(r, rt, ir->mod_id, NULL) || !mb_type_eq(rt, base_ty)) { continue; }
                        } else {
                            ibinds = (MbType **)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbType *), 8u);
                            if (!unify_type_pattern(r, imp->impl_target_ty, base_ty,
                                                    imp->generics, imp->generic_count, ibinds, ir->mod_id)) {
                                continue;
                            }
                            if (!check_generic_bounds_opt(r, imp->generics, imp->generic_count, ibinds, ir->mod_id, e->span, true)) {
                                continue;
                            }
                        }
                        {
                            size_t tm_cnt = (ir->trait_idx >= 0) ? get_trait(r, (size_t)ir->trait_idx)->item->method_count : 0u;
                            for (j = 0u; j < imp->method_count + tm_cnt; j += 1u) {
                            MbItem *m = (j < imp->method_count)
                                            ? imp->methods[j]
                                            : get_trait(r, (size_t)ir->trait_idx)->item->methods[j - imp->method_count];
                            if (j >= imp->method_count && m->body == NULL) { continue; }
                            if (mb_str_eq(m->name, e->name) && m->generic_count > 0u && m->param_count == e->arg_count) {
                                MbType **inferred = (MbType **)mb_arena_alloc_array(r->arena, m->generic_count, sizeof(MbType *), 8u);
                                size_t a;
                                bool all_ok = true;
                                for (a = 0u; a < e->arg_count; a += 1u) {
                                    MbType *at = resolve_expr(r, e->args[a], NULL);
                                    if (at == NULL) { return NULL; }
                                    /* If param was desugared from `impl FnOnce(T) -> U` and arg is a closure, infer closure! */
                                    if (at->closure_id >= 0 && m->params[a].ty->kind == MB_TY_IMPL_TRAIT &&
                                        m->params[a].ty->is_fn_trait) {
                                        MbSubst isub;
                                        MbStr *inames = (MbStr *)mb_arena_alloc_array(r->arena, imp->generic_count, sizeof(MbStr), 8u);
                                        MbType **c_args = (MbType **)mb_arena_alloc_array(r->arena, m->params[a].ty->type_arg_count, sizeof(MbType *), 8u);
                                        size_t k;
                                        for (k = 0u; k < imp->generic_count; k += 1u) { inames[k] = imp->generics[k].name; }
                                        isub.names = inames;
                                        isub.tys = ibinds;
                                        isub.count = imp->generic_count;
                                        for (k = 0u; k < m->params[a].ty->type_arg_count; k += 1u) {
                                            c_args[k] = mb_clone_type_subst(r->arena, m->params[a].ty->type_args[k], &isub);
                                            if (!resolve_type(r, c_args[k], ir->mod_id, base_ty)) { return NULL; }
                                        }
                                        if (!synthesize_closure_fn(r, at->closure_id, c_args, m->params[a].ty->type_arg_count)) {
                                            return NULL;
                                        }
                                        {
                                            MbType *cret = get_fn(r, (size_t)get_closure(r, (size_t)at->closure_id)->fn_idx)->item->ret_ty;
                                            if (m->params[a].ty->inner != NULL) {
                                                (void)unify_type_pattern(r, m->params[a].ty->inner, cret,
                                                                         m->generics, m->generic_count, inferred, ir->mod_id);
                                            }
                                            /* Also bind the synthetic __ImplArgN param to closure struct type `at` */
                                            if (m->params[a].ty->name.len > 0u) {
                                                for (k = 0u; k < m->generic_count; k += 1u) {
                                                    if (mb_str_eq(m->generics[k].name, m->params[a].ty->name)) {
                                                        inferred[k] = at;
                                                    }
                                                }
                                            }
                                        }
                                    } else if (at->kind == MB_TY_FN_PTR && m->params[a].ty->kind == MB_TY_IMPL_TRAIT &&
                                               m->params[a].ty->is_fn_trait) {
                                        size_t k;
                                        if (m->params[a].ty->inner != NULL && at->inner != NULL) {
                                            (void)unify_type_pattern(r, m->params[a].ty->inner, at->inner,
                                                                     m->generics, m->generic_count, inferred, ir->mod_id);
                                        }
                                        if (m->params[a].ty->name.len > 0u) {
                                            for (k = 0u; k < m->generic_count; k += 1u) {
                                                if (mb_str_eq(m->generics[k].name, m->params[a].ty->name)) {
                                                    inferred[k] = at;
                                                }
                                            }
                                        }
                                    } else {
                                        (void)unify_type_pattern(r, m->params[a].ty, at,
                                                                 m->generics, m->generic_count, inferred, ir->mod_id);
                                    }
                                }
                                if (expected != NULL && m->ret_ty != NULL) {
                                    (void)unify_type_pattern(r, m->ret_ty, expected,
                                                             m->generics, m->generic_count, inferred, ir->mod_id);
                                }
                                for (a = 0u; a < m->generic_count; a += 1u) {
                                    if (inferred[a] == NULL) { all_ok = false; break; }
                                }
                                if (all_ok) {
                                    fi = find_or_instantiate_method(r, base_ty, e->name, inferred, m->generic_count, e->span);
                                }
                                break;
                            }
                        }
                        }
                    }
                }
                if (fi < 0) {
                    fi = find_or_instantiate_method(r, base_ty, e->name, mtargs, e->type_arg_count, e->span);
                }
                if (fi < 0 && !r->had_error && e->arg_count > 0u) {
                    MbType **saved_atys = r->cur_call_arg_tys;
                    size_t saved_acnt = r->cur_call_arg_count;
                    MbType **probe_atys = (MbType **)mb_arena_alloc_array(r->arena, e->arg_count, sizeof(MbType *), 8u);
                    size_t pai;
                    bool all_pa = true;
                    for (pai = 0u; pai < e->arg_count; pai += 1u) {
                        probe_atys[pai] = resolve_expr(r, e->args[pai], NULL);
                        if (probe_atys[pai] == NULL) { all_pa = false; break; }
                    }
                    if (all_pa) {
                        r->cur_call_arg_tys = probe_atys;
                        r->cur_call_arg_count = e->arg_count;
                        fi = find_or_instantiate_method(r, base_ty, e->name, mtargs, e->type_arg_count, e->span);
                        r->cur_call_arg_tys = saved_atys;
                        r->cur_call_arg_count = saved_acnt;
                    }
                }
                /* Fallback to integrated trait_solver.c for auto-deref (Deref::deref) */
                if (fi < 0 && !r->had_error && r->ts_populated) {
                    MbTsMethodQuery mq;
                    MbTsMethodResult mres;
                    memset(&mq, 0, sizeof(mq));
                    mq.recv_ty = mb_ts_from_ast_type(&r->ts, recv_ty, NULL, 0u);
                    mq.method_name = e->name;
                    mq.expected_ret_ty = MB_TY_ID_NONE;
                    mq.all_traits_in_scope = true;
                    if (mq.recv_ty != MB_TY_ID_NONE &&
                        mb_resolve_method_call(&r->ts, &mq, &mres) == MB_METHOD_OK &&
                        mres.deref_steps > 0u &&
                        mres.matched_recv_ty != MB_TY_ID_NONE) {
                        MbType *target_ty = mb_ts_to_ast_type(&r->ts, r->arena, mres.matched_recv_ty);
                        if (target_ty != NULL && resolve_type(r, target_ty, r->cur_mod_id, r->cur_self_ty)) {
                            MbType *target_base = (target_ty->kind == MB_TY_REF) ? target_ty->inner : target_ty;
                            if (!mb_type_eq(base_ty, target_base)) {
                                int32_t deref_fi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("deref"), NULL, 0u, e->span);
                                if (deref_fi >= 0) {
                                    int32_t dfi = find_or_instantiate_method(r, target_base, e->name, mtargs, e->type_arg_count, e->span);
                                    if (dfi >= 0) {
                                        e->auto_deref_fn_idx_plus1 = (uint32_t)deref_fi + 1u;
                                        base_ty = target_base;
                                        fi = dfi;
                                    }
                                }
                            }
                        }
                    }
                }
                if (fi < 0 && mb_str_eq_cstr(e->name, "clone") && e->arg_count == 0u && base_ty != NULL) {
                    /* Derived/Copy `.clone()` lowers to a value copy in ISO C99 */
                    e->rt_method = MB_RT_ITER_FROM_FN;
                    e->resolved_ty = base_ty;
                    return base_ty;
                }
                if (fi < 0 && mb_str_eq_cstr(e->name, "into") && e->arg_count == 0u && expected != NULL) {
                    /* Blanket `impl<T, U: From<T>> Into<U> for T` */
                    if (mb_type_eq(expected, recv_ty)) {
                        e->rt_method = MB_RT_ITER_FROM_FN;
                        e->resolved_ty = expected;
                        return expected;
                    }
                    {
                        int32_t from_fi = find_or_instantiate_method(r, expected, mb_str_from_cstr("from"), NULL, 0u, e->span);
                        if (from_fi >= 0) {
                            const MbItem *ffn = get_fn(r, (size_t)from_fi)->item;
                            if (ffn->self_kind == MB_SELF_NONE && ffn->param_count == 1u &&
                                mb_type_compat(ffn->params[0].ty, recv_ty)) {
                                e->rt_method = MB_RT_INTO_FROM;
                                e->resolved_fn_idx = from_fi;
                                e->resolved_ty = ffn->ret_ty;
                                return e->resolved_ty;
                            }
                        }
                    }
                    if (expected->kind == MB_TY_PRIM && recv_ty->kind == MB_TY_PRIM &&
                        mb_prim_is_int(expected->prim) && mb_prim_is_int(recv_ty->prim)) {
                        e->rt_method = MB_RT_INT_FROM;
                        e->resolved_ty = expected;
                        return expected;
                    }
                }
                if (fi < 0 && base_ty->kind == MB_TY_NAMED &&
                    !mb_str_eq_cstr(e->name, "deref") && !mb_str_eq_cstr(e->name, "deref_mut") &&
                    !mb_str_eq_cstr(e->name, "as_slice") && !mb_str_eq_cstr(e->name, "as_mut_slice")) {
                    bool want_mut = (e->name.len >= 4u &&
                                     memcmp(e->name.ptr + (e->name.len - 4u), "_mut", 4u) == 0) ||
                                    mb_str_eq_cstr(e->name, "fill") ||
                                    mb_str_eq_cstr(e->name, "reverse") ||
                                    mb_str_eq_cstr(e->name, "swap") ||
                                    mb_str_eq_cstr(e->name, "copy_from_slice") ||
                                    mb_str_eq_cstr(e->name, "clone_from_slice") ||
                                    mb_str_eq_cstr(e->name, "sort") ||
                                    mb_str_eq_cstr(e->name, "sort_unstable") ||
                                    mb_str_eq_cstr(e->name, "sort_by") ||
                                    mb_str_eq_cstr(e->name, "sort_unstable_by") ||
                                    mb_str_eq_cstr(e->name, "sort_by_key") ||
                                    mb_str_eq_cstr(e->name, "sort_unstable_by_key") ||
                                    mb_str_eq_cstr(e->name, "rotate_left") ||
                                    mb_str_eq_cstr(e->name, "rotate_right");
                    int32_t dfi = -1;
                    if (want_mut) {
                        dfi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("deref_mut"), NULL, 0u, e->span);
                        if (dfi < 0) {
                            dfi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("as_mut_slice"), NULL, 0u, e->span);
                        }
                    }
                    if (dfi < 0) {
                        dfi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("deref"), NULL, 0u, e->span);
                        if (dfi < 0) {
                            dfi = find_or_instantiate_method(r, base_ty, mb_str_from_cstr("as_slice"), NULL, 0u, e->span);
                        }
                    }
                    if (dfi >= 0) {
                        const MbItem *dfn = get_fn(r, (size_t)dfi)->item;
                        if (dfn->param_count == 0u && dfn->ret_ty != NULL && !mb_type_eq(dfn->ret_ty, recv_ty)) {
                            MbExpr *dcall = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            dcall->kind = MB_EXPR_METHOD_CALL;
                            dcall->span = e->lhs->span;
                            dcall->lhs = e->lhs;
                            dcall->name = dfn->name;
                            dcall->resolved_fn_idx = dfi;
                            dcall->resolved_struct_idx = -1;
                            dcall->resolved_enum_idx = -1;
                            dcall->resolved_variant_idx = -1;
                            dcall->resolved_closure_id = -1;
                            dcall->resolved_dyn_trait_idx = -1;
                            dcall->resolved_dyn_method_idx = -1;
                            dcall->resolved_const_item_idx = -1;
                            dcall->is_method_self_ref = (dfn->self_kind != MB_SELF_VAL);
                            dcall->is_method_self_mut = (dfn->self_kind == MB_SELF_REF_MUT);
                            dcall->receiver_is_ptr = recv_is_ptr;
                            dcall->resolved_ty = dfn->ret_ty;
                            dcall->pre_resolved = true;
                            if (resolve_using_for_call(r, dcall, dfn)) {
                                e->lhs = dcall;
                                return resolve_expr(r, e, expected);
                            }
                        }
                    }
                }
                if (fi < 0) {
                    r_error_sym2(r, e->span, "unknown method", e->name, "on type", type_canonical_name(r, base_ty));
                    return NULL;
                }
                fn = get_fn(r, (size_t)fi)->item;
                if (fn->self_kind == MB_SELF_NONE) {
                    r_error_sym(r, e->span, "associated function called as method without self", e->name);
                    return NULL;
                }
                if (fn->self_kind == MB_SELF_REF_MUT && !recv_is_mut &&
                    !(recv_ty->kind == MB_TY_REF && recv_ty->is_mut)) {
                    r_error_sym(r, e->span, "cannot call '&mut self' method on immutable receiver", e->name);
                    return NULL;
                }
                if (e->arg_count != fn->param_count) {
                    r_error_sym(r, e->span, "wrong number of arguments for method", e->name);
                    return NULL;
                }
                for (i = 0u; i < e->arg_count; i += 1u) {
                    MbType *at = resolve_expr(r, e->args[i], fn->params[i].ty);
                    if (at == NULL || !mb_type_compat(fn->params[i].ty, at)) {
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
            if (bt == NULL) { return NULL; }
            if (bt->kind == MB_TY_REF) {
                e->receiver_is_ptr = (bt->inner != NULL && bt->inner->is_dst_struct) ? false : true;
                st_ty = bt->inner;
            } else {
                e->receiver_is_ptr = false;
                st_ty = bt;
            }
            if (st_ty == NULL || st_ty->kind != MB_TY_NAMED || st_ty->is_enum_ty || st_ty->resolved_sym_idx < 0) {
                r_error_sym(r, e->span, "field access on non-struct type for field", e->name);
                return NULL;
            }
            st = get_struct(r, (size_t)st_ty->resolved_sym_idx);
            fi = find_struct_field(st, e->name);
            if (fi < 0) {
                r_error_sym2(r, e->span, "unknown field", e->name, "on struct", st->name);
                return NULL;
            }
            e->resolved_ty = st->fields[fi].ty;
            return e->resolved_ty;
        }

        case MB_EXPR_INDEX: {
            MbType *lhs_exp = NULL;
            MbType *bt;
            MbType *usize_ty = make_prim_ty(r, MB_PRIM_USIZE, e->rhs->span);
            if (e->rhs->kind != MB_EXPR_RANGE && expected != NULL && e->lhs->kind == MB_EXPR_IDENT) {
                MbLocal *ml = find_local_mut(r, e->lhs->name);
                if (ml != NULL && ml->untyped_int_let != NULL && ml->ty != NULL && ml->ty->kind == MB_TY_ARRAY) {
                    lhs_exp = make_array_ty(r, expected, ml->ty->array_len, ml->ty->span);
                }
            }
            bt = resolve_expr(r, e->lhs, lhs_exp);
            if (bt == NULL) { return NULL; }
            /* Deref / as_slice indexing & range slicing for Vec, UnmanagedVec, FrameVec, SmallVec, etc. */
            {
                MbType *st_ty = (bt->kind == MB_TY_REF) ? bt->inner : bt;
                if (st_ty != NULL && st_ty->kind == MB_TY_NAMED && !st_ty->is_enum_ty &&
                    !mb_str_eq_cstr(st_ty->name, "MbString")) {
                    bool want_mut = (bt->kind == MB_TY_REF) ? bt->is_mut : is_lvalue_mutable(r, e->lhs);
                    int32_t dfi = -1;
                    MbStr dname = mb_str_empty();
                    if (want_mut) {
                        dfi = find_or_instantiate_method(r, st_ty, mb_str_from_cstr("deref_mut"), NULL, 0u, e->span);
                        if (dfi >= 0) { dname = mb_str_from_cstr("deref_mut"); }
                        if (dfi < 0) {
                            dfi = find_or_instantiate_method(r, st_ty, mb_str_from_cstr("as_mut_slice"), NULL, 0u, e->span);
                            if (dfi >= 0) { dname = mb_str_from_cstr("as_mut_slice"); }
                        }
                    }
                    if (dfi < 0) {
                        dfi = find_or_instantiate_method(r, st_ty, mb_str_from_cstr("deref"), NULL, 0u, e->span);
                        if (dfi >= 0) { dname = mb_str_from_cstr("deref"); }
                    }
                    if (dfi < 0) {
                        dfi = find_or_instantiate_method(r, st_ty, mb_str_from_cstr("as_slice"), NULL, 0u, e->span);
                        if (dfi >= 0) { dname = mb_str_from_cstr("as_slice"); }
                    }
                    if (dfi >= 0) {
                        const MbItem *dfn = get_fn(r, (size_t)dfi)->item;
                        if (dfn->ret_ty != NULL &&
                            (dfn->ret_ty->kind == MB_TY_SLICE ||
                             (dfn->ret_ty->kind == MB_TY_REF && dfn->ret_ty->inner != NULL &&
                              dfn->ret_ty->inner->kind == MB_TY_PRIM && dfn->ret_ty->inner->prim == MB_PRIM_STR))) {
                            MbExpr *mc = (MbExpr *)mb_arena_alloc(r->arena, sizeof(MbExpr), 8u);
                            mc->kind = MB_EXPR_METHOD_CALL;
                            mc->span = e->lhs->span;
                            mc->lhs = e->lhs;
                            mc->name = dname;
                            mc->is_method_self_ref = (dfn->self_kind != MB_SELF_VAL);
                            mc->is_method_self_mut = (dfn->self_kind == MB_SELF_REF_MUT);
                            mc->receiver_is_ptr = (bt->kind == MB_TY_REF);
                            mc->resolved_fn_idx = dfi;
                            mc->resolved_struct_idx = -1;
                            mc->resolved_enum_idx = -1;
                            mc->resolved_variant_idx = -1;
                            mc->resolved_closure_call_id = -1;
                            mc->resolved_dyn_trait_idx = -1;
                            mc->resolved_dyn_method_idx = -1;
                            mc->resolved_const_item_idx = -1;
                            mc->resolved_ty = dfn->ret_ty;
                            mc->pre_resolved = true;
                            e->lhs = mc;
                            bt = dfn->ret_ty;
                        }
                    }
                }
            }
            if (e->rhs->kind == MB_EXPR_RANGE) {
                if (resolve_expr(r, e->rhs, usize_ty) == NULL) { return NULL; }
                if (bt->kind == MB_TY_SLICE || bt->kind == MB_TY_ARRAY) {
                    bool is_m = (bt->kind == MB_TY_SLICE) ? bt->is_mut : is_lvalue_mutable(r, e->lhs);
                    e->is_slice_range_index = true;
                    e->is_array_index = (bt->kind == MB_TY_ARRAY);
                    e->resolved_array_len = (bt->kind == MB_TY_ARRAY) ? bt->array_len : 0u;
                    e->resolved_ty = make_slice_ty(r, bt->inner, is_m, e->span);
                    return e->resolved_ty;
                }
                if (bt->kind == MB_TY_REF && bt->inner != NULL && bt->inner->kind == MB_TY_ARRAY) {
                    e->is_slice_range_index = true;
                    e->is_array_index = true;
                    e->resolved_array_len = bt->inner->array_len;
                    e->resolved_ty = make_slice_ty(r, bt->inner->inner, bt->is_mut, e->span);
                    return e->resolved_ty;
                }
                if (bt->kind == MB_TY_REF && bt->inner != NULL &&
                    bt->inner->kind == MB_TY_PRIM && bt->inner->prim == MB_PRIM_STR) {
                    e->is_slice_range_index = true;
                    e->is_array_index = false;
                    e->resolved_ty = bt;
                    return bt;
                }
                r_error(r, e->span, "range slicing requires a slice or array");
                return NULL;
            }
            {
                MbType *it = resolve_expr(r, e->rhs, usize_ty);
                if (it == NULL) { return NULL; }
                /* Support indexing slices / arrays / &str / MbString with a `Range<usize>` struct value */
                if (it->kind == MB_TY_NAMED && !it->is_enum_ty && it->resolved_sym_idx >= 0) {
                    const MbItem *rst = get_struct(r, (size_t)it->resolved_sym_idx);
                    if (rst->field_count == 2u &&
                        mb_str_eq_cstr(rst->fields[0].name, "start") &&
                        mb_str_eq_cstr(rst->fields[1].name, "end")) {
                        if (bt->kind == MB_TY_SLICE || bt->kind == MB_TY_ARRAY) {
                            bool is_m = (bt->kind == MB_TY_SLICE) ? bt->is_mut : is_lvalue_mutable(r, e->lhs);
                            e->is_slice_range_index = true;
                            e->is_array_index = (bt->kind == MB_TY_ARRAY);
                            e->resolved_array_len = (bt->kind == MB_TY_ARRAY) ? bt->array_len : 0u;
                            e->resolved_ty = make_slice_ty(r, bt->inner, is_m, e->span);
                            return e->resolved_ty;
                        }
                        if (bt->kind == MB_TY_REF && bt->inner != NULL && bt->inner->kind == MB_TY_ARRAY) {
                            e->is_slice_range_index = true;
                            e->is_array_index = true;
                            e->resolved_array_len = bt->inner->array_len;
                            e->resolved_ty = make_slice_ty(r, bt->inner->inner, bt->is_mut, e->span);
                            return e->resolved_ty;
                        }
                        if (bt->kind == MB_TY_REF && bt->inner != NULL &&
                            bt->inner->kind == MB_TY_PRIM && bt->inner->prim == MB_PRIM_STR) {
                            e->is_slice_range_index = true;
                            e->is_array_index = false;
                            e->resolved_ty = bt;
                            return bt;
                        }
                        if ((bt->kind == MB_TY_NAMED && !bt->is_enum_ty && mb_str_eq_cstr(bt->name, "MbString")) ||
                            (bt->kind == MB_TY_REF && bt->inner != NULL && bt->inner->kind == MB_TY_NAMED &&
                             !bt->inner->is_enum_ty && mb_str_eq_cstr(bt->inner->name, "MbString"))) {
                            bool is_m = (bt->kind == MB_TY_REF) ? bt->is_mut : is_lvalue_mutable(r, e->lhs);
                            e->is_slice_range_index = true;
                            e->is_array_index = false;
                            e->resolved_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, e->span), is_m, e->span);
                            return e->resolved_ty;
                        }
                    }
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
                if (bt->kind == MB_TY_REF && bt->inner != NULL && bt->inner->kind == MB_TY_ARRAY) {
                    e->is_array_index = true;
                    e->resolved_array_len = bt->inner->array_len;
                    e->resolved_ty = bt->inner->inner;
                    return e->resolved_ty;
                }
                r_error(r, e->span, "indexing requires a slice or fixed-size array");
                return NULL;
            }
        }

        case MB_EXPR_STRUCT_LIT: {
            MbResolvedPath rp;
            if (e->resolved_struct_idx >= 0 && e->resolved_ty != NULL) {
                return e->resolved_ty;
            }
            if (!resolve_mod_path(r, r->cur_mod_id, e->path_segs, e->path_seg_count, &rp)) {
                r_error_sym(r, e->span, "unresolved struct literal path",
                            e->path_seg_count > 0u ? e->path_segs[0] : e->name);
                return NULL;
            }

            /* Enum struct variant literal: `Enum::Variant { ... }` */
            if (rp.has_tail) {
                int32_t eti = find_enum_tmpl_in(r, rp.mod_id, rp.item_name);
                const MbItem *en;
                int32_t vi;
                const MbVariantDecl *vd;
                MbStr cname;
                int32_t conc_ei;
                size_t i;
                if (eti < 0) { eti = find_enum_tmpl_in(r, 0, rp.item_name); }
                if (eti < 0) {
                    r_error_sym(r, e->span, "unknown enum", rp.item_name);
                    return NULL;
                }
                {
                    MbType **targs = NULL;
                    size_t tc = e->type_arg_count;
                    if (tc > 0u) {
                        targs = (MbType **)mb_arena_alloc_array(r->arena, tc, sizeof(MbType *), 8u);
                        for (i = 0u; i < tc; i += 1u) {
                            targs[i] = mb_clone_type_subst(r->arena, e->type_args[i], NULL);
                            if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) {
                                return NULL;
                            }
                        }
                    }
                    conc_ei = instantiate_enum(r, eti, targs, tc, e->span, &cname);
                    if (conc_ei < 0) { return NULL; }
                }
                en = get_enum(r, (size_t)conc_ei);
                vi = find_enum_variant(en, rp.tail_name);
                if (vi < 0) {
                    r_error_sym2(r, e->span, "unknown variant", rp.tail_name, "on enum", en->name);
                    return NULL;
                }
                vd = &en->variants[vi];
                if (vd->kind != MB_VAR_STRUCT || e->field_count != vd->field_count) {
                    r_error_sym(r, e->span, "struct variant mismatch for", rp.tail_name);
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
                        r_error_sym2(r, e->fields[i].span, "unknown field", e->fields[i].name, "in variant", rp.tail_name);
                        return NULL;
                    }
                    vt = resolve_expr(r, e->fields[i].value, fty);
                    if (vt == NULL || !mb_type_compat(fty, vt)) {
                        r_error(r, e->fields[i].span, "field initializer type mismatch");
                        return NULL;
                    }
                }
                e->resolved_enum_idx = conc_ei;
                e->resolved_variant_idx = vi;
                e->resolved_ty = make_named_ty(r, cname, conc_ei, true, false, e->span);
                return e->resolved_ty;
            }

            /* Regular struct literal (including generic `Pair { a: 1, b: true }` & `Self { ... }`) */
            {
                int32_t conc_si = -1;
                MbStr cname = mb_str_empty();
                const MbItem *st;
                size_t i;

                if (mb_str_eq_cstr(rp.item_name, "Self") && r->cur_self_ty != NULL &&
                    r->cur_self_ty->kind == MB_TY_NAMED && !r->cur_self_ty->is_enum_ty &&
                    r->cur_self_ty->resolved_sym_idx >= 0) {
                    conc_si = r->cur_self_ty->resolved_sym_idx;
                    cname = r->cur_self_ty->name;
                } else {
                    int32_t sti = find_struct_tmpl_in(r, rp.mod_id, rp.item_name);
                    if (sti < 0) { sti = find_struct_tmpl_in(r, 0, rp.item_name); }
                    if (sti >= 0) {
                        MbSymItem *ssi = get_struct_tmpl(r, (size_t)sti);
                        MbItem *tmpl = ssi->item;
                        MbType **targs = NULL;
                        if (tmpl->generic_count > 0u) {
                            targs = (MbType **)mb_arena_alloc_array(r->arena, tmpl->generic_count, sizeof(MbType *), 8u);
                            if (e->type_arg_count == tmpl->generic_count) {
                                for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                    targs[i] = mb_clone_type_subst(r->arena, e->type_args[i], NULL);
                                    if (!resolve_type(r, targs[i], r->cur_mod_id, r->cur_self_ty)) {
                                        return NULL;
                                    }
                                }
                            } else {
                                bool all_known = true;
                                /* Infer struct generic args from expected type / cur_self_ty first, then field initializers */
                                if (expected != NULL && expected->kind == MB_TY_NAMED &&
                                    !expected->is_enum_ty && expected->resolved_sym_idx >= 0) {
                                    MbItem *exp_st = get_struct(r, (size_t)expected->resolved_sym_idx);
                                    if (exp_st->inst_type_arg_count == tmpl->generic_count) {
                                        for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                            targs[i] = exp_st->inst_type_args[i];
                                        }
                                    }
                                }
                                if (r->cur_self_ty != NULL && r->cur_self_ty->kind == MB_TY_NAMED &&
                                    !r->cur_self_ty->is_enum_ty && r->cur_self_ty->resolved_sym_idx >= 0) {
                                    MbItem *self_st = get_struct(r, (size_t)r->cur_self_ty->resolved_sym_idx);
                                    if (self_st->inst_type_arg_count == tmpl->generic_count) {
                                        for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                            if (targs[i] == NULL) { targs[i] = self_st->inst_type_args[i]; }
                                        }
                                    }
                                }
                                for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                    if (targs[i] == NULL) { all_known = false; break; }
                                }
                                if (!all_known) {
                                    for (i = 0u; i < e->field_count; i += 1u) {
                                        int32_t fi = find_struct_field(tmpl, e->fields[i].name);
                                        MbType *vt;
                                        if (fi < 0) {
                                            r_error_sym2(r, e->fields[i].span, "unknown field", e->fields[i].name,
                                                         "on struct", ssi->local_name);
                                            return NULL;
                                        }
                                        vt = resolve_expr(r, e->fields[i].value, NULL);
                                        if (vt == NULL) { return NULL; }
                                        (void)unify_type_pattern(r, tmpl->fields[fi].ty, vt,
                                                                 tmpl->generics, tmpl->generic_count, targs, ssi->mod_id);
                                    }
                                }
                                for (i = 0u; i < tmpl->generic_count; i += 1u) {
                                    if (targs[i] == NULL) {
                                        r_error_sym(r, e->span, "cannot infer type argument for struct", ssi->local_name);
                                        return NULL;
                                    }
                                }
                            }
                        }
                        conc_si = instantiate_struct(r, sti, targs, tmpl->generic_count, e->span, &cname);
                        if (conc_si < 0) { return NULL; }
                    } else {
                        conc_si = find_concrete_struct(r, rp.item_name);
                        if (conc_si >= 0) {
                            cname = rp.item_name;
                        }
                    }
                }

                if (conc_si < 0) {
                    r_error_sym(r, e->span, "unknown struct", rp.item_name);
                    return NULL;
                }
                st = get_struct(r, (size_t)conc_si);
                if (e->struct_base != NULL) {
                    MbType *st_ty = make_named_ty(r, cname, conc_si, false, false, e->span);
                    MbType *bt = resolve_expr(r, e->struct_base, st_ty);
                    if (bt == NULL || !mb_type_compat(st_ty, bt)) {
                        r_error(r, e->struct_base->span, "struct update base type mismatch");
                        return NULL;
                    }
                } else if (e->field_count != st->field_count) {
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
                        r_error_sym2(r, e->fields[i].span, "unknown field", e->fields[i].name, "on struct", st->name);
                        return NULL;
                    }
                    vt = resolve_expr(r, e->fields[i].value, st->fields[fi].ty);
                    if (vt == NULL || !mb_type_compat(st->fields[fi].ty, vt)) {
                        r_error(r, e->fields[i].span, "field initializer type mismatch");
                        return NULL;
                    }
                }
                e->resolved_struct_idx = conc_si;
                e->resolved_ty = make_named_ty(r, cname, conc_si, false, false, e->span);
                return e->resolved_ty;
            }
        }

        case MB_EXPR_ARRAY_LIT: {
            MbType *elem_exp = (expected != NULL && (expected->kind == MB_TY_ARRAY || expected->kind == MB_TY_SLICE))
                                   ? expected->inner
                                   : NULL;
            if (!e->is_array_repeat && e->elem_count == 0u) {
                /* Empty slice literal `&[]` */
                MbType *et = (elem_exp != NULL) ? elem_exp : make_prim_ty(r, MB_PRIM_U8, e->span);
                e->resolved_ty = make_array_ty(r, et, 0u, e->span);
                return e->resolved_ty;
            }
            if (e->is_array_repeat) {
                MbType *et = resolve_expr(r, e->lhs, elem_exp);
                if (et == NULL) { return NULL; }
                if (e->repeat_count == 0u && e->repeat_count_expr != NULL) {
                    uint64_t cnt = 0u;
                    if (!eval_const_u64(r, e->repeat_count_expr, r->cur_mod_id, &cnt) || cnt == 0u) {
                        r_error(r, e->repeat_count_expr->span, "array repeat count must evaluate to a positive constant integer");
                        return NULL;
                    }
                    e->repeat_count = cnt;
                }
                e->resolved_ty = make_array_ty(r, et, e->repeat_count, e->span);
                return e->resolved_ty;
            }
            {
                MbType *elem_ty = NULL;
                size_t i;
                for (i = 0u; i < e->elem_count; i += 1u) {
                    MbType *et = resolve_expr(r, e->elems[i], (elem_ty != NULL) ? elem_ty : elem_exp);
                    if (et == NULL) { return NULL; }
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
            bool is_labeled = (e->label.len > 0u);
            r->scope_depth += 1u;
            if (is_labeled) {
                r->loop_depth += 1u;
            }
            for (i = 0u; i < e->stmt_count; i += 1u) {
                MbStmt *st = e->stmts[i];
                if (st->kind == MB_STMT_LET) {
                    MbType *init_ty;
                    MbType *hint_ty = st->ty;
                    if (st->ty != NULL && !resolve_type(r, st->ty, r->cur_mod_id, r->cur_self_ty)) {
                        pop_scope(r);
                        return NULL;
                    }
                    if (hint_ty == NULL && st->pat == NULL && st->init != NULL &&
                        st->init->kind == MB_EXPR_INT && st->init->int_suffix == MB_PRIM_NONE) {
                        size_t j;
                        bool used_as_usize = expr_uses_ident_as_usize(e->tail, st->name);
                        for (j = i + 1u; !used_as_usize && j < e->stmt_count; j += 1u) {
                            const MbStmt *ns = e->stmts[j];
                            if (ns->kind == MB_STMT_LET) {
                                used_as_usize = expr_uses_ident_as_usize(ns->init, st->name) ||
                                                expr_uses_ident_as_usize(ns->else_branch, st->name);
                            } else if (ns->kind == MB_STMT_EXPR) {
                                used_as_usize = expr_uses_ident_as_usize(ns->expr, st->name);
                            }
                        }
                        if (used_as_usize) {
                            hint_ty = make_prim_ty(r, MB_PRIM_USIZE, st->span);
                        }
                    }
                    if (hint_ty == NULL && st->pat != NULL && st->pat->kind == MB_PAT_TUPLE &&
                        st->init != NULL &&
                        (st->init->kind == MB_EXPR_TUPLE || st->init->kind == MB_EXPR_MATCH ||
                         st->init->kind == MB_EXPR_IF || st->init->kind == MB_EXPR_BLOCK)) {
                        size_t tk;
                        for (tk = 0u; tk < st->pat->sub_pat_count; tk += 1u) {
                            const MbPat *sp = st->pat->sub_pats[tk];
                            if (sp->kind == MB_PAT_IDENT) {
                                size_t j;
                                MbPrimKind inferred_pk = MB_PRIM_NONE;
                                bool used_us = expr_uses_ident_as_usize(e->tail, sp->name);
                                if (!used_us && e->tail != NULL && e->tail->kind == MB_EXPR_IDENT &&
                                    mb_str_eq(e->tail->name, sp->name) &&
                                    r->cur_fn != NULL && r->cur_fn->ret_ty != NULL &&
                                    r->cur_fn->ret_ty->kind == MB_TY_PRIM &&
                                    r->cur_fn->ret_ty->prim == MB_PRIM_USIZE) {
                                    used_us = true;
                                }
                                for (j = i + 1u; !used_us && j < e->stmt_count; j += 1u) {
                                    const MbStmt *ns = e->stmts[j];
                                    if (ns->kind == MB_STMT_LET) {
                                        used_us = expr_uses_ident_as_usize(ns->init, sp->name) ||
                                                  expr_uses_ident_as_usize(ns->else_branch, sp->name);
                                    } else if (ns->kind == MB_STMT_EXPR) {
                                        used_us = expr_uses_ident_as_usize(ns->expr, sp->name);
                                    }
                                }
                                if (used_us) {
                                    inferred_pk = MB_PRIM_USIZE;
                                } else {
                                    inferred_pk = expr_infer_ident_prim(r, e->tail, sp->name);
                                    for (j = i + 1u; inferred_pk == MB_PRIM_NONE && j < e->stmt_count; j += 1u) {
                                        const MbStmt *ns = e->stmts[j];
                                        if (ns->kind == MB_STMT_LET) {
                                            inferred_pk = expr_infer_ident_prim(r, ns->init, sp->name);
                                            if (inferred_pk == MB_PRIM_NONE) {
                                                inferred_pk = expr_infer_ident_prim(r, ns->else_branch, sp->name);
                                            }
                                        } else if (ns->kind == MB_STMT_EXPR) {
                                            inferred_pk = expr_infer_ident_prim(r, ns->expr, sp->name);
                                        }
                                    }
                                }
                                if (inferred_pk != MB_PRIM_NONE) {
                                    apply_tuple_elem_prim(st->init, tk, inferred_pk);
                                }
                            }
                        }
                    }
                    if (hint_ty == NULL && st->pat == NULL && st->init != NULL &&
                        is_untyped_int_array_expr(st->init)) {
                        size_t j;
                        MbType *el_hint = find_copy_from_slice_dst_el(r, e->tail, st->name);
                        for (j = i + 1u; el_hint == NULL && j < e->stmt_count; j += 1u) {
                            const MbStmt *ns = e->stmts[j];
                            if (ns->kind == MB_STMT_EXPR) {
                                el_hint = find_copy_from_slice_dst_el(r, ns->expr, st->name);
                            } else if (ns->kind == MB_STMT_LET) {
                                el_hint = find_copy_from_slice_dst_el(r, ns->init, st->name);
                            }
                        }
                        if (el_hint != NULL) {
                            hint_ty = make_array_ty(r, el_hint, 1u, st->span);
                        }
                    }
                    if (hint_ty == NULL && st->pat == NULL && st->init != NULL &&
                        (st->init->kind == MB_EXPR_CALL ||
                         (st->init->kind == MB_EXPR_TRY && st->init->lhs != NULL && st->init->lhs->kind == MB_EXPR_CALL))) {
                        size_t j;
                        hint_ty = infer_closure_param_from_body(r, e->tail, st->name);
                        for (j = i + 1u; hint_ty == NULL && j < e->stmt_count; j += 1u) {
                            const MbStmt *ns = e->stmts[j];
                            if (ns->kind == MB_STMT_EXPR) {
                                hint_ty = infer_closure_param_from_body(r, ns->expr, st->name);
                            }
                        }
                    }
                    if (hint_ty == NULL && st->pat == NULL && st->init != NULL &&
                        st->init->kind == MB_EXPR_ARRAY_LIT && st->init->is_array_repeat &&
                        st->init->lhs != NULL && st->init->lhs->kind == MB_EXPR_INT &&
                        st->init->lhs->int_suffix == MB_PRIM_NONE) {
                        /* Default `[0; N]` byte buffers (e.g. `let mut word = [0; WORD]; word.copy_from_slice(...)`)
                         * to `[u8; N]` when used with `copy_from_slice` / `from_ne_bytes` / `from_le_bytes`. */
                        size_t j;
                        bool is_byte_arr = false;
                        for (j = i + 1u; !is_byte_arr && j < e->stmt_count; j += 1u) {
                            const MbStmt *ns = e->stmts[j];
                            if (ns->kind == MB_STMT_EXPR && ns->expr != NULL &&
                                ns->expr->kind == MB_EXPR_METHOD_CALL &&
                                mb_str_eq_cstr(ns->expr->name, "copy_from_slice") &&
                                ns->expr->lhs != NULL && ns->expr->lhs->kind == MB_EXPR_IDENT &&
                                mb_str_eq(ns->expr->lhs->name, st->name)) {
                                is_byte_arr = true;
                            }
                        }
                        if (is_byte_arr) {
                            hint_ty = make_array_ty(r, make_prim_ty(r, MB_PRIM_U8, st->span), 1u, st->span);
                        }
                    }
                    if (st->init == NULL) {
                        st->resolved_ty = (st->ty != NULL) ? st->ty : make_prim_ty(r, MB_PRIM_I64, st->span);
                        if (st->pat != NULL) {
                            if (!bind_let_pattern(r, st->pat, st->resolved_ty)) {
                                pop_scope(r);
                                return NULL;
                            }
                        } else {
                            if (!push_local_cname(r, st->name, st->resolved_ty, st->is_mut, false, &st->resolved_c_name)) {
                                pop_scope(r);
                                r_error(r, st->span, "out of memory");
                                return NULL;
                            }
                            if (st->ty == NULL && r->locals.len > 0u) {
                                ((MbLocal *)r->locals.data)[r->locals.len - 1u].uninit_let = st;
                            }
                        }
                        continue;
                    }
                    if (st->ty == NULL && st->pat == NULL && st->init != NULL &&
                        st->init->kind == MB_EXPR_IDENT && mb_str_eq_cstr(st->init->name, "None")) {
                        if (r->cur_fn != NULL && r->cur_fn->ret_ty != NULL &&
                            r->cur_fn->ret_ty->kind == MB_TY_NAMED && r->cur_fn->ret_ty->is_enum_ty &&
                            r->cur_fn->ret_ty->resolved_sym_idx >= 0 &&
                            get_enum(r, (size_t)r->cur_fn->ret_ty->resolved_sym_idx)->is_option_enum) {
                            bool used_as_ret = false;
                            size_t sj;
                            for (sj = i + 1u; sj < e->stmt_count; sj += 1u) {
                                if (e->stmts[sj]->kind == MB_STMT_EXPR &&
                                    expr_returns_ident(e->stmts[sj]->expr, st->name)) {
                                    used_as_ret = true;
                                    break;
                                }
                            }
                            if (!used_as_ret && expr_returns_ident(e->tail, st->name)) {
                                used_as_ret = true;
                            }
                            if (used_as_ret) {
                                hint_ty = r->cur_fn->ret_ty;
                            }
                        }
                        if (hint_ty == NULL) {
                            st->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, st->span);
                            if (!push_local_cname(r, st->name, st->resolved_ty, st->is_mut, false, &st->resolved_c_name)) {
                                pop_scope(r);
                                r_error(r, st->span, "out of memory");
                                return NULL;
                            }
                            if (r->locals.len > 0u) {
                                ((MbLocal *)r->locals.data)[r->locals.len - 1u].uninit_let = st;
                            }
                            continue;
                        }
                    }
                    if (hint_ty == NULL && st->pat == NULL && expected != NULL &&
                        e->tail != NULL && e->tail->kind == MB_EXPR_IDENT &&
                        mb_str_eq(e->tail->name, st->name)) {
                        hint_ty = expected;
                    }
                    init_ty = resolve_expr(r, st->init, hint_ty);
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
                    if (st->else_branch != NULL) {
                        if (resolve_expr(r, st->else_branch, NULL) == NULL) {
                            pop_scope(r);
                            return NULL;
                        }
                    }
                    if (st->pat != NULL) {
                        if (!bind_let_pattern(r, st->pat, st->resolved_ty)) {
                            pop_scope(r);
                            return NULL;
                        }
                    } else {
                        if (!push_local_cname(r, st->name, st->resolved_ty, st->is_mut, false, &st->resolved_c_name)) {
                            pop_scope(r);
                            r_error(r, st->span, "out of memory");
                            return NULL;
                        }
                        if (st->ty == NULL && st->init != NULL && r->locals.len > 0u) {
                            if (st->init->kind == MB_EXPR_INT && st->init->int_suffix == MB_PRIM_NONE) {
                                ((MbLocal *)r->locals.data)[r->locals.len - 1u].untyped_int_let = st;
                            } else if (is_untyped_int_array_expr(st->init)) {
                                ((MbLocal *)r->locals.data)[r->locals.len - 1u].untyped_int_let = st;
                            } else if ((st->init->rt_method == MB_RT_SIMD_SPLAT &&
                                        st->init->callee != NULL && st->init->callee->type_arg_count == 0u) ||
                                       (st->init->rt_method == MB_RT_SIMD_FROM_ARRAY && st->init->arg_count == 1u &&
                                        st->init->args[0]->rt_method == MB_RT_ARRAY_FROM_FN)) {
                                ((MbLocal *)r->locals.data)[r->locals.len - 1u].untyped_int_let = st;
                            } else if (st->init->kind == MB_EXPR_IDENT) {
                                size_t li;
                                for (li = r->locals.len - 1u; li > 0u; ) {
                                    li -= 1u;
                                    if (mb_str_eq(((MbLocal *)r->locals.data)[li].name, st->init->name)) {
                                        if (((MbLocal *)r->locals.data)[li].untyped_int_let != NULL) {
                                            ((MbLocal *)r->locals.data)[r->locals.len - 1u].untyped_int_let = st;
                                            ((MbLocal *)r->locals.data)[r->locals.len - 1u].untyped_int_src_idx = li + 1u;
                                        }
                                        break;
                                    }
                                }
                            }
                        }
                    }
                } else if (st->kind == MB_STMT_ITEM) {
                    if (st->item != NULL) {
                        MbItem *li = st->item;
                        if (li->kind == MB_ITEM_CONST && li->const_ty != NULL && li->const_val != NULL) {
                            if (find_const_in(r, r->cur_mod_id, li->name) < 0) {
                                uint64_t cv = 0u;
                                if (!collect_mod_items(r, r->cur_mod_id, &li, 1u)) {
                                    pop_scope(r);
                                    return NULL;
                                }
                                if (!resolve_type(r, li->const_ty, r->cur_mod_id, r->cur_self_ty) ||
                                    resolve_expr(r, li->const_val, li->const_ty) == NULL) {
                                    pop_scope(r);
                                    return NULL;
                                }
                                if (eval_const_u64(r, li->const_val, r->cur_mod_id, &cv)) {
                                    li->resolved_const_u64 = cv;
                                    li->resolved_const_i64 = (int64_t)cv;
                                    li->has_resolved_const_int = true;
                                }
                            }
                        } else if (li->kind == MB_ITEM_STRUCT) {
                            if (find_struct_tmpl_in(r, r->cur_mod_id, li->name) < 0) {
                                if (!collect_mod_items(r, r->cur_mod_id, &li, 1u)) {
                                    pop_scope(r);
                                    return NULL;
                                }
                            }
                        } else if (li->kind == MB_ITEM_ENUM) {
                            if (find_enum_tmpl_in(r, r->cur_mod_id, li->name) < 0) {
                                if (!collect_mod_items(r, r->cur_mod_id, &li, 1u)) {
                                    pop_scope(r);
                                    return NULL;
                                }
                            }
                        } else if (li->kind == MB_ITEM_FN) {
                            if (find_fn_tmpl_in(r, r->cur_mod_id, li->name) < 0) {
                                if (!collect_mod_items(r, r->cur_mod_id, &li, 1u)) {
                                    pop_scope(r);
                                    return NULL;
                                }
                            }
                        } else if (li->kind == MB_ITEM_USE || li->kind == MB_ITEM_TYPE_ALIAS || li->kind == MB_ITEM_IMPL) {
                            if (!collect_mod_items(r, r->cur_mod_id, &li, 1u)) {
                                pop_scope(r);
                                return NULL;
                            }
                        }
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
                    if (is_labeled) { r->loop_depth -= 1u; }
                    pop_scope(r);
                    return NULL;
                }
            } else if (e->stmt_count > 0u &&
                       e->stmts[e->stmt_count - 1u]->kind == MB_STMT_EXPR &&
                       e->stmts[e->stmt_count - 1u]->expr != NULL &&
                       e->stmts[e->stmt_count - 1u]->expr->resolved_ty != NULL &&
                       e->stmts[e->stmt_count - 1u]->expr->resolved_ty->kind == MB_TY_PRIM &&
                       e->stmts[e->stmt_count - 1u]->expr->resolved_ty->prim == MB_PRIM_NEVER) {
                tail_ty = make_prim_ty(r, MB_PRIM_NEVER, e->span);
            } else {
                tail_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            }
            if (is_labeled) {
                r->loop_depth -= 1u;
            }
            pop_scope(r);
            e->resolved_ty = tail_ty;
            return tail_ty;
        }

        case MB_EXPR_IF: {
            MbType *tt;
            if (e->let_pat != NULL) {
                MbType *st = resolve_expr(r, e->let_scrut, NULL);
                if (st == NULL) { return NULL; }
                r->scope_depth += 1u;
                if (!resolve_pat_rec(r, e->let_pat, st, true, NULL)) {
                    pop_scope(r);
                    return NULL;
                }
                if (e->let_guard != NULL) {
                    MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->let_guard->span);
                    MbType *gt = resolve_expr(r, e->let_guard, bt);
                    if (gt == NULL || gt->kind != MB_TY_PRIM || gt->prim != MB_PRIM_BOOL) {
                        pop_scope(r);
                        r_error(r, e->let_guard->span, "'if let' guard must have type 'bool'");
                        return NULL;
                    }
                }
                tt = resolve_expr(r, e->then_branch, expected);
                pop_scope(r);
                if (tt == NULL) { return NULL; }
            } else {
                MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->cond->span);
                MbType *ct = resolve_expr(r, e->cond, bt);
                if (ct == NULL) { return NULL; }
                if (ct->kind != MB_TY_PRIM || ct->prim != MB_PRIM_BOOL) {
                    r_error(r, e->cond->span, "'if' condition must have type 'bool'");
                    return NULL;
                }
                tt = resolve_expr(r, e->then_branch, expected);
                if (tt == NULL) { return NULL; }
            }
            if (e->else_branch != NULL) {
                MbType *et = resolve_expr(r, e->else_branch, mb_type_is_never(tt) ? expected : tt);
                if (et == NULL) { return NULL; }
                if (!mb_type_compat(tt, et)) {
                    if (tt->kind == MB_TY_PRIM && (tt->prim == MB_PRIM_I64 || tt->prim == MB_PRIM_I32) &&
                        et->kind == MB_TY_PRIM && mb_prim_is_int(et->prim) &&
                        is_untyped_int_expr(e->then_branch)) {
                        retype_untyped_int_expr(e->then_branch, et);
                        tt = et;
                    } else if (et->kind == MB_TY_PRIM && (et->prim == MB_PRIM_I64 || et->prim == MB_PRIM_I32) &&
                               tt->kind == MB_TY_PRIM && mb_prim_is_int(tt->prim) &&
                               is_untyped_int_expr(e->else_branch)) {
                        retype_untyped_int_expr(e->else_branch, tt);
                        et = tt;
                    } else {
                        r_error(r, e->span, "'if' and 'else' branches have incompatible types");
                        return NULL;
                    }
                }
                e->resolved_ty = mb_type_is_never(tt) ? et : tt;
            } else {
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            }
            return e->resolved_ty;
        }

        case MB_EXPR_WHILE: {
            if (e->let_pat != NULL) {
                MbType *st = resolve_expr(r, e->let_scrut, NULL);
                if (st == NULL) { return NULL; }
                r->scope_depth += 1u;
                if (!resolve_pat_rec(r, e->let_pat, st, true, NULL)) {
                    pop_scope(r);
                    return NULL;
                }
                r->loop_depth += 1u;
                if (resolve_expr(r, e->then_branch, NULL) == NULL) {
                    r->loop_depth -= 1u;
                    pop_scope(r);
                    return NULL;
                }
                r->loop_depth -= 1u;
                pop_scope(r);
                e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
                return e->resolved_ty;
            }
            {
                MbType *bt = make_prim_ty(r, MB_PRIM_BOOL, e->cond->span);
                MbType *ct = resolve_expr(r, e->cond, bt);
                if (ct == NULL) { return NULL; }
                if (ct->kind != MB_TY_PRIM || ct->prim != MB_PRIM_BOOL) {
                    r_error(r, e->cond->span, "'while' condition must have type 'bool'");
                    return NULL;
                }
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

        case MB_EXPR_FOR: {
            MbType *range_hint = NULL;
            MbType *iter_ty;
            MbType *bind_ty = NULL;
            MbPat *pat = e->for_pat;
            if (e->cond->kind == MB_EXPR_RANGE && pat != NULL && pat->kind == MB_PAT_IDENT &&
                e->cond->lhs != NULL && e->cond->lhs->kind == MB_EXPR_INT && e->cond->lhs->int_suffix == MB_PRIM_NONE &&
                expr_uses_ident_in_index(e->then_branch, pat->name)) {
                range_hint = make_prim_ty(r, MB_PRIM_USIZE, e->cond->span);
            }
            iter_ty = resolve_expr(r, e->cond, range_hint);
            if (iter_ty == NULL) { return NULL; }

            r->scope_depth += 1u;
            if (e->cond->kind == MB_EXPR_RANGE) {
                e->for_is_range = true;
                e->for_bind_by_val = true;
                e->for_elem_ty = iter_ty;
                bind_ty = iter_ty;
            } else if (e->cond->kind == MB_EXPR_METHOD_CALL && e->cond->rt_method == MB_RT_RANGE_STEP_BY) {
                e->for_is_range = true;
                e->for_bind_by_val = true;
                e->for_elem_ty = iter_ty;
                bind_ty = iter_ty;
            } else if (e->cond->kind == MB_EXPR_METHOD_CALL && e->cond->rt_method == MB_RT_RANGE_REV) {
                e->for_is_rev_range = true;
                e->for_bind_by_val = true;
                e->for_elem_ty = iter_ty;
                bind_ty = iter_ty;
            } else if (iter_ty->kind == MB_TY_SLICE) {
                e->for_is_range = false;
                e->for_is_array = false;
                e->for_elem_ty = iter_ty->inner;
                if (pat->kind == MB_PAT_REF) {
                    e->for_bind_by_val = true;
                    bind_ty = iter_ty->inner;
                    pat = pat->inner;
                } else {
                    e->for_bind_by_val = false;
                    bind_ty = make_ref_ty(r, iter_ty->inner, iter_ty->is_mut, pat->span);
                }
            } else if (iter_ty->kind == MB_TY_ARRAY) {
                e->for_is_range = false;
                e->for_is_array = true;
                e->for_bind_by_val = true;
                e->resolved_array_len = iter_ty->array_len;
                e->for_elem_ty = iter_ty->inner;
                bind_ty = iter_ty->inner;
            } else if (iter_ty->kind == MB_TY_REF && iter_ty->inner != NULL &&
                       iter_ty->inner->kind == MB_TY_ARRAY) {
                e->for_is_range = false;
                e->for_is_array = true;
                e->resolved_array_len = iter_ty->inner->array_len;
                e->for_elem_ty = iter_ty->inner->inner;
                if (pat->kind == MB_PAT_REF) {
                    e->for_bind_by_val = true;
                    bind_ty = iter_ty->inner->inner;
                    pat = pat->inner;
                } else {
                    e->for_bind_by_val = false;
                    bind_ty = make_ref_ty(r, iter_ty->inner->inner, iter_ty->is_mut, pat->span);
                }
            } else if ((iter_ty->kind == MB_TY_NAMED && !iter_ty->is_enum_ty && iter_ty->resolved_sym_idx >= 0) ||
                       (iter_ty->kind == MB_TY_REF && iter_ty->inner != NULL &&
                        iter_ty->inner->kind == MB_TY_NAMED && !iter_ty->inner->is_enum_ty &&
                        iter_ty->inner->resolved_sym_idx >= 0)) {
                const MbType *it_base = (iter_ty->kind == MB_TY_REF) ? iter_ty->inner : iter_ty;
                const MbItem *st = get_struct(r, (size_t)it_base->resolved_sym_idx);
                if (((st->name.len > 6u && memcmp(st->name.ptr, "Iter__", 6u) == 0) ||
                     (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "RevIter__", 9u) == 0) ||
                     (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0)) && st->field_count >= 1u &&
                    st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    bool is_m = (st->name.len > 9u && memcmp(st->name.ptr, "IterMut__", 9u) == 0);
                    bool is_c = (st->name.len > 12u && memcmp(st->name.ptr, "CopiedIter__", 12u) == 0);
                    MbType *el = st->fields[0].ty->inner;
                    e->for_is_range = false;
                    e->for_is_array = false;
                    e->for_elem_ty = el;
                    if (is_c) {
                        e->for_bind_by_val = true;
                        bind_ty = el;
                    } else if (pat->kind == MB_PAT_REF) {
                        e->for_bind_by_val = true;
                        bind_ty = el;
                        pat = pat->inner;
                    } else {
                        e->for_bind_by_val = false;
                        bind_ty = make_ref_ty(r, el, is_m, pat->span);
                    }
                } else if (((st->name.len > 11u && memcmp(st->name.ptr, "Enumerate__", 11u) == 0) ||
                            (st->name.len > 14u && memcmp(st->name.ptr, "EnumerateMut__", 14u) == 0)) &&
                           st->field_count >= 1u &&
                           st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    bool is_m = (st->name.len > 14u && memcmp(st->name.ptr, "EnumerateMut__", 14u) == 0);
                    MbType *el = st->fields[0].ty->inner;
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, pat->span);
                    pair_els[1] = make_ref_ty(r, el, is_m, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_range = false;
                    e->for_is_array = false;
                    e->for_is_enumerate = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (((st->name.len > 13u && memcmp(st->name.ptr, "ChunksExact__", 13u) == 0) ||
                            (st->name.len > 16u && memcmp(st->name.ptr, "ChunksExactMut__", 16u) == 0) ||
                            (st->name.len > 8u && memcmp(st->name.ptr, "Chunks__", 8u) == 0)) &&
                           st->field_count >= 3u &&
                           st->fields[0].ty != NULL && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    bool is_m = (st->name.len > 16u && memcmp(st->name.ptr, "ChunksExactMut__", 16u) == 0);
                    MbType *el = st->fields[0].ty->inner;
                    e->for_is_chunks = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = make_slice_ty(r, el, is_m, pat->span);
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 12u && memcmp(st->name.ptr, "EnumChunks__", 12u) == 0 &&
                           st->field_count == 3u && st->fields[0].ty->kind == MB_TY_RAW_PTR) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, pat->span);
                    pair_els[1] = make_slice_ty(r, st->fields[0].ty->inner, false, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_enum_chunks = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 11u && memcmp(st->name.ptr, "ZipChunks__", 11u) == 0 &&
                           st->field_count == 6u) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_slice_ty(r, st->fields[0].ty->inner, false, pat->span);
                    pair_els[1] = make_slice_ty(r, st->fields[3].ty->inner, false, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_chunks = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 17u && memcmp(st->name.ptr, "ZipChunksMutImm__", 17u) == 0 &&
                           st->field_count == 5u) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_slice_ty(r, st->fields[2].ty->inner, true, pat->span);
                    pair_els[1] = make_ref_ty(r, st->fields[0].ty->inner, false, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_imm_chunks_mut = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 17u && memcmp(st->name.ptr, "ZipImmChunksMut__", 17u) == 0 &&
                           st->field_count == 5u) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_ref_ty(r, st->fields[0].ty->inner, false, pat->span);
                    pair_els[1] = make_slice_ty(r, st->fields[2].ty->inner, true, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_imm_chunks_mut = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 14u && memcmp(st->name.ptr, "ZipMutChunks__", 14u) == 0 &&
                           st->field_count == 5u) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_ref_ty(r, st->fields[0].ty->inner, true, pat->span);
                    pair_els[1] = make_slice_ty(r, st->fields[2].ty->inner, false, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_mut_chunks = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (st->name.len > 14u && memcmp(st->name.ptr, "ZipMutMutArr__", 14u) == 0 &&
                           st->field_count == 6u) {
                    MbType *inner_els[2];
                    MbType *inner_tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbType *outer_els[2];
                    MbStr itname;
                    MbStr otname;
                    int32_t itsi;
                    int32_t otsi;
                    inner_els[0] = make_ref_ty(r, st->fields[0].ty->inner, true, pat->span);
                    inner_els[1] = make_ref_ty(r, st->fields[2].ty->inner, true, pat->span);
                    itsi = ensure_tuple_struct(r, inner_els, 2u, pat->span, &itname);
                    if (itsi < 0) { pop_scope(r); return NULL; }
                    inner_tup->kind = MB_TY_TUPLE;
                    inner_tup->span = pat->span;
                    inner_tup->name = itname;
                    inner_tup->resolved_sym_idx = itsi;
                    inner_tup->closure_id = -1;
                    inner_tup->dyn_trait_idx = -1;
                    inner_tup->type_arg_count = 2u;
                    inner_tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    inner_tup->type_args[0] = inner_els[0];
                    inner_tup->type_args[1] = inner_els[1];
                    outer_els[0] = inner_tup;
                    outer_els[1] = st->fields[4].ty->inner;
                    otsi = ensure_tuple_struct(r, outer_els, 2u, pat->span, &otname);
                    if (otsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_mut_mut_arr = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = otname;
                    e->for_elem_ty->resolved_sym_idx = otsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = outer_els[0];
                    e->for_elem_ty->type_args[1] = outer_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (((st->name.len > 13u && memcmp(st->name.ptr, "EnumZipIter__", 13u) == 0) ||
                            (st->name.len > 16u && memcmp(st->name.ptr, "EnumZipIterMut__", 16u) == 0)) &&
                           st->field_count == 4u) {
                    bool is_ezm = (st->name.len > 16u && memcmp(st->name.ptr, "EnumZipIterMut__", 16u) == 0);
                    MbType *inner_els[2];
                    MbType *inner_tup = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    MbType *outer_els[2];
                    MbStr itname;
                    MbStr otname;
                    int32_t itsi;
                    int32_t otsi;
                    inner_els[0] = make_ref_ty(r, st->fields[0].ty->inner, false, pat->span);
                    inner_els[1] = make_ref_ty(r, st->fields[2].ty->inner, is_ezm, pat->span);
                    itsi = ensure_tuple_struct(r, inner_els, 2u, pat->span, &itname);
                    if (itsi < 0) { pop_scope(r); return NULL; }
                    inner_tup->kind = MB_TY_TUPLE;
                    inner_tup->span = pat->span;
                    inner_tup->name = itname;
                    inner_tup->resolved_sym_idx = itsi;
                    inner_tup->closure_id = -1;
                    inner_tup->dyn_trait_idx = -1;
                    inner_tup->type_arg_count = 2u;
                    inner_tup->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    inner_tup->type_args[0] = inner_els[0];
                    inner_tup->type_args[1] = inner_els[1];
                    outer_els[0] = make_prim_ty(r, MB_PRIM_USIZE, pat->span);
                    outer_els[1] = inner_tup;
                    otsi = ensure_tuple_struct(r, outer_els, 2u, pat->span, &otname);
                    if (otsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_mut_arr = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = otname;
                    e->for_elem_ty->resolved_sym_idx = otsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = outer_els[0];
                    e->for_elem_ty->type_args[1] = outer_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (((st->name.len > 11u && memcmp(st->name.ptr, "ZipMutArr__", 11u) == 0) ||
                            (st->name.len > 13u && memcmp(st->name.ptr, "ZipMutSlice__", 13u) == 0) ||
                            (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0) ||
                            (st->name.len > 9u && memcmp(st->name.ptr, "ZipIter__", 9u) == 0)) &&
                           st->field_count == 4u) {
                    bool is_sl = (st->name.len > 13u && memcmp(st->name.ptr, "ZipMutSlice__", 13u) == 0);
                    bool is_imm = (st->name.len > 9u && memcmp(st->name.ptr, "ZipIter__", 9u) == 0);
                    bool is_im_mut = (st->name.len > 12u && memcmp(st->name.ptr, "ZipIterMut__", 12u) == 0);
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_ref_ty(r, st->fields[0].ty->inner, !(is_imm || is_im_mut), pat->span);
                    pair_els[1] = (is_sl || is_imm || is_im_mut)
                                      ? make_ref_ty(r, st->fields[2].ty->inner, is_im_mut, pat->span)
                                      : st->fields[2].ty->inner;
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_zip_mut_arr = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (mb_str_eq_cstr(st->name, "MbCharIndices")) {
                    MbType *pair_els[2];
                    MbStr tname;
                    int32_t tsi;
                    pair_els[0] = make_prim_ty(r, MB_PRIM_USIZE, pat->span);
                    pair_els[1] = make_prim_ty(r, MB_PRIM_CHAR, pat->span);
                    tsi = ensure_tuple_struct(r, pair_els, 2u, pat->span, &tname);
                    if (tsi < 0) { pop_scope(r); return NULL; }
                    e->for_is_range = false;
                    e->for_is_array = false;
                    e->for_is_char_indices = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                    e->for_elem_ty->kind = MB_TY_TUPLE;
                    e->for_elem_ty->span = pat->span;
                    e->for_elem_ty->name = tname;
                    e->for_elem_ty->resolved_sym_idx = tsi;
                    e->for_elem_ty->closure_id = -1;
                    e->for_elem_ty->dyn_trait_idx = -1;
                    e->for_elem_ty->type_arg_count = 2u;
                    e->for_elem_ty->type_args = (MbType **)mb_arena_alloc_array(r->arena, 2u, sizeof(MbType *), 8u);
                    e->for_elem_ty->type_args[0] = pair_els[0];
                    e->for_elem_ty->type_args[1] = pair_els[1];
                    bind_ty = e->for_elem_ty;
                } else if (mb_str_eq_cstr(st->name, "MbChars") || mb_str_eq_cstr(st->name, "MbEscapeDebug")) {
                    e->for_is_range = false;
                    e->for_is_array = false;
                    e->for_is_chars = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = make_prim_ty(r, MB_PRIM_CHAR, pat->span);
                    bind_ty = e->for_elem_ty;
                } else if (mb_str_eq_cstr(st->name, "MbStrSplitIter")) {
                    e->for_is_range = false;
                    e->for_is_array = false;
                    e->for_is_str_split = true;
                    e->for_bind_by_val = true;
                    e->for_elem_ty = make_ref_ty(r, make_prim_ty(r, MB_PRIM_STR, pat->span), false, pat->span);
                    bind_ty = e->for_elem_ty;
                } else {
                    int32_t nfi = find_or_instantiate_method(r, iter_ty, mb_str_from_cstr("next"), NULL, 0u, e->cond->span);
                    if (nfi >= 0) {
                        const MbItem *nfn = get_fn(r, (size_t)nfi)->item;
                        if (nfn->ret_ty != NULL && nfn->ret_ty->kind == MB_TY_NAMED &&
                            nfn->ret_ty->is_enum_ty && nfn->ret_ty->resolved_sym_idx >= 0) {
                            const MbItem *oen = get_enum(r, (size_t)nfn->ret_ty->resolved_sym_idx);
                            int32_t svi = find_enum_variant(oen, mb_str_from_cstr("Some"));
                            if (svi >= 0 && oen->variants[svi].kind == MB_VAR_TUPLE && oen->variants[svi].tuple_count == 1u) {
                                e->resolved_fn_idx = nfi;
                                e->resolved_enum_idx = nfn->ret_ty->resolved_sym_idx;
                                e->resolved_variant_idx = svi;
                                e->for_is_range = false;
                                e->for_is_array = false;
                                e->for_bind_by_val = true;
                                e->for_elem_ty = oen->variants[svi].tuple_tys[0];
                                bind_ty = e->for_elem_ty;
                            }
                        }
                    }
                    if (bind_ty == NULL) {
                        pop_scope(r);
                        r_error(r, e->cond->span, "'for' requires a range (a..b / a..=b), slice, array, or Iter");
                        return NULL;
                    }
                }
            } else {
                pop_scope(r);
                r_error(r, e->cond->span, "'for' requires a range (a..b / a..=b), slice, or array");
                return NULL;
            }

            if (pat->kind == MB_PAT_IDENT) {
                pat->resolved_ident_ty = bind_ty;
                if (!push_local_cname(r, pat->name, bind_ty, pat->is_mut, false, &pat->resolved_c_name)) {
                    pop_scope(r);
                    r_error(r, pat->span, "out of memory");
                    return NULL;
                }
            } else if (pat->kind != MB_PAT_WILDCARD) {
                if (!bind_let_pattern(r, pat, bind_ty)) {
                    pop_scope(r);
                    return NULL;
                }
            }

            r->loop_depth += 1u;
            if (resolve_expr(r, e->then_branch, NULL) == NULL) {
                r->loop_depth -= 1u;
                pop_scope(r);
                return NULL;
            }
            r->loop_depth -= 1u;
            pop_scope(r);
            e->resolved_ty = make_prim_ty(r, MB_PRIM_UNIT, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_LOOP: {
            MbType *prev_bt = r->loop_break_ty;
            r->loop_break_ty = (expected != NULL && !mb_type_is_unit(expected)) ? expected : NULL;
            r->loop_depth += 1u;
            if (resolve_expr(r, e->then_branch, NULL) == NULL) {
                r->loop_depth -= 1u;
                r->loop_break_ty = prev_bt;
                return NULL;
            }
            r->loop_depth -= 1u;
            e->resolved_ty = (r->loop_break_ty != NULL) ? r->loop_break_ty : make_prim_ty(r, MB_PRIM_UNIT, e->span);
            r->loop_break_ty = prev_bt;
            return e->resolved_ty;
        }

        case MB_EXPR_MATCH:
            return resolve_match(r, e, expected);

        case MB_EXPR_BREAK:
            if (r->loop_depth == 0u) {
                r_error(r, e->span, "'break' outside of a loop or labeled block");
                return NULL;
            }
            if (e->lhs != NULL) {
                MbType *want = (e->label.len == 0u && r->loop_break_ty != NULL) ? r->loop_break_ty : expected;
                MbType *vt = resolve_expr(r, e->lhs, want);
                if (vt == NULL) {
                    return NULL;
                }
                if (e->label.len == 0u && r->loop_break_ty == NULL) {
                    r->loop_break_ty = vt;
                }
            }
            e->resolved_ty = make_prim_ty(r, MB_PRIM_NEVER, e->span);
            return e->resolved_ty;

        case MB_EXPR_CONTINUE:
            if (r->loop_depth == 0u) {
                r_error(r, e->span, "'continue' outside of a loop");
                return NULL;
            }
            e->resolved_ty = (expected != NULL) ? expected : make_prim_ty(r, MB_PRIM_NEVER, e->span);
            return e->resolved_ty;

        case MB_EXPR_RETURN: {
            MbType *fn_ret = (r->cur_fn != NULL) ? r->cur_fn->ret_ty : NULL;
            if (e->lhs != NULL) {
                if (fn_ret == NULL && e->lhs->kind == MB_EXPR_IDENT &&
                    mb_str_eq_cstr(e->lhs->name, "None") && r->deferred_ret_none_count < 16u) {
                    r->deferred_ret_nones[r->deferred_ret_none_count] = e->lhs;
                    r->deferred_ret_none_count += 1u;
                } else {
                    MbType *vt = resolve_expr(r, e->lhs, fn_ret);
                    if (vt == NULL) { return NULL; }
                    if (fn_ret != NULL && !mb_type_compat(fn_ret, vt)) {
                        r_error(r, e->span, "'return' value type does not match function return type");
                        return NULL;
                    }
                }
            } else if (fn_ret != NULL && !mb_type_is_unit(fn_ret)) {
                r_error(r, e->span, "bare 'return;' in function with non-unit return type");
                return NULL;
            }
            e->resolved_ty = (expected != NULL) ? expected : make_prim_ty(r, MB_PRIM_NEVER, e->span);
            return e->resolved_ty;
        }

        case MB_EXPR_PRINT:
            if (!resolve_print_expr(r, e)) { return NULL; }
            return e->resolved_ty;
    }

    return NULL;
}

static bool resolve_fn_body(MbResolver *r, size_t fn_idx) {
    MbFnRec *rec = get_fn(r, fn_idx);
    MbItem *fn = rec->item;
    MbType *body_ty;
    MbExpr *saved_deferred[16];
    size_t saved_deferred_count;
    size_t i;

    if (rec->body_resolved || fn->body == NULL) {
        rec->body_resolved = true;
        return true;
    }
    rec->body_resolved = true;

    saved_deferred_count = r->deferred_ret_none_count;
    for (i = 0u; i < saved_deferred_count && i < 16u; i += 1u) {
        saved_deferred[i] = r->deferred_ret_nones[i];
    }
    r->deferred_ret_none_count = 0u;

    r->cur_fn = fn;
    r->cur_mod_id = rec->mod_id;
    r->cur_self_ty = (rec->outer_self_ty != NULL) ? rec->outer_self_ty : rec->self_ty;
    r->locals.len = 0u;
    r->scope_depth = 1u;
    r->loop_depth = 0u;
    r->shadow_seq = 0u;

    if (fn->self_kind != MB_SELF_NONE && rec->self_ty != NULL) {
        MbType *self_ty = rec->self_ty;
        if (fn->self_kind == MB_SELF_REF) {
            self_ty = make_ref_ty(r, self_ty, false, fn->span);
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, false, false)) { goto restore_fail; }
        } else if (fn->self_kind == MB_SELF_REF_MUT) {
            self_ty = make_ref_ty(r, self_ty, true, fn->span);
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, false, false)) { goto restore_fail; }
        } else {
            if (!push_local(r, mb_str_from_cstr("self"), self_ty, true, false)) { goto restore_fail; }
        }
    }

    if (fn->is_closure_fn && fn->closure_id >= 0) {
        const MbClosureRec *cl = get_closure(r, (size_t)fn->closure_id);
        for (i = 0u; i < cl->cap_count; i += 1u) {
            MbStrBuf csb;
            MbLocal loc;
            bool by_mp = (cl->cap_by_mut_ptr != NULL && cl->cap_by_mut_ptr[i]);
            mb_strbuf_init(&csb);
            if (by_mp) {
                mb_strbuf_push_cstr(&csb, "(*self->");
                mb_strbuf_push_str(&csb, cl->cap_names[i]);
                mb_strbuf_push_char(&csb, ')');
            } else {
                mb_strbuf_push_cstr(&csb, "self->");
                mb_strbuf_push_str(&csb, cl->cap_names[i]);
            }
            loc.name = cl->cap_names[i];
            loc.c_name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
            mb_strbuf_free(&csb);
            loc.ty = cl->cap_tys[i];
            loc.uninit_let = NULL;
            loc.untyped_int_let = NULL;
            loc.untyped_int_src_idx = 0u;
            loc.untyped_int_ref_count = 0u;
            loc.is_mut = true;
            loc.is_using = false;
            loc.depth = r->scope_depth;
            if (!rvec_push(&r->locals, &loc)) { goto restore_fail; }
        }
    }

    for (i = 0u; i < fn->param_count; i += 1u) {
        if (!push_local(r, fn->params[i].name, fn->params[i].ty, fn->params[i].is_mut, false)) {
            goto restore_fail;
        }
    }

    for (i = 0u; i < fn->using_count; i += 1u) {
        if (!push_local(r, fn->usings[i].name, fn->usings[i].ty, false, true)) {
            goto restore_fail;
        }
    }

    body_ty = resolve_expr(r, fn->body, type_has_impl_trait(fn->ret_ty) ? NULL : fn->ret_ty);
    if (body_ty == NULL) {
        goto restore_fail;
    }

    /* Infer closure or `-> impl Trait` / `-> Option<impl Trait>` return type if omitted/opaque */
    if (fn->ret_ty == NULL || type_has_impl_trait(fn->ret_ty)) {
        fn->ret_ty = body_ty;
    } else if (!mb_type_is_unit(fn->ret_ty) && fn->body->tail != NULL) {
        if (!mb_type_compat(fn->ret_ty, body_ty)) {
            r_error_sym(r, fn->span, "body tail type does not match return type of function", fn->name);
            goto restore_fail;
        }
    }

    if (r->deferred_ret_none_count > 0u) {
        if (fn->ret_ty != NULL && fn->ret_ty->kind == MB_TY_NAMED &&
            fn->ret_ty->is_enum_ty && fn->ret_ty->resolved_sym_idx >= 0) {
            MbItem *en = get_enum(r, (size_t)fn->ret_ty->resolved_sym_idx);
            int32_t vi = find_enum_variant(en, mb_str_from_cstr("None"));
            if (vi >= 0 && en->variants[vi].kind == MB_VAR_UNIT) {
                for (i = 0u; i < r->deferred_ret_none_count; i += 1u) {
                    MbExpr *ne = r->deferred_ret_nones[i];
                    ne->kind = MB_EXPR_PATH;
                    ne->resolved_enum_idx = fn->ret_ty->resolved_sym_idx;
                    ne->resolved_variant_idx = vi;
                    ne->resolved_ty = fn->ret_ty;
                }
            } else {
                r_error(r, r->deferred_ret_nones[0]->span,
                        "cannot resolve deferred 'None' return against function return type");
                goto restore_fail;
            }
        } else {
            r_error(r, r->deferred_ret_nones[0]->span,
                    "cannot resolve deferred 'None' return: inferred return type is not Option");
            goto restore_fail;
        }
    }

    r->deferred_ret_none_count = saved_deferred_count;
    for (i = 0u; i < saved_deferred_count && i < 16u; i += 1u) {
        r->deferred_ret_nones[i] = saved_deferred[i];
    }
    return true;

restore_fail:
    r->deferred_ret_none_count = saved_deferred_count;
    for (i = 0u; i < saved_deferred_count && i < 16u; i += 1u) {
        r->deferred_ret_nones[i] = saved_deferred[i];
    }
    return false;
}

/* -------------------------------------------------------------------------
 * Pass 1: Module tree collection + prelude core types & traits
 * ------------------------------------------------------------------------- */

static bool add_prelude_generic_struct1(
    MbResolver *r,
    const char *sname,
    const char *f1,
    bool f1_is_raw_mut_ptr,
    const char *f2
) {
    MbItem *st;
    MbGenericParam *gp;
    MbFieldDecl *flds;
    MbType *tparam;
    MbSymItem si;
    size_t fc = (f2 != NULL) ? 2u : 1u;

    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(sname)) >= 0) {
        return true;
    }
    st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
    flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, fc, sizeof(MbFieldDecl), 8u);
    tparam = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);

    gp[0].name = mb_str_from_cstr("T");
    tparam->kind = MB_TY_TYPE_PARAM;
    tparam->name = mb_str_from_cstr("T");
    tparam->resolved_sym_idx = -1;
    tparam->closure_id = -1;
    tparam->dyn_trait_idx = -1;

    flds[0].name = mb_str_from_cstr(f1);
    if (f1_is_raw_mut_ptr) {
        MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        ptr_t->kind = MB_TY_RAW_PTR;
        ptr_t->is_mut = true;
        ptr_t->inner = tparam;
        ptr_t->resolved_sym_idx = -1;
        ptr_t->closure_id = -1;
        ptr_t->dyn_trait_idx = -1;
        flds[0].ty = ptr_t;
    } else {
        flds[0].ty = tparam;
    }
    if (f2 != NULL) {
        flds[1].name = mb_str_from_cstr(f2);
        flds[1].ty = tparam;
    }

    st->kind = MB_ITEM_STRUCT;
    st->name = mb_str_from_cstr(sname);
    st->generics = gp;
    st->generic_count = 1u;
    st->fields = flds;
    st->field_count = fc;

    si.item = st;
    si.mod_id = 0;
    si.local_name = st->name;
    si.c_name = st->name;
    return rvec_push(&r->struct_tmpls, &si);
}

static bool add_prelude_rt_struct(MbResolver *r, const char *cname) {
    MbItem *st;
    if (find_concrete_struct(r, mb_str_from_cstr(cname)) >= 0) {
        return true;
    }
    st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    st->kind = MB_ITEM_STRUCT;
    st->name = mb_str_from_cstr(cname);
    st->is_unit_struct = true; /* defined in mblaze_core.h; skip re-emitting struct body */
    return rvec_push(&r->structs, &st);
}

static bool add_prelude_trait(MbResolver *r, const char *tname) {
    MbItem *tr;
    MbSymItem si;
    if (find_trait_in(r, 0, mb_str_from_cstr(tname)) >= 0) {
        return true;
    }
    tr = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
    tr->kind = MB_ITEM_TRAIT;
    tr->name = mb_str_from_cstr(tname);
    si.item = tr;
    si.mod_id = 0;
    si.local_name = tr->name;
    si.c_name = tr->name;
    return rvec_push(&r->traits, &si);
}

static bool register_prelude_enums(MbResolver *r) {
    static const char *const k_builtin_traits[] = {
        "Copy", "Clone", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash",
        "Default", "Debug", "Display", "Send", "Sync", "Sized",
        "Error", "Borrow", "BorrowMut", "ToOwned", "Allocator",
        "Fn", "FnMut", "FnOnce", "Iterator", "IntoIterator",
        "ExactSizeIterator", "DoubleEndedIterator", "FusedIterator",
        "From", "Into", "TryFrom", "TryInto", "Deref", "DerefMut",
        "AsRef", "AsMut", "Index", "IndexMut", "Drop", "Extend",
        "FromIterator", "FromStr", "Hasher", "BuildHasher", "Write", "DropWith",
        "Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not",
        "BitAnd", "BitOr", "BitXor", "Shl", "Shr",
        "AddAssign", "SubAssign", "MulAssign", "DivAssign", "RemAssign",
        "BitAndAssign", "BitOrAssign", "BitXorAssign", "ShlAssign", "ShrAssign",
        "Binary", "LowerHex", "UpperHex", "Octal", "Pointer", "LowerExp", "UpperExp",
        "AllocatorClone", "StaticAllocator", "Unpin", "ToString",
        "CoerceUnsized", "DispatchFromDyn", "Unsize", "Try", "FromResidual",
        "TrustedLen", "Step", "Termination", "RangeBounds", "SliceIndex", "Pattern", "PinSafePointer", "GlobalAlloc",
        "Swizzle", "Sum", "Product", "UnwindSafe", "RefUnwindSafe", "AsFd", "AsRawFd", "IntoRawFd", "FromRawFd", "Any"
    };
    static const char *const k_rt_structs[] = {
        "MbLayout", "MbDuration", "MbOrdering", "MbFmtFormatter", "MbChars", "MbEscapeDebug", "MbCharIndices", "MbLines", "MbStrSplitIter",
        "MbLocation", "MbGlobal", "MbInfallible", "MbFmtError", "MbFmtArguments", "MbRangeFull", "MbTryFromIntError",
        "MbTypeId", "MbCStr", "MbSimdMask", "MbUtf8Error", "MbString", "MbUtf8Chunks",
        "MbAtomicU8", "MbAtomicU16", "MbAtomicU32", "MbAtomicU64", "MbAtomicI32", "MbAtomicI64",
        "MbAtomicUsize", "MbAtomicIsize", "MbAtomicBool", "MbAtomicPtr", "AllocError"
    };
    size_t i;
    MbSpan sp;
    memset(&sp, 0, sizeof(sp));

    /* Register all 69 canonical core::/alloc:: traits from wired core_prelude.c */
    for (i = 0u; i < mb_core_trait_count(); i += 1u) {
        const MbCoreTraitInfo *cti = mb_core_trait_at(i);
        if (cti != NULL && cti->name != NULL) {
            if (!add_prelude_trait(r, cti->name)) { return false; }
        }
    }
    for (i = 0u; i < sizeof(k_builtin_traits) / sizeof(k_builtin_traits[0]); i += 1u) {
        if (!add_prelude_trait(r, k_builtin_traits[i])) { return false; }
    }
    for (i = 0u; i < sizeof(k_rt_structs) / sizeof(k_rt_structs[0]); i += 1u) {
        if (!add_prelude_rt_struct(r, k_rt_structs[i])) { return false; }
    }
    /* Generic core structs */
    if (!add_prelude_generic_struct1(r, "Range", "start", false, "end")) { return false; }
    if (!add_prelude_generic_struct1(r, "RangeInclusive", "start", false, "end")) { return false; }
    if (!add_prelude_generic_struct1(r, "RangeFrom", "start", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "RangeTo", "end", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "RangeToInclusive", "end", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "Cell", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "RefCell", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "UnsafeCell", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "MaybeUninit", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "ManuallyDrop", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "NonNull", "ptr", true, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "Pin", "pointer", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "Box", "ptr", true, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "Arc", "ptr", true, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "Rc", "ptr", true, NULL)) { return false; }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("OnceLock")) < 0) {
        MbItem *ol = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbFieldDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = gp[0].name;
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("value");
        flds[0].ty = tp;
        flds[1].name = mb_str_from_cstr("init");
        flds[1].ty = make_prim_ty(r, MB_PRIM_BOOL, sp);
        ol->kind = MB_ITEM_STRUCT;
        ol->name = mb_str_from_cstr("OnceLock");
        ol->generics = gp;
        ol->generic_count = 1u;
        ol->fields = flds;
        ol->field_count = 2u;
        si.item = ol;
        si.mod_id = 0;
        si.local_name = ol->name;
        si.c_name = ol->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    if (!add_prelude_generic_struct1(r, "Mutex", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "RwLock", "value", false, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "DynMetadata", "ptr", true, NULL)) { return false; }
    if (!add_prelude_generic_struct1(r, "BuildHasherDefault", "ptr", true, NULL)) { return false; }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("Vec")) < 0) {
        MbItem *st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbFieldDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *def_a = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        gp[1].name = mb_str_from_cstr("A");
        def_a->kind = MB_TY_NAMED;
        def_a->name = mb_str_from_cstr("MbGlobal");
        def_a->resolved_sym_idx = -1;
        def_a->closure_id = -1;
        def_a->dyn_trait_idx = -1;
        gp[1].default_ty = def_a;
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = gp[0].name;
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("ptr");
        flds[0].ty = make_raw_ptr_ty(r, tp, true, sp);
        flds[1].name = mb_str_from_cstr("len");
        flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[2].name = mb_str_from_cstr("cap");
        flds[2].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        st->kind = MB_ITEM_STRUCT;
        st->name = mb_str_from_cstr("Vec");
        st->generics = gp;
        st->generic_count = 2u;
        st->fields = flds;
        st->field_count = 3u;
        si.item = st;
        si.mod_id = 0;
        si.local_name = st->name;
        si.c_name = st->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    if (!add_prelude_generic_struct1(r, "NonZero", "value", false, NULL)) { return false; }
    /* Concrete NonZero* transparent 1-field structs */
    {
        static const struct { const char *name; MbPrimKind pk; } k_nz[] = {
            { "NonZeroU8", MB_PRIM_U8 }, { "NonZeroU16", MB_PRIM_U16 },
            { "NonZeroU32", MB_PRIM_U32 }, { "NonZeroU64", MB_PRIM_U64 },
            { "NonZeroU128", MB_PRIM_U128 }, { "NonZeroUsize", MB_PRIM_USIZE },
            { "NonZeroI8", MB_PRIM_I8 }, { "NonZeroI16", MB_PRIM_I16 },
            { "NonZeroI32", MB_PRIM_I32 }, { "NonZeroI64", MB_PRIM_I64 },
            { "NonZeroI128", MB_PRIM_I128 }, { "NonZeroIsize", MB_PRIM_ISIZE }
        };
        for (i = 0u; i < sizeof(k_nz) / sizeof(k_nz[0]); i += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_nz[i].name)) < 0) {
                MbItem *st = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbFieldDecl *fld = (MbFieldDecl *)mb_arena_alloc(r->arena, sizeof(MbFieldDecl), 8u);
                MbSymItem si;
                fld->name = mb_str_from_cstr("value");
                fld->ty = make_prim_ty(r, k_nz[i].pk, sp);
                st->kind = MB_ITEM_STRUCT;
                st->name = mb_str_from_cstr(k_nz[i].name);
                st->fields = fld;
                st->field_count = 1u;
                si.item = st;
                si.mod_id = 0;
                si.local_name = st->name;
                si.c_name = st->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("DropGuard")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbFieldDecl), 8u);
        MbType *tp0 = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *tp1 = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        gp[1].name = mb_str_from_cstr("F");
        tp0->kind = MB_TY_TYPE_PARAM; tp0->name = gp[0].name; tp0->resolved_sym_idx = -1; tp0->closure_id = -1; tp0->dyn_trait_idx = -1;
        tp1->kind = MB_TY_TYPE_PARAM; tp1->name = gp[1].name; tp1->resolved_sym_idx = -1; tp1->closure_id = -1; tp1->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("value"); flds[0].ty = tp0;
        flds[1].name = mb_str_from_cstr("f"); flds[1].ty = tp1;
        it->kind = MB_ITEM_STRUCT;
        it->name = mb_str_from_cstr("DropGuard");
        it->generics = gp;
        it->generic_count = 2u;
        it->fields = flds;
        it->field_count = 2u;
        memset(&si, 0, sizeof(si));
        si.item = it;
        si.local_name = it->name;
        si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    {
        static const char *const k_adapters[] = { "MapIter", "FilterAdapter" };
        size_t ai_k;
        for (ai_k = 0u; ai_k < 2u; ai_k += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_adapters[ai_k])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbFieldDecl), 8u);
                MbType *tp0 = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *tp1 = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("I");
                gp[1].name = mb_str_from_cstr("F");
                tp0->kind = MB_TY_TYPE_PARAM; tp0->name = gp[0].name; tp0->resolved_sym_idx = -1; tp0->closure_id = -1; tp0->dyn_trait_idx = -1;
                tp1->kind = MB_TY_TYPE_PARAM; tp1->name = gp[1].name; tp1->resolved_sym_idx = -1; tp1->closure_id = -1; tp1->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("iter"); flds[0].ty = tp0;
                flds[1].name = mb_str_from_cstr("func"); flds[1].ty = tp1;
                it->kind = MB_ITEM_STRUCT;
                it->name = mb_str_from_cstr(k_adapters[ai_k]);
                it->generics = gp;
                it->generic_count = 2u;
                it->fields = flds;
                it->field_count = 2u;
                memset(&si, 0, sizeof(si));
                si.item = it;
                si.local_name = it->name;
                si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("Iter")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbFieldDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = mb_str_from_cstr("T");
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        ptr_t->kind = MB_TY_RAW_PTR;
        ptr_t->is_mut = true;
        ptr_t->inner = tp;
        ptr_t->resolved_sym_idx = -1;
        ptr_t->closure_id = -1;
        ptr_t->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("ptr");
        flds[0].ty = ptr_t;
        flds[1].name = mb_str_from_cstr("len");
        flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        it->kind = MB_ITEM_STRUCT;
        it->name = mb_str_from_cstr("Iter");
        it->generics = gp;
        it->generic_count = 1u;
        it->fields = flds;
        it->field_count = 2u;
        si.item = it;
        si.mod_id = 0;
        si.local_name = it->name;
        si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("Enumerate")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbFieldDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = mb_str_from_cstr("T");
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        ptr_t->kind = MB_TY_RAW_PTR;
        ptr_t->is_mut = true;
        ptr_t->inner = tp;
        ptr_t->resolved_sym_idx = -1;
        ptr_t->closure_id = -1;
        ptr_t->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("ptr");
        flds[0].ty = ptr_t;
        flds[1].name = mb_str_from_cstr("len");
        flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[2].name = mb_str_from_cstr("base");
        flds[2].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        it->kind = MB_ITEM_STRUCT;
        it->name = mb_str_from_cstr("Enumerate");
        it->generics = gp;
        it->generic_count = 1u;
        it->fields = flds;
        it->field_count = 3u;
        si.item = it;
        si.mod_id = 0;
        si.local_name = it->name;
        si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    if (!add_prelude_generic_struct1(r, "MbThreadLocal", "value", false, NULL)) { return false; }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("Windows")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbFieldDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = mb_str_from_cstr("T");
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        ptr_t->kind = MB_TY_RAW_PTR;
        ptr_t->is_mut = true;
        ptr_t->inner = tp;
        ptr_t->resolved_sym_idx = -1;
        ptr_t->closure_id = -1;
        ptr_t->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("ptr");
        flds[0].ty = ptr_t;
        flds[1].name = mb_str_from_cstr("len");
        flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[2].name = mb_str_from_cstr("width");
        flds[2].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        it->kind = MB_ITEM_STRUCT;
        it->name = mb_str_from_cstr("Windows");
        it->generics = gp;
        it->generic_count = 1u;
        it->fields = flds;
        it->field_count = 3u;
        si.item = it;
        si.mod_id = 0;
        si.local_name = it->name;
        si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    {
        static const char *const k_ptr_len_iters[] = { "IterMut", "EnumerateMut", "RevIter", "CopiedIter" };
        size_t pi;
        for (pi = 0u; pi < 4u; pi += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_ptr_len_iters[pi])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbFieldDecl), 8u);
                MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("T");
                tp->kind = MB_TY_TYPE_PARAM;
                tp->name = mb_str_from_cstr("T");
                tp->resolved_sym_idx = -1;
                tp->closure_id = -1;
                tp->dyn_trait_idx = -1;
                ptr_t->kind = MB_TY_RAW_PTR;
                ptr_t->is_mut = true;
                ptr_t->inner = tp;
                ptr_t->resolved_sym_idx = -1;
                ptr_t->closure_id = -1;
                ptr_t->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("ptr");
                flds[0].ty = ptr_t;
                flds[1].name = mb_str_from_cstr("len");
                flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                it->kind = MB_ITEM_STRUCT;
                it->name = mb_str_from_cstr(k_ptr_len_iters[pi]);
                it->generics = gp;
                it->generic_count = 1u;
                it->fields = flds;
                it->field_count = 2u;
                si.item = it;
                si.mod_id = 0;
                si.local_name = it->name;
                si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    {
        static const char *const k_chunk_iters[] = { "ChunksExact", "ChunksExactMut", "Chunks", "EnumChunks" };
        size_t ci_k;
        for (ci_k = 0u; ci_k < 4u; ci_k += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_chunk_iters[ci_k])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbFieldDecl), 8u);
                MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("T");
                tp->kind = MB_TY_TYPE_PARAM;
                tp->name = mb_str_from_cstr("T");
                tp->resolved_sym_idx = -1;
                tp->closure_id = -1;
                tp->dyn_trait_idx = -1;
                ptr_t->kind = MB_TY_RAW_PTR;
                ptr_t->is_mut = true;
                ptr_t->inner = tp;
                ptr_t->resolved_sym_idx = -1;
                ptr_t->closure_id = -1;
                ptr_t->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("ptr");
                flds[0].ty = ptr_t;
                flds[1].name = mb_str_from_cstr("len");
                flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[2].name = mb_str_from_cstr("chunk_size");
                flds[2].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                it->kind = MB_ITEM_STRUCT;
                it->name = mb_str_from_cstr(k_chunk_iters[ci_k]);
                it->generics = gp;
                it->generic_count = 1u;
                it->fields = flds;
                it->field_count = 3u;
                si.item = it;
                si.mod_id = 0;
                si.local_name = it->name;
                si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    {
        static const char *const k_pred_iters[] = { "FilterIter", "EnumFilterIter", "TakeWhileIter", "RevTakeWhileIter", "SliceSplit" };
        size_t pk_i;
        for (pk_i = 0u; pk_i < 5u; pk_i += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_pred_iters[pk_i])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbFieldDecl), 8u);
                MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *fp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *ptr_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("T");
                gp[1].name = mb_str_from_cstr("F");
                tp->kind = MB_TY_TYPE_PARAM; tp->name = mb_str_from_cstr("T");
                tp->resolved_sym_idx = -1; tp->closure_id = -1; tp->dyn_trait_idx = -1;
                fp->kind = MB_TY_TYPE_PARAM; fp->name = mb_str_from_cstr("F");
                fp->resolved_sym_idx = -1; fp->closure_id = -1; fp->dyn_trait_idx = -1;
                ptr_t->kind = MB_TY_RAW_PTR; ptr_t->is_mut = true; ptr_t->inner = tp;
                ptr_t->resolved_sym_idx = -1; ptr_t->closure_id = -1; ptr_t->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("ptr"); flds[0].ty = ptr_t;
                flds[1].name = mb_str_from_cstr("len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[2].name = mb_str_from_cstr("pred"); flds[2].ty = fp;
                it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr(k_pred_iters[pk_i]);
                it->generics = gp; it->generic_count = 2u; it->fields = flds; it->field_count = 3u;
                si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    {
        static const char *const k_zip_iters[] = { "ZipIter", "RevZipIter", "ZipMutArr", "ZipMutSlice", "ZipMutMut", "EnumZipIter", "ZipIterMut", "EnumZipIterMut" };
        size_t zi;
        for (zi = 0u; zi < 8u; zi += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_zip_iters[zi])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 4u, sizeof(MbFieldDecl), 8u);
                MbType *ap = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *aptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("A"); gp[1].name = mb_str_from_cstr("B");
                ap->kind = MB_TY_TYPE_PARAM; ap->name = mb_str_from_cstr("A");
                ap->resolved_sym_idx = -1; ap->closure_id = -1; ap->dyn_trait_idx = -1;
                bp->kind = MB_TY_TYPE_PARAM; bp->name = mb_str_from_cstr("B");
                bp->resolved_sym_idx = -1; bp->closure_id = -1; bp->dyn_trait_idx = -1;
                aptr->kind = MB_TY_RAW_PTR; aptr->is_mut = true; aptr->inner = ap;
                aptr->resolved_sym_idx = -1; aptr->closure_id = -1; aptr->dyn_trait_idx = -1;
                bptr->kind = MB_TY_RAW_PTR; bptr->is_mut = true; bptr->inner = bp;
                bptr->resolved_sym_idx = -1; bptr->closure_id = -1; bptr->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("a_ptr"); flds[0].ty = aptr;
                flds[1].name = mb_str_from_cstr("a_len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[2].name = mb_str_from_cstr("b_ptr"); flds[2].ty = bptr;
                flds[3].name = mb_str_from_cstr("b_len"); flds[3].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr(k_zip_iters[zi]);
                it->generics = gp; it->generic_count = 2u; it->fields = flds; it->field_count = 4u;
                si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    {
        static const char *const k_ztw_iters[] = { "ZipTakeWhileIter", "RevZipTakeWhileIter" };
        size_t zi;
        for (zi = 0u; zi < 2u; zi += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_ztw_iters[zi])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 5u, sizeof(MbFieldDecl), 8u);
                MbType *ap = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *fp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *aptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("A"); gp[1].name = mb_str_from_cstr("B"); gp[2].name = mb_str_from_cstr("F");
                ap->kind = MB_TY_TYPE_PARAM; ap->name = mb_str_from_cstr("A");
                ap->resolved_sym_idx = -1; ap->closure_id = -1; ap->dyn_trait_idx = -1;
                bp->kind = MB_TY_TYPE_PARAM; bp->name = mb_str_from_cstr("B");
                bp->resolved_sym_idx = -1; bp->closure_id = -1; bp->dyn_trait_idx = -1;
                fp->kind = MB_TY_TYPE_PARAM; fp->name = mb_str_from_cstr("F");
                fp->resolved_sym_idx = -1; fp->closure_id = -1; fp->dyn_trait_idx = -1;
                aptr->kind = MB_TY_RAW_PTR; aptr->is_mut = true; aptr->inner = ap;
                aptr->resolved_sym_idx = -1; aptr->closure_id = -1; aptr->dyn_trait_idx = -1;
                bptr->kind = MB_TY_RAW_PTR; bptr->is_mut = true; bptr->inner = bp;
                bptr->resolved_sym_idx = -1; bptr->closure_id = -1; bptr->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("a_ptr"); flds[0].ty = aptr;
                flds[1].name = mb_str_from_cstr("a_len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[2].name = mb_str_from_cstr("b_ptr"); flds[2].ty = bptr;
                flds[3].name = mb_str_from_cstr("b_len"); flds[3].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[4].name = mb_str_from_cstr("pred"); flds[4].ty = fp;
                it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr(k_ztw_iters[zi]);
                it->generics = gp; it->generic_count = 3u; it->fields = flds; it->field_count = 5u;
                si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipChunks")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 6u, sizeof(MbFieldDecl), 8u);
        MbType *ap = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *bp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *aptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *bptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("A"); gp[1].name = mb_str_from_cstr("B");
        ap->kind = MB_TY_TYPE_PARAM; ap->name = mb_str_from_cstr("A");
        ap->resolved_sym_idx = -1; ap->closure_id = -1; ap->dyn_trait_idx = -1;
        bp->kind = MB_TY_TYPE_PARAM; bp->name = mb_str_from_cstr("B");
        bp->resolved_sym_idx = -1; bp->closure_id = -1; bp->dyn_trait_idx = -1;
        aptr->kind = MB_TY_RAW_PTR; aptr->is_mut = true; aptr->inner = ap;
        aptr->resolved_sym_idx = -1; aptr->closure_id = -1; aptr->dyn_trait_idx = -1;
        bptr->kind = MB_TY_RAW_PTR; bptr->is_mut = true; bptr->inner = bp;
        bptr->resolved_sym_idx = -1; bptr->closure_id = -1; bptr->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("a_ptr"); flds[0].ty = aptr;
        flds[1].name = mb_str_from_cstr("a_len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[2].name = mb_str_from_cstr("a_cs"); flds[2].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[3].name = mb_str_from_cstr("b_ptr"); flds[3].ty = bptr;
        flds[4].name = mb_str_from_cstr("b_len"); flds[4].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[5].name = mb_str_from_cstr("b_cs"); flds[5].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr("ZipChunks");
        it->generics = gp; it->generic_count = 2u; it->fields = flds; it->field_count = 6u;
        si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    {
        static const char *const k_zmc_names[] = { "ZipMutChunks", "ZipImmChunksMut", "ZipChunksMutImm" };
        size_t zmi;
        for (zmi = 0u; zmi < 3u; zmi += 1u) {
            if (find_struct_tmpl_in(r, 0, mb_str_from_cstr(k_zmc_names[zmi])) < 0) {
                MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
                MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 5u, sizeof(MbFieldDecl), 8u);
                MbType *ap = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *aptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbType *bptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
                MbSymItem si;
                gp[0].name = mb_str_from_cstr("A"); gp[1].name = mb_str_from_cstr("B");
                ap->kind = MB_TY_TYPE_PARAM; ap->name = mb_str_from_cstr("A");
                ap->resolved_sym_idx = -1; ap->closure_id = -1; ap->dyn_trait_idx = -1;
                bp->kind = MB_TY_TYPE_PARAM; bp->name = mb_str_from_cstr("B");
                bp->resolved_sym_idx = -1; bp->closure_id = -1; bp->dyn_trait_idx = -1;
                aptr->kind = MB_TY_RAW_PTR; aptr->is_mut = true; aptr->inner = ap;
                aptr->resolved_sym_idx = -1; aptr->closure_id = -1; aptr->dyn_trait_idx = -1;
                bptr->kind = MB_TY_RAW_PTR; bptr->is_mut = true; bptr->inner = bp;
                bptr->resolved_sym_idx = -1; bptr->closure_id = -1; bptr->dyn_trait_idx = -1;
                flds[0].name = mb_str_from_cstr("a_ptr"); flds[0].ty = aptr;
                flds[1].name = mb_str_from_cstr("a_len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[2].name = mb_str_from_cstr("b_ptr"); flds[2].ty = bptr;
                flds[3].name = mb_str_from_cstr("b_len"); flds[3].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                flds[4].name = mb_str_from_cstr("b_cs"); flds[4].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
                it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr(k_zmc_names[zmi]);
                it->generics = gp; it->generic_count = 2u; it->fields = flds; it->field_count = 5u;
                si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
                if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
            }
        }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("ZipMutMutArr")) < 0) {
        MbItem *it = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbGenericParam), 8u);
        MbFieldDecl *flds = (MbFieldDecl *)mb_arena_alloc_array(r->arena, 6u, sizeof(MbFieldDecl), 8u);
        MbType *ap = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *bp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *cp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *aptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *bptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *cptr = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("A"); gp[1].name = mb_str_from_cstr("B"); gp[2].name = mb_str_from_cstr("C");
        ap->kind = MB_TY_TYPE_PARAM; ap->name = mb_str_from_cstr("A"); ap->resolved_sym_idx = -1; ap->closure_id = -1; ap->dyn_trait_idx = -1;
        bp->kind = MB_TY_TYPE_PARAM; bp->name = mb_str_from_cstr("B"); bp->resolved_sym_idx = -1; bp->closure_id = -1; bp->dyn_trait_idx = -1;
        cp->kind = MB_TY_TYPE_PARAM; cp->name = mb_str_from_cstr("C"); cp->resolved_sym_idx = -1; cp->closure_id = -1; cp->dyn_trait_idx = -1;
        aptr->kind = MB_TY_RAW_PTR; aptr->is_mut = true; aptr->inner = ap; aptr->resolved_sym_idx = -1; aptr->closure_id = -1; aptr->dyn_trait_idx = -1;
        bptr->kind = MB_TY_RAW_PTR; bptr->is_mut = true; bptr->inner = bp; bptr->resolved_sym_idx = -1; bptr->closure_id = -1; bptr->dyn_trait_idx = -1;
        cptr->kind = MB_TY_RAW_PTR; cptr->is_mut = true; cptr->inner = cp; cptr->resolved_sym_idx = -1; cptr->closure_id = -1; cptr->dyn_trait_idx = -1;
        flds[0].name = mb_str_from_cstr("a_ptr"); flds[0].ty = aptr;
        flds[1].name = mb_str_from_cstr("a_len"); flds[1].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[2].name = mb_str_from_cstr("b_ptr"); flds[2].ty = bptr;
        flds[3].name = mb_str_from_cstr("b_len"); flds[3].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        flds[4].name = mb_str_from_cstr("c_ptr"); flds[4].ty = cptr;
        flds[5].name = mb_str_from_cstr("c_len"); flds[5].ty = make_prim_ty(r, MB_PRIM_USIZE, sp);
        it->kind = MB_ITEM_STRUCT; it->name = mb_str_from_cstr("ZipMutMutArr");
        it->generics = gp; it->generic_count = 3u; it->fields = flds; it->field_count = 6u;
        si.item = it; si.mod_id = 0; si.local_name = it->name; si.c_name = it->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }
    if (find_struct_tmpl_in(r, 0, mb_str_from_cstr("PhantomData")) < 0) {
        MbItem *pd = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        pd->kind = MB_ITEM_STRUCT;
        pd->name = mb_str_from_cstr("PhantomData");
        pd->generics = gp;
        pd->generic_count = 1u;
        pd->is_unit_struct = true;
        si.item = pd;
        si.mod_id = 0;
        si.local_name = pd->name;
        si.c_name = pd->name;
        if (!rvec_push(&r->struct_tmpls, &si)) { return false; }
    }

    if (find_enum_tmpl_in(r, 0, mb_str_from_cstr("Bound")) < 0) {
        MbItem *bd = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbVariantDecl *vars = (MbVariantDecl *)mb_arena_alloc_array(r->arena, 3u, sizeof(MbVariantDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType **inc_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbType **exc_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("T");
        tp->kind = MB_TY_TYPE_PARAM; tp->name = mb_str_from_cstr("T");
        tp->resolved_sym_idx = -1; tp->closure_id = -1; tp->dyn_trait_idx = -1;
        inc_tys[0] = tp; exc_tys[0] = tp;
        vars[0].name = mb_str_from_cstr("Included"); vars[0].kind = MB_VAR_TUPLE;
        vars[0].tuple_tys = inc_tys; vars[0].tuple_count = 1u;
        vars[1].name = mb_str_from_cstr("Excluded"); vars[1].kind = MB_VAR_TUPLE;
        vars[1].tuple_tys = exc_tys; vars[1].tuple_count = 1u;
        vars[2].name = mb_str_from_cstr("Unbounded"); vars[2].kind = MB_VAR_UNIT;
        bd->kind = MB_ITEM_ENUM; bd->name = mb_str_from_cstr("Bound");
        bd->generics = gp; bd->generic_count = 1u;
        bd->variants = vars; bd->variant_count = 3u;
        si.item = bd; si.mod_id = 0; si.local_name = bd->name; si.c_name = bd->name;
        if (!rvec_push(&r->enum_tmpls, &si)) { return false; }
    }

    if (find_enum_tmpl_in(r, 0, mb_str_from_cstr("ControlFlow")) < 0) {
        MbItem *cf = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
        MbVariantDecl *vars = (MbVariantDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbVariantDecl), 8u);
        MbType *tp_b = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *tp_c = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType **c_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbType **b_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("B"); gp[1].name = mb_str_from_cstr("C");
        tp_b->kind = MB_TY_TYPE_PARAM; tp_b->name = mb_str_from_cstr("B");
        tp_b->resolved_sym_idx = -1; tp_b->closure_id = -1; tp_b->dyn_trait_idx = -1;
        tp_c->kind = MB_TY_TYPE_PARAM; tp_c->name = mb_str_from_cstr("C");
        tp_c->resolved_sym_idx = -1; tp_c->closure_id = -1; tp_c->dyn_trait_idx = -1;
        c_tys[0] = tp_c; b_tys[0] = tp_b;
        vars[0].name = mb_str_from_cstr("Continue"); vars[0].kind = MB_VAR_TUPLE;
        vars[0].tuple_tys = c_tys; vars[0].tuple_count = 1u;
        vars[1].name = mb_str_from_cstr("Break"); vars[1].kind = MB_VAR_TUPLE;
        vars[1].tuple_tys = b_tys; vars[1].tuple_count = 1u;
        cf->kind = MB_ITEM_ENUM; cf->name = mb_str_from_cstr("ControlFlow");
        cf->generics = gp; cf->generic_count = 2u;
        cf->variants = vars; cf->variant_count = 2u;
        si.item = cf; si.mod_id = 0; si.local_name = cf->name; si.c_name = cf->name;
        if (!rvec_push(&r->enum_tmpls, &si)) { return false; }
    }

    if (find_enum_tmpl_in(r, 0, mb_str_from_cstr("Cow")) < 0) {
        MbItem *cow = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbVariantDecl *vars = (MbVariantDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbVariantDecl), 8u);
        MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType **bor_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbType **own_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbSymItem si;
        gp[0].name = mb_str_from_cstr("B");
        tp->kind = MB_TY_TYPE_PARAM;
        tp->name = gp[0].name;
        tp->resolved_sym_idx = -1;
        tp->closure_id = -1;
        tp->dyn_trait_idx = -1;
        bor_tys[0] = make_ref_ty(r, tp, false, sp);
        own_tys[0] = tp;
        vars[0].name = mb_str_from_cstr("Borrowed");
        vars[0].kind = MB_VAR_TUPLE;
        vars[0].tuple_tys = bor_tys;
        vars[0].tuple_count = 1u;
        vars[1].name = mb_str_from_cstr("Owned");
        vars[1].kind = MB_VAR_TUPLE;
        vars[1].tuple_tys = own_tys;
        vars[1].tuple_count = 1u;
        cow->kind = MB_ITEM_ENUM;
        cow->name = mb_str_from_cstr("Cow");
        cow->generics = gp;
        cow->generic_count = 1u;
        cow->variants = vars;
        cow->variant_count = 2u;
        si.item = cow;
        si.mod_id = 0;
        si.local_name = cow->name;
        si.c_name = cow->name;
        if (!rvec_push(&r->enum_tmpls, &si)) { return false; }
    }

    if (find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")) < 0) {
        MbItem *opt = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 1u, sizeof(MbGenericParam), 8u);
        MbVariantDecl *vars = (MbVariantDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbVariantDecl), 8u);
        MbType *tparam = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType **some_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbSymItem si;

        gp[0].name = mb_str_from_cstr("T");
        tparam->kind = MB_TY_TYPE_PARAM;
        tparam->name = mb_str_from_cstr("T");
        tparam->resolved_sym_idx = -1;
        tparam->closure_id = -1;
        some_tys[0] = tparam;

        vars[0].name = mb_str_from_cstr("None");
        vars[0].kind = MB_VAR_UNIT;
        vars[1].name = mb_str_from_cstr("Some");
        vars[1].kind = MB_VAR_TUPLE;
        vars[1].tuple_tys = some_tys;
        vars[1].tuple_count = 1u;

        opt->kind = MB_ITEM_ENUM;
        opt->name = mb_str_from_cstr("Option");
        opt->generics = gp;
        opt->generic_count = 1u;
        opt->variants = vars;
        opt->variant_count = 2u;
        opt->is_option_enum = true;

        si.item = opt;
        si.mod_id = 0;
        si.local_name = opt->name;
        si.c_name = opt->name;
        if (!rvec_push(&r->enum_tmpls, &si)) { return false; }
    } else {
        get_enum_tmpl(r, (size_t)find_enum_tmpl_in(r, 0, mb_str_from_cstr("Option")))->item->is_option_enum = true;
    }

    if (find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")) < 0) {
        MbItem *res = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
        MbGenericParam *gp = (MbGenericParam *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbGenericParam), 8u);
        MbVariantDecl *vars = (MbVariantDecl *)mb_arena_alloc_array(r->arena, 2u, sizeof(MbVariantDecl), 8u);
        MbType *tp_t = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType *tp_e = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
        MbType **ok_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbType **err_tys = (MbType **)mb_arena_alloc_array(r->arena, 1u, sizeof(MbType *), 8u);
        MbSymItem si;

        gp[0].name = mb_str_from_cstr("T");
        gp[1].name = mb_str_from_cstr("E");
        tp_t->kind = MB_TY_TYPE_PARAM;
        tp_t->name = mb_str_from_cstr("T");
        tp_t->resolved_sym_idx = -1;
        tp_t->closure_id = -1;
        tp_e->kind = MB_TY_TYPE_PARAM;
        tp_e->name = mb_str_from_cstr("E");
        tp_e->resolved_sym_idx = -1;
        tp_e->closure_id = -1;
        ok_tys[0] = tp_t;
        err_tys[0] = tp_e;

        vars[0].name = mb_str_from_cstr("Ok");
        vars[0].kind = MB_VAR_TUPLE;
        vars[0].tuple_tys = ok_tys;
        vars[0].tuple_count = 1u;
        vars[1].name = mb_str_from_cstr("Err");
        vars[1].kind = MB_VAR_TUPLE;
        vars[1].tuple_tys = err_tys;
        vars[1].tuple_count = 1u;

        res->kind = MB_ITEM_ENUM;
        res->name = mb_str_from_cstr("Result");
        res->generics = gp;
        res->generic_count = 2u;
        res->variants = vars;
        res->variant_count = 2u;
        res->is_result_enum = true;

        si.item = res;
        si.mod_id = 0;
        si.local_name = res->name;
        si.c_name = res->name;
        if (!rvec_push(&r->enum_tmpls, &si)) { return false; }
    } else {
        get_enum_tmpl(r, (size_t)find_enum_tmpl_in(r, 0, mb_str_from_cstr("Result")))->item->is_result_enum = true;
    }

    return true;
}

static size_t count_impl_trait_in_ty(const MbType *ty) {
    size_t n = 0u;
    size_t i;
    if (ty == NULL) { return 0u; }
    if (ty->kind == MB_TY_IMPL_TRAIT) { return 1u; }
    if (ty->inner != NULL) { n += count_impl_trait_in_ty(ty->inner); }
    for (i = 0u; i < ty->type_arg_count; i += 1u) {
        n += count_impl_trait_in_ty(ty->type_args[i]);
    }
    return n;
}

static MbType *rewrite_impl_trait_in_ty(
    MbResolver *r,
    MbType *ty,
    MbGenericParam *ng,
    size_t *gi,
    size_t *seq
) {
    size_t i;
    if (ty == NULL) { return NULL; }
    if (ty->kind == MB_TY_IMPL_TRAIT) {
        MbStrBuf sb;
        MbStr gname;
        mb_strbuf_init(&sb);
        mb_strbuf_push_cstr(&sb, "__ImplArg");
        mb_strbuf_push_u64(&sb, (uint64_t)(*seq));
        gname = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        *seq += 1u;

        memset(&ng[*gi], 0, sizeof(MbGenericParam));
        ng[*gi].name = gname;
        ng[*gi].span = ty->span;
        if (!ty->is_fn_trait && ty->path_seg_count > 0u) {
            MbPathRef *b = (MbPathRef *)mb_arena_alloc(r->arena, sizeof(MbPathRef), 8u);
            b->segs = ty->path_segs;
            b->seg_count = ty->path_seg_count;
            b->span = ty->span;
            ng[*gi].bounds = b;
            ng[*gi].bound_count = 1u;
        }
        *gi += 1u;

        if (ty->is_fn_trait) {
            ty->name = gname;
            return ty;
        } else {
            MbType *tp = (MbType *)mb_arena_alloc(r->arena, sizeof(MbType), 8u);
            tp->kind = MB_TY_TYPE_PARAM;
            tp->name = gname;
            tp->span = ty->span;
            tp->resolved_sym_idx = -1;
            tp->closure_id = -1;
            tp->dyn_trait_idx = -1;
            return tp;
        }
    }
    if (ty->inner != NULL) {
        ty->inner = rewrite_impl_trait_in_ty(r, ty->inner, ng, gi, seq);
    }
    for (i = 0u; i < ty->type_arg_count; i += 1u) {
        ty->type_args[i] = rewrite_impl_trait_in_ty(r, ty->type_args[i], ng, gi, seq);
    }
    return ty;
}

/* Desugar `impl Trait` / `&impl Trait` / `Vec<T, impl Allocator>` params on a function into synthetic generic params */
static void desugar_impl_trait_params(MbResolver *r, MbItem *fn) {
    size_t i;
    size_t extra = 0u;
    if (fn == NULL || fn->kind != MB_ITEM_FN) {
        return;
    }
    for (i = 0u; i < fn->param_count; i += 1u) {
        extra += count_impl_trait_in_ty(fn->params[i].ty);
    }
    if (extra == 0u) {
        return;
    }
    {
        size_t total = fn->generic_count + extra;
        MbGenericParam *ng = (MbGenericParam *)mb_arena_alloc_array(r->arena, total, sizeof(MbGenericParam), 8u);
        size_t gi = fn->generic_count;
        size_t seq = 0u;
        if (fn->generic_count > 0u) {
            memcpy(ng, fn->generics, fn->generic_count * sizeof(MbGenericParam));
        }
        for (i = 0u; i < fn->param_count; i += 1u) {
            fn->params[i].ty = rewrite_impl_trait_in_ty(r, fn->params[i].ty, ng, &gi, &seq);
        }
        fn->generics = ng;
        fn->generic_count = total;
    }
}

static bool collect_mod_items(MbResolver *r, int32_t mod_id, MbItem *const *items, size_t item_count) {
    size_t i;
    MbRVec mod_uses;
    MbStr prefix = get_mod(r, mod_id)->prefix;

    rvec_init(&mod_uses, sizeof(MbUseEntry));

    for (i = 0u; i < item_count; i += 1u) {
        MbItem *it = items[i];
        it->mod_prefix = prefix;

        if (it->kind == MB_ITEM_USE) {
            size_t u;
            for (u = 0u; u < it->use_entry_count; u += 1u) {
                if (!rvec_push(&mod_uses, &it->use_entries[u])) {
                    rvec_free(&mod_uses);
                    r_error(r, it->span, "out of memory");
                    return false;
                }
            }
            continue;
        }

        if (it->kind == MB_ITEM_MOD) {
            MbModScope child;
            MbStrBuf pbuf;
            int32_t child_id;
            memset(&child, 0, sizeof(child));
            child_id = (int32_t)r->mods.len;
            child.id = child_id;
            child.parent_id = mod_id;
            child.crate_root_id = it->is_extern_crate ? child_id : get_mod(r, mod_id)->crate_root_id;
            child.is_extern_crate = it->is_extern_crate;
            child.name = it->name;
            mb_strbuf_init(&pbuf);
            mb_strbuf_push_str(&pbuf, prefix);
            mb_strbuf_push_str(&pbuf, it->name);
            mb_strbuf_push_cstr(&pbuf, "__");
            child.prefix = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&pbuf));
            mb_strbuf_free(&pbuf);

            if (!rvec_push(&r->mods, &child)) {
                rvec_free(&mod_uses);
                r_error(r, it->span, "out of memory");
                return false;
            }
            if (!collect_mod_items(r, child_id, it->mod_items, it->mod_item_count)) {
                rvec_free(&mod_uses);
                return false;
            }
            /* Re-fetch prefix in case r->mods grew */
            prefix = get_mod(r, mod_id)->prefix;
            continue;
        }

        if (it->kind == MB_ITEM_STRUCT) {
            MbSymItem si;
            if (mb_str_eq_cstr(it->name, "MbBumpAlloc") ||
                find_struct_tmpl_in(r, mod_id, it->name) >= 0 ||
                find_enum_tmpl_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate or reserved type definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            if (!rvec_push(&r->struct_tmpls, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_ENUM) {
            MbSymItem si;
            if (mb_str_eq_cstr(it->name, "MbBumpAlloc") ||
                find_struct_tmpl_in(r, mod_id, it->name) >= 0 ||
                find_enum_tmpl_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate or reserved type definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            if (!rvec_push(&r->enum_tmpls, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_TYPE_ALIAS) {
            MbSymItem si;
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            if (!rvec_push(&r->type_aliases, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_TRAIT) {
            MbSymItem si;
            if (find_trait_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate trait definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            if (!rvec_push(&r->traits, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_CONST) {
            MbSymItem si;
            if (it->is_anon_const) {
                MbStrBuf sb;
                mb_strbuf_init(&sb);
                mb_strbuf_push_cstr(&sb, "__mb_anon_const_");
                mb_strbuf_push_u64(&sb, (uint64_t)r->anon_const_seq);
                r->anon_const_seq += 1u;
                it->name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
            } else if (find_const_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate const definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            it->name = si.c_name;
            if (!rvec_push(&r->consts, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_STATIC) {
            MbSymItem si;
            if (find_static_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate static definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            it->name = si.c_name;
            if (!rvec_push(&r->statics, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_FN) {
            MbSymItem si;
            desugar_impl_trait_params(r, it);
            if (find_fn_tmpl_in(r, mod_id, it->name) >= 0) {
                rvec_free(&mod_uses);
                r_error_sym(r, it->span, "duplicate function definition", it->name);
                return false;
            }
            si.item = it;
            si.mod_id = mod_id;
            si.local_name = it->name;
            si.c_name = make_prefixed_name(r->arena, prefix, it->name);
            if (!rvec_push(&r->fn_tmpls, &si)) { rvec_free(&mod_uses); return false; }
        } else if (it->kind == MB_ITEM_IMPL) {
            MbImplRec ir;
            size_t mi;
            for (mi = 0u; mi < it->method_count; mi += 1u) {
                desugar_impl_trait_params(r, it->methods[mi]);
            }
            /* Register concrete inherent associated consts as `<Type>__<CONST>` */
            if (it->generic_count == 0u && it->name.len > 0u) {
                for (mi = 0u; mi < it->assoc_const_count; mi += 1u) {
                    MbItem *ac = it->assoc_consts[mi];
                    MbStrBuf csb;
                    MbSymItem csi;
                    if (ac->const_val == NULL) { continue; }
                    mb_strbuf_init(&csb);
                    mb_strbuf_push_str(&csb, it->name);
                    mb_strbuf_push_cstr(&csb, "__");
                    mb_strbuf_push_str(&csb, ac->name);
                    csi.local_name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&csb));
                    mb_strbuf_free(&csb);
                    csi.item = ac;
                    csi.mod_id = mod_id;
                    csi.c_name = make_prefixed_name(r->arena, prefix, csi.local_name);
                    ac->name = csi.c_name;
                    ac->impl_target_ty = it->impl_target_ty;
                    if (!rvec_push(&r->consts, &csi)) { rvec_free(&mod_uses); return false; }
                }
            }
            ir.item = it;
            ir.mod_id = mod_id;
            ir.trait_idx = -1;
            if (!rvec_push(&r->impls, &ir)) { rvec_free(&mod_uses); return false; }
        }
    }

    if (mod_uses.len > 0u) {
        MbModScope *ms = get_mod(r, mod_id);
        size_t old_n = ms->use_count;
        size_t total_n = old_n + mod_uses.len;
        MbUseEntry *merged = (MbUseEntry *)mb_arena_alloc_array(r->arena, total_n, sizeof(MbUseEntry), 8u);
        if (old_n > 0u) {
            memcpy(merged, ms->uses, old_n * sizeof(MbUseEntry));
        }
        memcpy(merged + old_n, mod_uses.data, mod_uses.len * sizeof(MbUseEntry));
        ms->uses = merged;
        ms->use_count = total_n;
    }
    rvec_free(&mod_uses);
    return true;
}

static void populate_const_env(MbResolver *r, const MbModule *mod) {
    size_t i;
    (void)mb_const_env_register_module(&r->const_env, mod);
    for (i = 0u; i < r->struct_tmpls.len; i += 1u) {
        MbSymItem *si = get_struct_tmpl(r, i);
        if (si->item->generic_count == 0u) {
            (void)mb_const_env_register_item(&r->const_env, si->item);
            (void)mb_const_env_register_struct_layout(&r->const_env, si->item);
        }
    }
    for (i = 0u; i < r->enum_tmpls.len; i += 1u) {
        MbSymItem *ei = get_enum_tmpl(r, i);
        if (ei->item->generic_count == 0u) {
            (void)mb_const_env_register_item(&r->const_env, ei->item);
            if (!mb_str_eq(ei->c_name, ei->local_name)) {
                MbItem *alias_e = (MbItem *)mb_arena_alloc(r->arena, sizeof(MbItem), 8u);
                *alias_e = *ei->item;
                alias_e->name = ei->c_name;
                (void)mb_const_env_register_item(&r->const_env, alias_e);
            }
        }
    }
    for (i = 0u; i < r->consts.len; i += 1u) {
        MbSymItem *ci = get_const(r, i);
        if (ci->item->const_val != NULL) {
            (void)mb_const_env_register_const(&r->const_env, ci->local_name, ci->item->const_ty, ci->item->const_val);
            if (!mb_str_eq(ci->c_name, ci->local_name)) {
                (void)mb_const_env_register_const(&r->const_env, ci->c_name, ci->item->const_ty, ci->item->const_val);
            }
        }
    }
    for (i = 0u; i < r->fn_tmpls.len; i += 1u) {
        MbSymItem *fi = get_fn_tmpl(r, i);
        if (fi->item->body != NULL && fi->item->generic_count == 0u) {
            (void)mb_const_env_register_fn(&r->const_env, fi->local_name, fi->item);
            if (!mb_str_eq(fi->c_name, fi->local_name)) {
                (void)mb_const_env_register_fn(&r->const_env, fi->c_name, fi->item);
            }
        }
    }
    for (i = 0u; i < r->impls.len; i += 1u) {
        MbImplRec *ir = get_impl(r, i);
        MbItem *imp = ir->item;
        size_t m;
        MbStr owner_name = (imp->name.len > 0u) ? imp->name
                           : ((imp->impl_target_ty != NULL && imp->impl_target_ty->name.len > 0u)
                                  ? imp->impl_target_ty->name
                                  : mb_str_empty());
        if (imp->generic_count == 0u && owner_name.len > 0u) {
            MbModScope *ms = get_mod(r, ir->mod_id);
            MbStr pref_name = owner_name;
            if (ms != NULL && ms->prefix.len > 0u) {
                MbStrBuf psb;
                mb_strbuf_init(&psb);
                mb_strbuf_push_str(&psb, ms->prefix);
                mb_strbuf_push_str(&psb, owner_name);
                pref_name = mb_arena_copy_str(r->arena, mb_strbuf_as_str(&psb));
                mb_strbuf_free(&psb);
            }
            for (m = 0u; m < imp->method_count; m += 1u) {
                if (imp->methods[m]->body != NULL) {
                    (void)mb_const_env_register_method(&r->const_env, owner_name, imp->methods[m]->name, imp->methods[m]);
                    if (!mb_str_eq(pref_name, owner_name)) {
                        (void)mb_const_env_register_method(&r->const_env, pref_name, imp->methods[m]->name, imp->methods[m]);
                    }
                }
            }
        }
    }
}

static void eval_const_subexprs(MbResolver *r, MbExpr *e) {
    size_t i;
    if (e == NULL) { return; }
    if (e->kind == MB_EXPR_STRUCT_LIT) {
        for (i = 0u; i < e->field_count; i += 1u) {
            eval_const_subexprs(r, e->fields[i].value);
        }
        return;
    }
    if (e->kind == MB_EXPR_ARRAY_LIT || e->kind == MB_EXPR_TUPLE) {
        for (i = 0u; i < e->elem_count; i += 1u) {
            eval_const_subexprs(r, e->elems[i]);
        }
        return;
    }
    if (e->kind == MB_EXPR_CALL && e->resolved_enum_idx >= 0 && e->resolved_variant_idx >= 0) {
        for (i = 0u; i < e->arg_count; i += 1u) {
            eval_const_subexprs(r, e->args[i]);
        }
        return;
    }
    if (e->kind == MB_EXPR_METHOD_CALL || e->kind == MB_EXPR_CALL || e->kind == MB_EXPR_BLOCK) {
        MbConstVal cv;
        mb_const_env_clear_err(&r->const_env);
        if (mb_const_eval_expr(&r->const_env, e, &cv) &&
            (cv.kind == MB_CVAL_ARRAY || cv.kind == MB_CVAL_STRUCT || cv.kind == MB_CVAL_ENUM ||
             cv.kind == MB_CVAL_U64 || cv.kind == MB_CVAL_I64 ||
             cv.kind == MB_CVAL_BOOL || cv.kind == MB_CVAL_CHAR)) {
            MbConstVal *stored = (MbConstVal *)mb_arena_alloc(r->arena, sizeof(MbConstVal), 8u);
            *stored = cv;
            e->resolved_const_cval = stored;
        }
    }
}

static void populate_trait_solver(MbResolver *r) {
    size_t i;
    for (i = 0u; i < r->traits.len; i += 1u) {
        MbSymItem *tsi = get_trait(r, i);
        MbItem *tr = tsi->item;
        MbTsTraitDef def;
        size_t j;
        memset(&def, 0, sizeof(def));
        def.name = tsi->local_name;
        def.trait_param_count = (uint32_t)tr->generic_count;
        if (tr->assoc_type_count > 0u) {
            def.assoc_names = (MbStr *)mb_arena_alloc_array(r->arena, tr->assoc_type_count, sizeof(MbStr), 8u);
            def.assoc_count = tr->assoc_type_count;
            for (j = 0u; j < tr->assoc_type_count; j += 1u) {
                def.assoc_names[j] = tr->assoc_types[j].name;
            }
        }
        if (tr->method_count > 0u) {
            def.methods = (MbTsMethodSig *)mb_arena_alloc_array(r->arena, tr->method_count, sizeof(MbTsMethodSig), 8u);
            def.method_count = tr->method_count;
            for (j = 0u; j < tr->method_count; j += 1u) {
                MbItem *m = tr->methods[j];
                def.methods[j].name = m->name;
                def.methods[j].self_kind = m->self_kind;
                def.methods[j].ret_ty = mb_ts_ty_prim(&r->ts, MB_PRIM_UNIT);
                def.methods[j].ast_fn_idx = -1;
            }
        }
        (void)mb_ts_add_trait(&r->ts, &def);
    }
    for (i = 0u; i < r->impls.len; i += 1u) {
        MbImplRec *ir = get_impl(r, i);
        MbItem *imp = ir->item;
        MbTsGenericParam *gps = NULL;
        size_t gp_n = imp->generic_count;
        MbTyId target_id;
        size_t j;
        if (gp_n > 0u) {
            gps = (MbTsGenericParam *)mb_arena_alloc_array(r->arena, gp_n, sizeof(MbTsGenericParam), 8u);
            for (j = 0u; j < gp_n; j += 1u) {
                gps[j].idx = (uint32_t)j;
                gps[j].is_const = imp->generics[j].is_const;
                gps[j].name = imp->generics[j].name;
            }
        }
        target_id = mb_ts_from_ast_type(&r->ts, imp->impl_target_ty, gps, gp_n);
        if (target_id == MB_TY_ID_NONE) { continue; }
        if (ir->trait_idx < 0) {
            MbTsInherentImpl hi;
            memset(&hi, 0, sizeof(hi));
            hi.impl_id = (int32_t)i;
            hi.generics = gps;
            hi.generic_count = gp_n;
            hi.target_ty = target_id;
            if (imp->method_count > 0u) {
                hi.methods = (MbTsMethodSig *)mb_arena_alloc_array(r->arena, imp->method_count, sizeof(MbTsMethodSig), 8u);
                hi.method_count = imp->method_count;
                for (j = 0u; j < imp->method_count; j += 1u) {
                    MbItem *m = imp->methods[j];
                    hi.methods[j].name = m->name;
                    hi.methods[j].self_kind = m->self_kind;
                    hi.methods[j].ret_ty = (m->ret_ty != NULL) ? mb_ts_from_ast_type(&r->ts, m->ret_ty, gps, gp_n) : mb_ts_ty_prim(&r->ts, MB_PRIM_UNIT);
                    hi.methods[j].ast_fn_idx = -1;
                }
            }
            (void)mb_ts_add_inherent_impl(&r->ts, &hi);
        } else {
            MbTsTraitImpl ti_rec;
            MbSymItem *tsi = get_trait(r, (size_t)ir->trait_idx);
            memset(&ti_rec, 0, sizeof(ti_rec));
            ti_rec.impl_id = (int32_t)i;
            ti_rec.generics = gps;
            ti_rec.generic_count = gp_n;
            ti_rec.trait_name = tsi->local_name;
            ti_rec.target_ty = target_id;
            ti_rec.is_blanket = (imp->impl_target_ty != NULL &&
                                 (imp->impl_target_ty->kind == MB_TY_TYPE_PARAM ||
                                  (imp->impl_target_ty->kind == MB_TY_NAMED && imp->generic_count > 0u &&
                                   mb_str_eq(imp->impl_target_ty->name, imp->generics[0].name))));
            if (imp->assoc_type_count > 0u) {
                ti_rec.assocs = (MbTsAssocBinding *)mb_arena_alloc_array(r->arena, imp->assoc_type_count, sizeof(MbTsAssocBinding), 8u);
                ti_rec.assoc_count = imp->assoc_type_count;
                for (j = 0u; j < imp->assoc_type_count; j += 1u) {
                    ti_rec.assocs[j].name = imp->assoc_types[j].name;
                    ti_rec.assocs[j].ty = mb_ts_from_ast_type(&r->ts, imp->assoc_types[j].ty, gps, gp_n);
                }
            }
            if (imp->method_count > 0u) {
                ti_rec.methods = (MbTsMethodSig *)mb_arena_alloc_array(r->arena, imp->method_count, sizeof(MbTsMethodSig), 8u);
                ti_rec.method_count = imp->method_count;
                for (j = 0u; j < imp->method_count; j += 1u) {
                    MbItem *m = imp->methods[j];
                    ti_rec.methods[j].name = m->name;
                    ti_rec.methods[j].self_kind = m->self_kind;
                    ti_rec.methods[j].ret_ty = (m->ret_ty != NULL) ? mb_ts_from_ast_type(&r->ts, m->ret_ty, gps, gp_n) : mb_ts_ty_prim(&r->ts, MB_PRIM_UNIT);
                    ti_rec.methods[j].ast_fn_idx = -1;
                }
            }
            (void)mb_ts_add_trait_impl(&r->ts, &ti_rec);
        }
    }
    r->ts_populated = true;
}

bool mb_resolve_module(
    MbArena *arena,
    MbModule *mod,
    MbResolvedProgram *out_prog,
    FILE *err_out
) {
    MbResolver r;
    MbModScope root_mod;
    size_t i;
    bool ok = false;
    const char *fail_phase = "init";

    if (arena == NULL || mod == NULL || out_prog == NULL) {
        return false;
    }

    memset(out_prog, 0, sizeof(*out_prog));
    out_prog->mod = mod;
    out_prog->main_fn_idx = -1;

    memset(&r, 0, sizeof(r));
    r.arena = arena;
    r.filename = mod->filename;
    r.err_out = err_out;
    r.main_fn_idx = -1;

    rvec_init(&r.mods, sizeof(MbModScope));
    rvec_init(&r.struct_tmpls, sizeof(MbSymItem));
    rvec_init(&r.enum_tmpls, sizeof(MbSymItem));
    rvec_init(&r.type_aliases, sizeof(MbSymItem));
    rvec_init(&r.traits, sizeof(MbSymItem));
    rvec_init(&r.fn_tmpls, sizeof(MbSymItem));
    rvec_init(&r.impls, sizeof(MbImplRec));
    rvec_init(&r.structs, sizeof(MbItem *));
    rvec_init(&r.enums, sizeof(MbItem *));
    rvec_init(&r.consts, sizeof(MbSymItem));
    rvec_init(&r.statics, sizeof(MbSymItem));
    rvec_init(&r.fns, sizeof(MbFnRec));
    rvec_init(&r.closures, sizeof(MbClosureRec));
    rvec_init(&r.dyn_traits, sizeof(MbDynTraitRec));
    rvec_init(&r.dyn_impls, sizeof(MbDynImplRec));
    rvec_init(&r.locals, sizeof(MbLocal));
    mb_const_env_init(&r.const_env, arena, NULL);
    mb_ts_init(&r.ts, arena);

    memset(&root_mod, 0, sizeof(root_mod));
    root_mod.id = 0;
    root_mod.parent_id = -1;
    root_mod.name = mb_str_from_cstr("crate");
    root_mod.prefix = mb_str_empty();
    if (!rvec_push(&r.mods, &root_mod)) {
        goto done;
    }

    /* Pass 1: Collect full module tree + `use` imports + prelude Option/Result */
    if (!collect_mod_items(&r, 0, mod->items, mod->item_count)) {
        goto done;
    }
    if (!register_prelude_enums(&r)) {
        goto done;
    }
    populate_const_env(&r, mod);

    /* Pass 2a: Link trait impls & verify required trait methods are implemented */
    for (i = 0u; i < r.impls.len; i += 1u) {
        MbImplRec *ir = get_impl(&r, i);
        MbItem *imp = ir->item;
        if (imp->trait_path.seg_count > 0u) {
            MbResolvedPath rp;
            int32_t ti = -1;
            if (resolve_mod_path(&r, ir->mod_id, imp->trait_path.segs, imp->trait_path.seg_count, &rp)) {
                MbStr tname = rp.has_tail ? rp.tail_name : rp.item_name;
                ti = find_trait_in(&r, rp.mod_id, tname);
                if (ti < 0) { ti = find_trait_in(&r, 0, tname); }
                if (ti < 0) {
                    /* Cross-submodule & cross-extern-crate trait lookup (handles pub use re-exports) */
                    size_t tk;
                    int32_t my_root = get_mod(&r, ir->mod_id)->crate_root_id;
                    for (tk = 0u; tk < r.traits.len; tk += 1u) {
                        MbSymItem *cand = get_trait(&r, tk);
                        if (get_mod(&r, cand->mod_id)->crate_root_id == my_root &&
                            mb_str_eq(cand->local_name, tname)) {
                            ti = (int32_t)tk;
                            break;
                        }
                    }
                    if (ti < 0) {
                        for (tk = 0u; tk < r.traits.len; tk += 1u) {
                            MbSymItem *cand = get_trait(&r, tk);
                            if (mb_str_eq(cand->local_name, tname)) {
                                ti = (int32_t)tk;
                                break;
                            }
                        }
                    }
                }
            }
            if (ti < 0) {
                /* Fallback to wired core_prelude.c canonical core::/alloc:: trait registry */
                char tbuf[128];
                MbStr tail = imp->trait_path.segs[imp->trait_path.seg_count - 1u];
                if (tail.len > 0u && tail.len < sizeof(tbuf)) {
                    memcpy(tbuf, tail.ptr, tail.len);
                    tbuf[tail.len] = '\0';
                    if (mb_core_lookup_trait(tbuf) != NULL &&
                        add_prelude_trait(&r, mb_core_lookup_trait(tbuf)->name)) {
                        ti = find_trait_in(&r, 0, mb_str_from_cstr(mb_core_lookup_trait(tbuf)->name));
                    }
                }
            }
            if (ti < 0) {
                r_error_sym(&r, imp->trait_path.span, "unknown trait in impl",
                            imp->trait_path.segs[imp->trait_path.seg_count - 1u]);
                goto done;
            }
            ir->trait_idx = ti;
            {
                MbItem *tr = get_trait(&r, (size_t)ti)->item;
                size_t m;
                for (m = 0u; m < tr->method_count; m += 1u) {
                    if (tr->methods[m]->body == NULL) {
                        bool implemented = false;
                        size_t k;
                        for (k = 0u; k < imp->method_count; k += 1u) {
                            if (mb_str_eq(imp->methods[k]->name, tr->methods[m]->name)) {
                                implemented = true;
                                break;
                            }
                        }
                        if (!implemented) {
                            r_error_sym2(&r, imp->span, "missing required trait method",
                                         tr->methods[m]->name, "for trait", tr->name);
                            goto done;
                        }
                    }
                }
            }
        }
    }
    populate_trait_solver(&r);

    /* Pass 2b: Instantiate non-generic structs/enums first so associated consts can reference them! */
    for (i = 0u; i < r.struct_tmpls.len; i += 1u) {
        if (get_struct_tmpl(&r, i)->item->generic_count == 0u) {
            if (instantiate_struct(&r, (int32_t)i, NULL, 0u, get_struct_tmpl(&r, i)->item->span, NULL) < 0) {
                goto done;
            }
        }
    }
    for (i = 0u; i < r.enum_tmpls.len; i += 1u) {
        if (get_enum_tmpl(&r, i)->item->generic_count == 0u) {
            if (instantiate_enum(&r, (int32_t)i, NULL, 0u, get_enum_tmpl(&r, i)->item->span, NULL) < 0) {
                goto done;
            }
        }
    }

    /* Pass 2c: Resolve static types first so consts referencing `&STATIC`
     * (e.g. `blaze_base64::STANDARD = Engine::new(&STANDARD_TABLE, ...)`)
     * see the fully qualified static type even across `--extern` crates. */
    for (i = 0u; i < r.statics.len; i += 1u) {
        MbSymItem *ssi = get_static(&r, i);
        MbItem *st = ssi->item;
        r.cur_mod_id = ssi->mod_id;
        r.cur_self_ty = NULL;
        if (!resolve_type(&r, st->const_ty, ssi->mod_id, NULL)) { goto done; }
    }
    /* Resolve consts & statics (with `Self` context for associated consts!) */
    for (i = 0u; i < r.consts.len; i += 1u) {
        MbSymItem *csi = get_const(&r, i);
        MbItem *c = csi->item;
        MbType *vt;
        MbType *self_t = NULL;
        r.cur_mod_id = csi->mod_id;
        if (c->impl_target_ty != NULL) {
            self_t = mb_clone_type_subst(arena, c->impl_target_ty, NULL);
            if (!resolve_type(&r, self_t, csi->mod_id, NULL)) { goto done; }
        }
        r.cur_self_ty = self_t;
        if (!resolve_type(&r, c->const_ty, csi->mod_id, self_t)) { goto done; }
        if (c->const_val == NULL) { continue; }
        vt = resolve_expr(&r, c->const_val, c->const_ty);
        if (vt == NULL || !mb_type_compat(c->const_ty, vt)) {
            r_error_sym(&r, c->span, "const initializer type mismatch for", csi->local_name);
            goto done;
        }
        if (c->const_ty->kind == MB_TY_PRIM &&
            (mb_prim_is_int(c->const_ty->prim) || c->const_ty->prim == MB_PRIM_CHAR)) {
            uint64_t uval = 0u;
            if (eval_const_u64(&r, c->const_val, csi->mod_id, &uval)) {
                MbConstVal cv_int = (c->const_ty->prim == MB_PRIM_CHAR) ? mb_cval_char((uint32_t)uval)
                                    : mb_prim_is_signed(c->const_ty->prim) ? mb_cval_i64((int64_t)uval, c->const_ty->prim)
                                    : mb_cval_u64(uval, c->const_ty->prim);
                c->resolved_const_u64 = uval;
                c->resolved_const_i64 = (int64_t)uval;
                c->has_resolved_const_int = true;
                (void)mb_const_env_register_const_val(&r.const_env, csi->local_name, cv_int);
                if (!mb_str_eq(csi->c_name, csi->local_name)) {
                    (void)mb_const_env_register_const_val(&r.const_env, csi->c_name, cv_int);
                }
            }
        }
        if (!c->has_resolved_const_int &&
            (c->const_val->kind == MB_EXPR_CALL || c->const_val->kind == MB_EXPR_BLOCK ||
             c->const_val->kind == MB_EXPR_METHOD_CALL || c->const_val->kind == MB_EXPR_IF ||
             c->const_val->kind == MB_EXPR_MATCH ||
             (c->const_val->kind == MB_EXPR_UNARY && c->const_ty->kind != MB_TY_SLICE))) {
            MbConstVal cv;
            mb_const_env_clear_err(&r.const_env);
            if (mb_const_eval_expr(&r.const_env, c->const_val, &cv) &&
                (cv.kind == MB_CVAL_ARRAY || cv.kind == MB_CVAL_STRUCT || cv.kind == MB_CVAL_ENUM ||
                 cv.kind == MB_CVAL_U64 || cv.kind == MB_CVAL_I64 || cv.kind == MB_CVAL_STR ||
                 cv.kind == MB_CVAL_BOOL || cv.kind == MB_CVAL_CHAR)) {
                MbConstVal *stored = (MbConstVal *)mb_arena_alloc(arena, sizeof(MbConstVal), 8u);
                *stored = cv;
                c->resolved_const_cval = stored;
                if (cv.kind == MB_CVAL_U64 || cv.kind == MB_CVAL_I64) {
                    c->resolved_const_u64 = (cv.kind == MB_CVAL_U64) ? cv.v.u64 : (uint64_t)cv.v.i64;
                    c->resolved_const_i64 = (cv.kind == MB_CVAL_I64) ? cv.v.i64 : (int64_t)cv.v.u64;
                    c->has_resolved_const_int = true;
                }
                (void)mb_const_env_register_const_val(&r.const_env, csi->local_name, cv);
                if (!mb_str_eq(csi->c_name, csi->local_name)) {
                    (void)mb_const_env_register_const_val(&r.const_env, csi->c_name, cv);
                }
            } else {
                eval_const_subexprs(&r, c->const_val);
            }
        } else if (!c->has_resolved_const_int) {
            eval_const_subexprs(&r, c->const_val);
            {
                MbConstVal cv;
                mb_const_env_clear_err(&r.const_env);
                if (mb_const_eval_expr(&r.const_env, c->const_val, &cv) &&
                    (cv.kind == MB_CVAL_ENUM || cv.kind == MB_CVAL_STRUCT || cv.kind == MB_CVAL_ARRAY ||
                     cv.kind == MB_CVAL_STR || cv.kind == MB_CVAL_BOOL)) {
                    (void)mb_const_env_register_const_val(&r.const_env, csi->local_name, cv);
                    if (!mb_str_eq(csi->c_name, csi->local_name)) {
                        (void)mb_const_env_register_const_val(&r.const_env, csi->c_name, cv);
                    }
                }
            }
        }
    }
    for (i = 0u; i < r.statics.len; i += 1u) {
        MbSymItem *ssi = get_static(&r, i);
        MbItem *st = ssi->item;
        MbType *vt;
        r.cur_mod_id = ssi->mod_id;
        r.cur_self_ty = NULL;
        if (!resolve_type(&r, st->const_ty, ssi->mod_id, NULL)) { goto done; }
        vt = resolve_expr(&r, st->const_val, st->const_ty);
        if (vt == NULL || !mb_type_compat(st->const_ty, vt)) {
            r_error_sym(&r, st->span, "static initializer type mismatch for", ssi->local_name);
            goto done;
        }
    }

    /* Pass 2d: Instantiate all non-generic free functions and concrete impl methods */
    fail_phase = "pass2d_free_fns";
    for (i = 0u; i < r.fn_tmpls.len; i += 1u) {
        MbSymItem *fsi = get_fn_tmpl(&r, i);
        if (fsi->item->generic_count == 0u) {
            int32_t fi = instantiate_free_fn(&r, (int32_t)i, NULL, 0u, fsi->item->span);
            if (fi < 0) { goto done; }
            if (fsi->mod_id == 0 && mb_str_eq_cstr(fsi->local_name, "main")) {
                r.main_fn_idx = fi;
            }
        }
    }
    fail_phase = "pass2d_impls";
    for (i = 0u; i < r.impls.len; i += 1u) {
        MbImplRec *ir = get_impl(&r, i);
        MbItem *imp = ir->item;
        if (imp->generic_count == 0u) {
            MbType *tty = mb_clone_type_subst(arena, imp->impl_target_ty, NULL);
            size_t j;
            if (!resolve_type(&r, tty, ir->mod_id, NULL)) { goto done; }
            for (j = 0u; j < imp->method_count; j += 1u) {
                if (imp->methods[j]->generic_count == 0u) {
                    if (find_or_instantiate_method(&r, tty, imp->methods[j]->name, NULL, 0u, imp->methods[j]->span) < 0) {
                        goto done;
                    }
                }
            }
        }
    }

    /* Pass 3: Demand-driven fixed-point resolution of all concrete + monomorphized function bodies */
    fail_phase = "pass3_fn_bodies";
    for (i = 0u; i < r.fns.len; i += 1u) {
        if (!resolve_fn_body(&r, i)) {
            goto done;
        }
    }

    /* Freeze concrete tables into MbResolvedProgram */
    out_prog->struct_count = r.structs.len;
    if (r.structs.len > 0u) {
        out_prog->structs = (MbItem **)mb_arena_alloc_array(arena, r.structs.len, sizeof(MbItem *), 8u);
        memcpy(out_prog->structs, r.structs.data, r.structs.len * sizeof(MbItem *));
    }
    out_prog->enum_count = r.enums.len;
    if (r.enums.len > 0u) {
        out_prog->enums = (MbItem **)mb_arena_alloc_array(arena, r.enums.len, sizeof(MbItem *), 8u);
        memcpy(out_prog->enums, r.enums.data, r.enums.len * sizeof(MbItem *));
    }
    out_prog->const_count = r.consts.len;
    if (r.consts.len > 0u) {
        out_prog->consts = (MbItem **)mb_arena_alloc_array(arena, r.consts.len, sizeof(MbItem *), 8u);
        for (i = 0u; i < r.consts.len; i += 1u) {
            out_prog->consts[i] = get_const(&r, i)->item;
        }
    }
    out_prog->static_count = r.statics.len;
    if (r.statics.len > 0u) {
        out_prog->statics = (MbItem **)mb_arena_alloc_array(arena, r.statics.len, sizeof(MbItem *), 8u);
        for (i = 0u; i < r.statics.len; i += 1u) {
            out_prog->statics[i] = get_static(&r, i)->item;
        }
    }
    out_prog->fn_count = r.fns.len;
    if (r.fns.len > 0u) {
        out_prog->fns = (MbItem **)mb_arena_alloc_array(arena, r.fns.len, sizeof(MbItem *), 8u);
        for (i = 0u; i < r.fns.len; i += 1u) {
            out_prog->fns[i] = get_fn(&r, i)->item;
        }
    }
    out_prog->dyn_trait_count = r.dyn_traits.len;
    if (r.dyn_traits.len > 0u) {
        out_prog->dyn_traits = (MbDynTraitRec *)mb_arena_alloc_array(arena, r.dyn_traits.len, sizeof(MbDynTraitRec), 8u);
        memcpy(out_prog->dyn_traits, r.dyn_traits.data, r.dyn_traits.len * sizeof(MbDynTraitRec));
    }
    out_prog->dyn_impl_count = r.dyn_impls.len;
    if (r.dyn_impls.len > 0u) {
        out_prog->dyn_impls = (MbDynImplRec *)mb_arena_alloc_array(arena, r.dyn_impls.len, sizeof(MbDynImplRec), 8u);
        memcpy(out_prog->dyn_impls, r.dyn_impls.data, r.dyn_impls.len * sizeof(MbDynImplRec));
    }
    out_prog->main_fn_idx = r.main_fn_idx;
    ok = !r.had_error;

done:
    if (!ok && !r.had_error && r.err_out != NULL) {
        (void)fprintf(r.err_out, "%s: resolve error: aborted in phase '%s' without diagnostic\n",
                      mod->filename != NULL ? mod->filename : "<input>", fail_phase);
    }
    mb_const_env_free(&r.const_env);
    mb_ts_free(&r.ts);
    rvec_free(&r.mods);
    rvec_free(&r.struct_tmpls);
    rvec_free(&r.enum_tmpls);
    rvec_free(&r.type_aliases);
    rvec_free(&r.traits);
    rvec_free(&r.fn_tmpls);
    rvec_free(&r.impls);
    rvec_free(&r.structs);
    rvec_free(&r.enums);
    rvec_free(&r.consts);
    rvec_free(&r.statics);
    rvec_free(&r.fns);
    rvec_free(&r.closures);
    rvec_free(&r.dyn_traits);
    rvec_free(&r.dyn_impls);
    rvec_free(&r.locals);
    return ok;
}
