#ifndef MBLAZE_RESOLVE_H
#define MBLAZE_RESOLVE_H

#include "arena.h"
#include "ast.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct MbDynTraitRec {
    MbStr name;
    MbItem *trait_item;
    int32_t trait_idx;
    MbType *const *type_args;
    size_t type_arg_count;
    MbType **assoc_args;
    size_t assoc_count;
} MbDynTraitRec;

typedef struct MbDynImplRec {
    int32_t dyn_trait_idx;
    MbType *concrete_ty;
    MbStr concrete_c_name;
    int32_t *method_fn_idxs;
    size_t method_count;
} MbDynImplRec;

typedef struct MbResolvedProgram {
    MbModule *mod;
    MbItem **structs;
    size_t struct_count;
    MbItem **enums;
    size_t enum_count;
    MbItem **consts;
    size_t const_count;
    MbItem **statics;
    size_t static_count;
    MbItem **fns;
    size_t fn_count;
    MbDynTraitRec *dyn_traits;
    size_t dyn_trait_count;
    MbDynImplRec *dyn_impls;
    size_t dyn_impl_count;
    int32_t main_fn_idx;
    MbReflectType *reflect_types;
    size_t reflect_type_count;
} MbResolvedProgram;

bool mb_prim_is_int(MbPrimKind p);
bool mb_prim_is_signed(MbPrimKind p);
bool mb_prim_is_unsigned(MbPrimKind p);
bool mb_type_is_unit(const MbType *ty);
typedef enum { PAT_BORROWS, PAT_MOVES } MbPatUse;
bool mb_pat_has_use(const MbPat *pat, MbPatUse use);
MbSelfKind mb_iter_consumer_self(MbStr method);
bool mb_method_borrows_receiver(const MbExpr *e, const MbItem *fn);
bool mb_type_eq(const MbType *a, const MbType *b);

bool mb_resolve_module(
    MbArena *arena,
    MbModule *mod,
    MbResolvedProgram *out_prog,
    FILE *err_out
);

#endif /* MBLAZE_RESOLVE_H */
