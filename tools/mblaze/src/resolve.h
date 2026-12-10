#ifndef MBLAZE_RESOLVE_H
#define MBLAZE_RESOLVE_H

#include "arena.h"
#include "ast.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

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
    int32_t main_fn_idx;
} MbResolvedProgram;

bool mb_prim_is_int(MbPrimKind p);
bool mb_prim_is_signed(MbPrimKind p);
bool mb_prim_is_unsigned(MbPrimKind p);
bool mb_type_is_unit(const MbType *ty);
bool mb_type_eq(const MbType *a, const MbType *b);

bool mb_resolve_module(
    MbArena *arena,
    MbModule *mod,
    MbResolvedProgram *out_prog,
    FILE *err_out
);

#endif /* MBLAZE_RESOLVE_H */
