#ifndef MBLAZE_CLONE_H
#define MBLAZE_CLONE_H

#include "arena.h"
#include "ast.h"

#include <stddef.h>

typedef struct MbSubst {
    const MbStr *names;
    MbType *const *tys;
    size_t count;
} MbSubst;

MbType *mb_clone_type_subst(MbArena *arena, const MbType *ty, const MbSubst *s);
MbGenericParam *mb_clone_generics_subst(MbArena *arena, const MbGenericParam *params,
                                       size_t count, const MbSubst *s);
MbPat *mb_clone_pat_subst(MbArena *arena, const MbPat *pat, const MbSubst *s);
MbExpr *mb_clone_expr_subst(MbArena *arena, const MbExpr *e, const MbSubst *s);
MbStmt *mb_clone_stmt_subst(MbArena *arena, const MbStmt *st, const MbSubst *s);
MbItem *mb_clone_item_subst(MbArena *arena, const MbItem *it, const MbSubst *s);

void mb_mangle_type_into(MbStrBuf *sb, const MbType *ty);
MbStr mb_mangle_inst_name(MbArena *arena, MbStr base, MbType *const *args, size_t arg_count);

#endif /* MBLAZE_CLONE_H */
