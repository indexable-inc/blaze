#ifndef MBLAZE_TRAIT_SOLVER_H
#define MBLAZE_TRAIT_SOLVER_H

#include "arena.h"
#include "ast.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/*
 * mblaze ISO C99 Trait, Method Inference & Auto-Deref Solver
 *
 * Self-contained Hindley-Milner unification engine, Rust-order method probe
 * (inherent -> auto-ref -> auto-deref -> unsized coercion -> in-scope traits
 * -> blanket impls), trait obligation solver (concrete, generic, blanket,
 * supertraits, ParamEnv assumptions), and associated type projection engine
 * with transactional snapshots, depth limits, cycle detection, and ambiguity
 * reporting.
 */

typedef uint32_t MbTyId;
typedef uint32_t MbTyVar;

#define MB_TY_ID_NONE          ((MbTyId)0xFFFFFFFFu)
#define MB_TY_VAR_NONE         ((MbTyVar)0xFFFFFFFFu)
#define MB_TS_DEFAULT_MAX_DEPTH 64u
#define MB_TS_MAX_DEREF_STEPS   32u

typedef enum MbTyVarKind {
    MB_TVK_GENERAL = 0, /* Unrestricted type variable */
    MB_TVK_INT,         /* Integer literal variable (unifies with int prims) */
    MB_TVK_CONST        /* Const generic variable (unifies with const values) */
} MbTyVarKind;

typedef enum MbTsTypeKind {
    MB_TS_TY_PRIM = 0,
    MB_TS_TY_VAR,
    MB_TS_TY_PARAM,
    MB_TS_TY_CONST_VAL,
    MB_TS_TY_CONST_PARAM,
    MB_TS_TY_REF,
    MB_TS_TY_RAW_PTR,
    MB_TS_TY_SLICE,
    MB_TS_TY_ARRAY,
    MB_TS_TY_TUPLE,
    MB_TS_TY_ADT,
    MB_TS_TY_FN_PTR,
    MB_TS_TY_PROJ
} MbTsTypeKind;

typedef struct MbTsType {
    MbTsTypeKind kind;
    MbPrimKind prim;        /* MB_TS_TY_PRIM, MB_TS_TY_CONST_VAL type */
    MbTyVar var;            /* MB_TS_TY_VAR */
    uint32_t param_idx;     /* MB_TS_TY_PARAM, MB_TS_TY_CONST_PARAM */
    MbStr name;             /* MB_TS_TY_PARAM, MB_TS_TY_CONST_PARAM, MB_TS_TY_ADT, MB_TS_TY_PROJ (trait) */
    MbStr assoc_name;       /* MB_TS_TY_PROJ (associated type name) */
    bool is_mut;            /* MB_TS_TY_REF, MB_TS_TY_RAW_PTR */
    MbTyId inner;           /* REF/RAW_PTR target, SLICE/ARRAY elem, FN_PTR ret, PROJ self_ty */
    MbTyId array_len;       /* MB_TS_TY_ARRAY length (CONST_VAL / CONST_PARAM / CONST VAR) */
    uint64_t const_u64;     /* MB_TS_TY_CONST_VAL payload */
    MbTyId *args;           /* TUPLE elems, ADT args, FN_PTR params, PROJ trait_args */
    size_t arg_count;
} MbTsType;

typedef struct MbTsGenericParam {
    uint32_t idx;
    bool is_const;
    MbStr name;
} MbTsGenericParam;

typedef struct MbTsTraitRef {
    MbTyId self_ty;
    MbStr trait_name;
    MbTyId *trait_args;
    size_t trait_arg_count;
} MbTsTraitRef;

typedef enum MbTsWhereKind {
    MB_PRED_TRAIT = 0,
    MB_PRED_ASSOC_EQ
} MbTsWhereKind;

typedef struct MbTsWherePred {
    MbTsWhereKind kind;
    MbTsTraitRef trait_ref; /* MB_PRED_TRAIT */
    MbTyId proj_ty;         /* MB_PRED_ASSOC_EQ (must be MB_TS_TY_PROJ) */
    MbTyId eq_ty;           /* MB_PRED_ASSOC_EQ right-hand side */
} MbTsWherePred;

typedef struct MbTsAssocBinding {
    MbStr name;
    MbTyId ty;
} MbTsAssocBinding;

typedef struct MbTsMethodSig {
    MbStr name;
    MbSelfKind self_kind;
    MbTsGenericParam *generics;
    size_t generic_count;
    MbTyId *param_tys;
    size_t param_count;
    MbTyId ret_ty;
    MbTsWherePred *where_preds;
    size_t where_count;
    int32_t ast_fn_idx;
    bool is_default;
} MbTsMethodSig;

/*
 * Trait definition.
 * Generic parameter convention for trait declarations:
 *   param_idx == 0 is always `Self`.
 *   param_idx == 1..trait_param_count are the trait's type/const parameters.
 */
typedef struct MbTsTraitDef {
    MbStr name;
    uint32_t trait_param_count;
    MbTsTraitRef *supertraits;
    size_t supertrait_count;
    MbStr *assoc_names;
    size_t assoc_count;
    MbTsAssocBinding *default_assocs;
    size_t default_assoc_count;
    MbTsMethodSig *methods;
    size_t method_count;
} MbTsTraitDef;

typedef struct MbTsInherentImpl {
    int32_t impl_id;
    MbTsGenericParam *generics;
    size_t generic_count;
    MbTyId target_ty;
    MbTsWherePred *where_preds;
    size_t where_count;
    MbTsMethodSig *methods;
    size_t method_count;
} MbTsInherentImpl;

typedef struct MbTsTraitImpl {
    int32_t impl_id;
    MbTsGenericParam *generics;
    size_t generic_count;
    MbStr trait_name;
    MbTyId *trait_args;
    size_t trait_arg_count;
    MbTyId target_ty;
    bool is_blanket;
    bool is_default;
    size_t specificity;
    MbTsWherePred *where_preds;
    size_t where_count;
    MbTsAssocBinding *assocs;
    size_t assoc_count;
    MbTsMethodSig *methods;
    size_t method_count;
} MbTsTraitImpl;

typedef enum MbUnifyStatus {
    MB_UNIFY_OK = 0,
    MB_UNIFY_ERR_MISMATCH,
    MB_UNIFY_ERR_OCCURS,
    MB_UNIFY_ERR_KIND,
    MB_UNIFY_ERR_CYCLE,
    MB_UNIFY_ERR_OVERFLOW
} MbUnifyStatus;

typedef enum MbSolveStatus {
    MB_SOLVE_OK = 0,
    MB_SOLVE_NO_IMPL,
    MB_SOLVE_AMBIGUOUS,
    MB_SOLVE_CYCLE,
    MB_SOLVE_OVERFLOW,
    MB_SOLVE_SUPER_MISSING
} MbSolveStatus;

typedef enum MbAutoRefKind {
    MB_AUTOREF_NONE = 0,
    MB_AUTOREF_REF,
    MB_AUTOREF_REF_MUT
} MbAutoRefKind;

typedef enum MbMethodStatus {
    MB_METHOD_OK = 0,
    MB_METHOD_ERR_NOT_FOUND,
    MB_METHOD_ERR_AMBIGUOUS,
    MB_METHOD_ERR_ARG_COUNT,
    MB_METHOD_ERR_ARG_TYPE,
    MB_METHOD_ERR_OBLIGATION,
    MB_METHOD_ERR_DEREF_CYCLE,
    MB_METHOD_ERR_OVERFLOW
} MbMethodStatus;

typedef struct MbTsSnapshot {
    size_t undo_len;
    size_t var_count;
    uint32_t depth;
} MbTsSnapshot;

typedef struct MbTsObligationResult {
    MbSolveStatus status;
    int32_t matched_impl_id;    /* -1 if proved via ParamEnv assumption */
    bool from_assumption;
    bool via_blanket;
    size_t candidate_count;     /* > 1 on MB_SOLVE_AMBIGUOUS */
} MbTsObligationResult;

typedef struct MbTsProjResult {
    MbSolveStatus status;
    MbTyId resolved_ty;
    int32_t matched_impl_id;
    size_t candidate_count;
} MbTsProjResult;

typedef struct MbTsMethodQuery {
    MbTyId recv_ty;
    MbStr method_name;
    const MbTyId *explicit_type_args; /* Optional turbofish args for method generics */
    size_t explicit_type_arg_count;
    const MbTyId *arg_tys;            /* Explicit call arguments (excluding self) */
    size_t arg_count;
    MbTyId expected_ret_ty;           /* Optional (MB_TY_ID_NONE if unconstrained) */
    const MbStr *in_scope_traits;     /* Ignored if all_traits_in_scope is true */
    size_t in_scope_trait_count;
    bool all_traits_in_scope;
} MbTsMethodQuery;

typedef struct MbTsMethodResult {
    MbMethodStatus status;
    MbSolveStatus failed_obligation_status;
    MbUnifyStatus failed_unify_status;
    bool is_trait_method;
    bool via_blanket;
    MbStr trait_name;
    int32_t impl_id;
    size_t method_idx;
    int32_t ast_fn_idx;
    uint32_t deref_steps;
    bool unsized_array_coercion;
    MbAutoRefKind autoref;
    MbSelfKind resolved_self_kind;
    MbTyId matched_recv_ty;
    MbTyId ret_ty;
    MbTyId deref_chain[MB_TS_MAX_DEREF_STEPS + 2u];
    size_t deref_chain_len;
} MbTsMethodResult;

/* Internal union-find / stack structures (exposed for stack-allocated MbTraitSolver) */
typedef struct MbTsTyVarEntry {
    MbTyVar parent;
    uint32_t rank;
    MbTyVarKind kind;
    MbTyId bound_ty;
} MbTsTyVarEntry;

typedef struct MbTsUndoEntry {
    MbTyVar var;
    MbTyVar prev_parent;
    uint32_t prev_rank;
    MbTyVarKind prev_kind;
    MbTyId prev_bound_ty;
} MbTsUndoEntry;

typedef struct MbTsActiveGoal {
    bool is_proj;
    MbTyId self_ty;
    MbStr trait_name;
    MbTyId *trait_args;
    size_t trait_arg_count;
    MbStr assoc_name;
} MbTsActiveGoal;

typedef struct MbTsMethodIndex {
    size_t *heads;
    size_t bucket_count;
    struct MbTsMethodLink *links;
} MbTsMethodIndex;

typedef struct MbTraitSolver {
    MbArena *arena;
    uint32_t max_depth;
    uint32_t snapshot_depth;

    /* Type pool */
    MbTsType *types;
    size_t type_count;
    size_t type_cap;

    /* Union-find type variable table */
    MbTsTyVarEntry *vars;
    size_t var_count;
    size_t var_cap;

    /* Transactional rollback trail */
    MbTsUndoEntry *undo;
    size_t undo_len;
    size_t undo_cap;

    /* Registered traits, impls, and local ParamEnv assumptions */
    MbTsTraitDef *traits;
    size_t trait_count;
    size_t trait_cap;
    struct MbTsTraitSlot *trait_index;
    size_t trait_index_cap;

    MbTsInherentImpl *inherent_impls;
    size_t inherent_impl_count;
    size_t inherent_impl_cap;

    MbTsTraitImpl *trait_impls;
    size_t trait_impl_count;
    size_t trait_impl_cap;

    MbTsMethodIndex inherent_methods;
    MbTsMethodIndex trait_methods;

    MbTsWherePred *assumptions;
    size_t assumption_count;
    size_t assumption_cap;

    /* Active recursion stack for cycle & depth detection */
    MbTsActiveGoal *active_goals;
    size_t active_goal_count;
    size_t active_goal_cap;

    /* Registration-ordered impl chains keyed by trait name and arity. */
    struct MbTsImplSlot *impl_index;
    size_t impl_index_cap;
    size_t *impl_next;
} MbTraitSolver;

/* ---- Lifecycle ---- */
void mb_ts_init(MbTraitSolver *s, MbArena *arena);
void mb_ts_free(MbTraitSolver *s);
void mb_ts_set_max_depth(MbTraitSolver *s, uint32_t max_depth);

/* ---- Type Constructors ---- */
MbTyId mb_ts_ty_prim(MbTraitSolver *s, MbPrimKind prim);
MbTyId mb_ts_ty_var(MbTraitSolver *s, MbTyVarKind kind, MbTyVar *out_var);
MbTyId mb_ts_ty_param(MbTraitSolver *s, uint32_t param_idx, MbStr name);
MbTyId mb_ts_ty_const_val(MbTraitSolver *s, MbPrimKind prim, uint64_t val);
MbTyId mb_ts_ty_const_param(MbTraitSolver *s, uint32_t param_idx, MbStr name);
MbTyId mb_ts_ty_ref(MbTraitSolver *s, bool is_mut, MbTyId inner);
MbTyId mb_ts_ty_raw_ptr(MbTraitSolver *s, bool is_mut, MbTyId inner);
MbTyId mb_ts_ty_slice(MbTraitSolver *s, MbTyId elem);
MbTyId mb_ts_ty_array(MbTraitSolver *s, MbTyId elem, MbTyId len);
MbTyId mb_ts_ty_tuple(MbTraitSolver *s, const MbTyId *elems, size_t elem_count);
MbTyId mb_ts_ty_adt(MbTraitSolver *s, MbStr name, const MbTyId *args, size_t arg_count);
MbTyId mb_ts_ty_fn_ptr(MbTraitSolver *s, const MbTyId *params, size_t param_count, MbTyId ret);
MbTyId mb_ts_ty_proj(
    MbTraitSolver *s,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name
);

const MbTsType *mb_ts_get_type(const MbTraitSolver *s, MbTyId id);

/* ---- Transactional Snapshots & Unification ---- */
MbTsSnapshot mb_ts_snapshot(MbTraitSolver *s);
void mb_ts_rollback(MbTraitSolver *s, MbTsSnapshot snap);
void mb_ts_commit(MbTraitSolver *s, MbTsSnapshot snap);

MbTyVar mb_ts_find_var(MbTraitSolver *s, MbTyVar v);
MbTyId mb_ts_resolve_shallow(MbTraitSolver *s, MbTyId ty);
MbTyId mb_ts_deep_resolve(MbTraitSolver *s, MbTyId ty);
MbSolveStatus mb_ts_normalize(MbTraitSolver *s, MbTyId ty, MbTyId *out_ty);

MbUnifyStatus mb_ts_unify(MbTraitSolver *s, MbTyId a, MbTyId b);
bool mb_ts_type_eq(MbTraitSolver *s, MbTyId a, MbTyId b);

/* ---- Registry Builders ---- */
size_t mb_ts_add_trait(MbTraitSolver *s, const MbTsTraitDef *def);
int32_t mb_ts_add_inherent_impl(MbTraitSolver *s, const MbTsInherentImpl *impl);
int32_t mb_ts_add_trait_impl(MbTraitSolver *s, const MbTsTraitImpl *impl);
void mb_ts_add_slice_index_impls(MbTraitSolver *s);
void mb_ts_add_assumption(MbTraitSolver *s, const MbTsWherePred *pred);
void mb_ts_clear_assumptions(MbTraitSolver *s);

/* ---- Core Solvers ---- */
MbSolveStatus mb_solve_obligation(
    MbTraitSolver *s,
    const MbTsTraitRef *obligation,
    MbTsObligationResult *out_res
);

MbSolveStatus mb_project_assoc(
    MbTraitSolver *s,
    MbTyId self_ty,
    MbStr trait_name,
    const MbTyId *trait_args,
    size_t trait_arg_count,
    MbStr assoc_name,
    MbTsProjResult *out_res
);

MbMethodStatus mb_resolve_method_call(
    MbTraitSolver *s,
    const MbTsMethodQuery *query,
    MbTsMethodResult *out_res
);

/* Resolve an inherent associated function call such as `Vec::new()` or `Option::Some(v)`. */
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
);

/* ---- AST Integration & Diagnostics ---- */
MbTyId mb_ts_from_ast_type(
    MbTraitSolver *s,
    const MbType *ast_ty,
    const MbTsGenericParam *scope_params,
    size_t scope_param_count
);

MbType *mb_ts_to_ast_type(MbTraitSolver *s, MbArena *arena, MbTyId ty);

void mb_ts_format_type(MbTraitSolver *s, MbTyId ty, MbStrBuf *out);
const char *mb_unify_status_name(MbUnifyStatus st);
const char *mb_solve_status_name(MbSolveStatus st);
const char *mb_method_status_name(MbMethodStatus st);

#endif /* MBLAZE_TRAIT_SOLVER_H */
