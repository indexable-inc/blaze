#ifndef MBLAZE_MONO_H
#define MBLAZE_MONO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * mblaze Standalone ISO C99 Monomorphization, `using` Capability Desugaring,
 * and `dyn Trait` Vtable Generation Engine.
 *
 * Self-contained (depends only on the ISO C99 standard library) and designed
 * to interoperate cleanly with tools/mblaze/src/{ast,trait_solver,const_eval,emit_c99}.
 *
 * Architecture:
 *   1. Hash-consed type pool (`MbMonoTypeId`) + canonical substitution table (`MbMonoSubst`).
 *   2. Deterministic, collision-free, valid-C99 symbol mangling.
 *   3. Open-addressed deduplicated instantiation table + FIFO worklist queue.
 *   4. Value-dependency DAG layout solver (structs & tagged-union enums) that
 *      permits pointer/ref/slice indirection cycles while rejecting infinite
 *      value-type recursion (direct, mutual, and polymorphic growing cycles).
 *   5. Lexical `with` capability scope stack (`MbCapScopeStack`) + `using`
 *      capability parameter lowering (`__cap_<name>`) and multi-hop forwarding.
 *   6. `dyn Trait` fat-pointer (`MbDyn_<Trait>`), static `const` vtable
 *      (`MbVtable_<Trait>`), drop/method trampolines, and unsized coercion helpers.
 */

typedef uint32_t MbMonoTypeId;
typedef uint32_t MbMonoInstId;

#define MB_MONO_TYPE_NONE      ((MbMonoTypeId)0xFFFFFFFFu)
#define MB_MONO_INST_NONE      ((MbMonoInstId)0xFFFFFFFFu)

#define MB_MONO_DEFAULT_MAX_DEPTH  64u
#define MB_MONO_DEFAULT_MAX_INSTS  4096u

/* =========================================================================
 * Status & diagnostics
 * ========================================================================= */

typedef enum MbMonoStatus {
    MB_MONO_OK = 0,
    MB_MONO_ERR_INVALID_ARG,
    MB_MONO_ERR_OOM,
    MB_MONO_ERR_DUPLICATE_DEF,
    MB_MONO_ERR_UNKNOWN_DEF,
    MB_MONO_ERR_UNKNOWN_TRAIT,
    MB_MONO_ERR_ARITY_MISMATCH,
    MB_MONO_ERR_ARG_KIND_MISMATCH,
    MB_MONO_ERR_UNBOUND_PARAM,
    MB_MONO_ERR_INVALID_ARRAY_LEN,
    MB_MONO_ERR_INFINITE_VALUE_CYCLE,
    MB_MONO_ERR_RECURSION_LIMIT,
    MB_MONO_ERR_INST_LIMIT,
    MB_MONO_ERR_LAYOUT_OVERFLOW,
    MB_MONO_ERR_MISSING_CAPABILITY,
    MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH,
    MB_MONO_ERR_SCOPE_UNDERFLOW,
    MB_MONO_ERR_TRAIT_METHOD_MISMATCH
} MbMonoStatus;

typedef struct MbMonoDiag {
    MbMonoStatus status;
    char message[256];
} MbMonoDiag;

/* =========================================================================
 * Growable NUL-terminated string buffer (strict ISO C99)
 * ========================================================================= */

typedef struct MbMonoBuf {
    char *data;
    size_t len;
    size_t cap;
} MbMonoBuf;

void mb_mono_buf_init(MbMonoBuf *buf);
void mb_mono_buf_free(MbMonoBuf *buf);
void mb_mono_buf_clear(MbMonoBuf *buf);
bool mb_mono_buf_push_mem(MbMonoBuf *buf, const char *ptr, size_t len);
bool mb_mono_buf_push_cstr(MbMonoBuf *buf, const char *s);
bool mb_mono_buf_push_char(MbMonoBuf *buf, char c);
bool mb_mono_buf_push_u64(MbMonoBuf *buf, uint64_t val);
bool mb_mono_buf_push_i64(MbMonoBuf *buf, int64_t val);
const char *mb_mono_buf_cstr(const MbMonoBuf *buf);

/* =========================================================================
 * Type system & generic arguments
 * ========================================================================= */

typedef enum MbMonoPrim {
    MB_MPRIM_UNIT = 0,
    MB_MPRIM_BOOL,
    MB_MPRIM_U8,
    MB_MPRIM_U16,
    MB_MPRIM_U32,
    MB_MPRIM_U64,
    MB_MPRIM_U128,
    MB_MPRIM_USIZE,
    MB_MPRIM_I8,
    MB_MPRIM_I16,
    MB_MPRIM_I32,
    MB_MPRIM_I64,
    MB_MPRIM_I128,
    MB_MPRIM_ISIZE,
    MB_MPRIM_F32,
    MB_MPRIM_F64,
    MB_MPRIM_CHAR,
    MB_MPRIM_STR,
    MB_MPRIM_NEVER
} MbMonoPrim;

typedef enum MbMonoTypeKind {
    MB_MTY_PRIM = 0,
    MB_MTY_PARAM,
    MB_MTY_PTR,
    MB_MTY_REF,
    MB_MTY_SLICE,
    MB_MTY_ARRAY,
    MB_MTY_TUPLE,
    MB_MTY_ADT,
    MB_MTY_DYN_TRAIT,
    MB_MTY_FN_PTR,
    MB_MTY_OPAQUE_C
} MbMonoTypeKind;

typedef enum MbMonoGenericArgKind {
    MB_MGARG_TYPE = 0,
    MB_MGARG_CONST_VAL,
    MB_MGARG_CONST_PARAM
} MbMonoGenericArgKind;

typedef struct MbMonoGenericArg {
    MbMonoGenericArgKind kind;
    MbMonoTypeId ty;             /* MB_MGARG_TYPE */
    int64_t const_val;           /* MB_MGARG_CONST_VAL */
    const char *const_param;     /* MB_MGARG_CONST_PARAM */
} MbMonoGenericArg;

typedef struct MbMonoGenericParam {
    const char *name;
    bool is_const;
} MbMonoGenericParam;

typedef enum MbMonoSelfKind {
    MB_MSELF_NONE = 0,
    MB_MSELF_VALUE,
    MB_MSELF_REF,
    MB_MSELF_REF_MUT
} MbMonoSelfKind;

typedef struct MbMonoType {
    MbMonoTypeKind kind;
    MbMonoPrim prim;             /* MB_MTY_PRIM */
    bool is_mut;                 /* PTR, REF, SLICE, DYN_TRAIT */
    bool array_len_is_param;     /* MB_MTY_ARRAY */
    int64_t array_len;           /* MB_MTY_ARRAY (concrete) */
    char *module_path;           /* MB_MTY_ADT (optional, "" if none) */
    char *name;                  /* PARAM, ADT, DYN_TRAIT, OPAQUE_C, ARRAY const param */
    MbMonoTypeId inner;          /* PTR, REF, SLICE, ARRAY elem, FN_PTR ret */
    MbMonoTypeId *elems;         /* TUPLE elems, FN_PTR params */
    size_t elem_count;
    MbMonoGenericArg *args;      /* ADT generic args (owned strings copied) */
    size_t arg_count;
    uint64_t opaque_size;        /* MB_MTY_OPAQUE_C */
    uint64_t opaque_align;       /* MB_MTY_OPAQUE_C */
    uint32_t node_count;         /* structural AST size for cycle detection */
    uint64_t hash;               /* canonical 64-bit FNV-1a structural hash */
} MbMonoType;

/* =========================================================================
 * Canonical substitution table (`MbMonoSubst`)
 * ========================================================================= */

typedef struct MbSubstTypeEntry {
    char *name;
    MbMonoTypeId ty;
} MbSubstTypeEntry;

typedef struct MbSubstConstEntry {
    char *name;
    int64_t val;
} MbSubstConstEntry;

typedef struct MbMonoSubst {
    MbSubstTypeEntry *types;
    size_t type_count;
    size_t type_cap;
    MbSubstConstEntry *consts;
    size_t const_count;
    size_t const_cap;
} MbMonoSubst;

void mb_subst_init(MbMonoSubst *s);
void mb_subst_free(MbMonoSubst *s);
void mb_subst_clear(MbMonoSubst *s);
bool mb_subst_clone(const MbMonoSubst *src, MbMonoSubst *dst);
bool mb_subst_bind_type(MbMonoSubst *s, const char *param_name, MbMonoTypeId ty);
bool mb_subst_bind_const(MbMonoSubst *s, const char *param_name, int64_t val);
bool mb_subst_lookup_type(const MbMonoSubst *s, const char *param_name, MbMonoTypeId *out_ty);
bool mb_subst_lookup_const(const MbMonoSubst *s, const char *param_name, int64_t *out_val);

/* =========================================================================
 * `using` Capability Desugaring & Lexical `with` Scope Stack
 * ========================================================================= */

typedef struct MbMonoCapParam {
    const char *name;            /* e.g. "alloc", "clock", "caller" */
    const char *cap_type;        /* e.g. "Alloc", "Alloc<'_>", "Clock", "Location" */
    const char *c_type;          /* optional override; if NULL/empty derived as mblaze_<lower>_t */
    bool is_const;               /* emit `const mblaze_*_t *` if true */
} MbMonoCapParam;

typedef struct MbCapBinding {
    char *cap_name;              /* e.g. "alloc" */
    char *cap_type;              /* normalized e.g. "Alloc" */
    char *c_expr;                /* C expression e.g. "__cap_alloc", "local_arena" */
    bool take_addr;              /* true -> pass `&<c_expr>`, false -> pass `<c_expr>` */
    size_t scope_depth;
} MbCapBinding;

typedef struct MbCapScopeStack {
    MbCapBinding *bindings;
    size_t count;
    size_t cap;
    size_t depth;
} MbCapScopeStack;

void mb_cap_stack_init(MbCapScopeStack *st);
void mb_cap_stack_free(MbCapScopeStack *st);
void mb_cap_stack_clear(MbCapScopeStack *st);
void mb_cap_stack_push_scope(MbCapScopeStack *st);
MbMonoStatus mb_cap_stack_pop_scope(MbCapScopeStack *st);
size_t mb_cap_stack_depth(const MbCapScopeStack *st);
bool mb_cap_stack_bind(
    MbCapScopeStack *st,
    const char *cap_name,
    const char *cap_type,
    const char *c_expr,
    bool take_addr
);
bool mb_cap_stack_resolve(
    const MbCapScopeStack *st,
    const char *cap_name,
    const char *expected_cap_type,
    MbCapBinding *out_binding,
    bool *out_type_mismatch
);

/* Format C99 capability base type name (e.g. "Alloc<'_>" -> "mblaze_alloc_t"). */
bool mb_mono_cap_c_type(const char *cap_type, const char *explicit_c_type, MbMonoBuf *out);
/* Format hidden C99 capability parameter identifier ("alloc" -> "__cap_alloc"). */
bool mb_mono_cap_param_name(const char *cap_name, MbMonoBuf *out);

/* =========================================================================
 * Generic Item Definitions (Structs, Enums, Functions, Traits, Dyn Impls)
 * ========================================================================= */

typedef struct MbMonoFieldDef {
    const char *name;
    MbMonoTypeId ty;
} MbMonoFieldDef;

typedef struct MbMonoStructDef {
    const char *module_path;     /* optional (NULL or "" for root) */
    const char *name;
    const MbMonoGenericParam *generics;
    size_t generic_count;
    const MbMonoFieldDef *fields;
    size_t field_count;
    uint64_t explicit_align;     /* 0 = natural alignment; otherwise power of 2 */
} MbMonoStructDef;

typedef struct MbMonoVariantDef {
    const char *name;
    uint32_t discriminant;
    const MbMonoFieldDef *fields;
    size_t field_count;
} MbMonoVariantDef;

typedef struct MbMonoEnumDef {
    const char *module_path;
    const char *name;
    const MbMonoGenericParam *generics;
    size_t generic_count;
    const MbMonoVariantDef *variants;
    size_t variant_count;
} MbMonoEnumDef;

typedef struct MbMonoParamDef {
    const char *name;
    MbMonoTypeId ty;
} MbMonoParamDef;

typedef enum MbMonoBodyOpKind {
    MB_BOP_WITH_BEGIN = 0,       /* enter lexical `with cap_name = c_expr {` */
    MB_BOP_WITH_END,             /* leave lexical `}` */
    MB_BOP_CALL,                 /* call a (possibly generic) fn or method */
    MB_BOP_USE_TYPE,             /* materialize a (possibly generic) concrete type */
    MB_BOP_COERCE_DYN            /* unsized coercion `&ConcreteType` -> `dyn Trait` */
} MbMonoBodyOpKind;

typedef struct MbMonoBodyOp {
    MbMonoBodyOpKind kind;
    /* MB_BOP_WITH_BEGIN */
    const char *cap_name;
    const char *cap_type;
    const char *cap_c_expr;
    bool cap_take_addr;
    /* MB_BOP_CALL */
    const char *callee_module;
    const char *callee_owner;    /* optional owner type name for method calls */
    const char *callee_name;
    const MbMonoGenericArg *callee_args;
    size_t callee_arg_count;
    const char *call_args_c;     /* optional explicit C99 arg list text for emission */
    /* MB_BOP_USE_TYPE / MB_BOP_COERCE_DYN */
    MbMonoTypeId target_ty;
    const char *trait_name;      /* MB_BOP_COERCE_DYN */
} MbMonoBodyOp;

typedef struct MbMonoFnDef {
    const char *module_path;
    const char *owner_type;      /* optional: struct/enum base name for methods */
    const char *name;
    const MbMonoGenericParam *owner_generics;
    size_t owner_generic_count;
    const MbMonoGenericParam *fn_generics;
    size_t fn_generic_count;
    MbMonoSelfKind self_kind;
    MbMonoTypeId self_ty;        /* optional; if MB_MONO_TYPE_NONE and owner_type set, auto-built */
    const MbMonoParamDef *params;
    size_t param_count;
    MbMonoTypeId ret_ty;
    const MbMonoCapParam *using_caps;
    size_t using_cap_count;
    const MbMonoBodyOp *body_ops;
    size_t body_op_count;
} MbMonoFnDef;

typedef struct MbMonoTraitMethodDef {
    const char *name;
    MbMonoSelfKind self_kind;
    const MbMonoParamDef *params;
    size_t param_count;
    MbMonoTypeId ret_ty;
    const MbMonoCapParam *using_caps;
    size_t using_cap_count;
} MbMonoTraitMethodDef;

typedef struct MbMonoTraitDef {
    const char *name;
    const MbMonoTraitMethodDef *methods;
    size_t method_count;
} MbMonoTraitDef;

typedef struct MbMonoDynImplDef {
    const char *trait_name;
    MbMonoTypeId concrete_ty;
    const char *drop_fn_c_name;  /* optional; NULL/"" emits safe no-op drop trampoline */
    const char *const *method_c_names; /* 1-to-1 with trait's methods[] */
    size_t method_count;
} MbMonoDynImplDef;

/* =========================================================================
 * Instantiated & Lowered Output Records
 * ========================================================================= */

typedef enum MbMonoInstKind {
    MB_INST_STRUCT = 0,
    MB_INST_ENUM,
    MB_INST_FN,
    MB_INST_DYN_VTABLE
} MbMonoInstKind;

typedef struct MbMonoFieldLayout {
    char *name;
    MbMonoTypeId ty;
    uint64_t offset;
    uint64_t size;
    uint64_t align;
} MbMonoFieldLayout;

typedef struct MbMonoVariantLayout {
    char *name;
    uint32_t discriminant;
    MbMonoFieldLayout *fields;
    size_t field_count;
    uint64_t size;
    uint64_t align;
} MbMonoVariantLayout;

typedef struct MbMonoTypeLayout {
    uint64_t size;
    uint64_t align;
    uint64_t tag_size;           /* enum tag size in bytes (0 for structs) */
    uint64_t payload_offset;     /* enum payload union offset (0 for structs) */
    uint64_t payload_size;
    uint64_t payload_align;
    bool has_payload;
} MbMonoTypeLayout;

typedef struct MbMonoLoweredCapParam {
    char *cap_name;
    char *cap_type;
    char *c_type;                /* e.g. "mblaze_alloc_t" */
    char *c_param_name;          /* e.g. "__cap_alloc" */
    bool is_const;
} MbMonoLoweredCapParam;

typedef struct MbMonoLoweredCall {
    MbMonoInstId callee_inst;
    char *callee_c_name;
    char *explicit_args_c;
    char **cap_arg_exprs;        /* e.g. "__cap_alloc", "&local_arena" */
    size_t cap_arg_count;
} MbMonoLoweredCall;

typedef struct MbMonoInst {
    MbMonoInstId id;
    MbMonoInstKind kind;
    char *canonical_key;         /* exact structural dedup key */
    char *c_symbol;              /* deterministic, collision-free valid C99 symbol */
    size_t def_idx;              /* index in structs / enums / fns / dyn_impls */

    /* Concrete type / args */
    MbMonoTypeId self_ty;        /* concrete struct/enum/method-self/dyn-concrete type */
    MbMonoGenericArg *args;      /* concrete generic args */
    size_t arg_count;

    /* Struct / Enum concrete fields & computed layout */
    MbMonoTypeLayout layout;
    bool layout_computed;
    MbMonoFieldLayout *fields;
    size_t field_count;
    MbMonoVariantLayout *variants;
    size_t variant_count;

    /* Function lowered signature & call records */
    MbMonoSelfKind self_kind;
    MbMonoFieldLayout *fn_params; /* reuses name/ty; offset/size/align unused */
    size_t fn_param_count;
    MbMonoTypeId ret_ty;
    MbMonoLoweredCapParam *cap_params;
    size_t cap_param_count;
    MbMonoLoweredCall *calls;
    size_t call_count;

    /* Dyn vtable metadata */
    size_t trait_idx;
    char *vtable_c_name;         /* mb_vtable_<Trait>__<Concrete> */
    char *coerce_c_name;         /* mb_coerce_<Concrete>_to_dyn_<Trait> */
    char *drop_tramp_c_name;     /* mb_drop_tramp_<Trait>__<Concrete> */

    bool processed;
} MbMonoInst;

/* =========================================================================
 * Monomorphizer Context (`MbMonoCtx`)
 * ========================================================================= */

typedef struct MbMonoCtx MbMonoCtx;

MbMonoCtx *mb_mono_ctx_new(void);
void mb_mono_ctx_free(MbMonoCtx *ctx);

void mb_mono_ctx_set_ptr_layout(MbMonoCtx *ctx, uint64_t ptr_size, uint64_t ptr_align);
void mb_mono_ctx_set_limits(MbMonoCtx *ctx, uint32_t max_depth, uint32_t max_insts);
const MbMonoDiag *mb_mono_last_error(const MbMonoCtx *ctx);
const char *mb_mono_status_name(MbMonoStatus status);

/* ---- Hash-consed type constructors ---- */
MbMonoGenericArg mb_mono_garg_type(MbMonoTypeId ty);
MbMonoGenericArg mb_mono_garg_const(int64_t val);
MbMonoGenericArg mb_mono_garg_const_param(const char *param_name);

MbMonoTypeId mb_mono_ty_prim(MbMonoCtx *ctx, MbMonoPrim prim);
MbMonoTypeId mb_mono_ty_param(MbMonoCtx *ctx, const char *name);
MbMonoTypeId mb_mono_ty_ptr(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId inner);
MbMonoTypeId mb_mono_ty_ref(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId inner);
MbMonoTypeId mb_mono_ty_slice(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId elem);
MbMonoTypeId mb_mono_ty_array(MbMonoCtx *ctx, MbMonoTypeId elem, int64_t len);
MbMonoTypeId mb_mono_ty_array_const_param(MbMonoCtx *ctx, MbMonoTypeId elem, const char *const_param);
MbMonoTypeId mb_mono_ty_tuple(MbMonoCtx *ctx, const MbMonoTypeId *elems, size_t elem_count);
MbMonoTypeId mb_mono_ty_adt(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count
);
MbMonoTypeId mb_mono_ty_dyn(MbMonoCtx *ctx, const char *trait_name, bool is_mut);
MbMonoTypeId mb_mono_ty_fn_ptr(
    MbMonoCtx *ctx,
    const MbMonoTypeId *params,
    size_t param_count,
    MbMonoTypeId ret_ty
);
MbMonoTypeId mb_mono_ty_opaque_c(
    MbMonoCtx *ctx,
    const char *c_name,
    uint64_t size,
    uint64_t align
);

const MbMonoType *mb_mono_get_type(const MbMonoCtx *ctx, MbMonoTypeId id);
uint32_t mb_mono_type_node_count(const MbMonoCtx *ctx, MbMonoTypeId id);

/* ---- Substitution ---- */
MbMonoStatus mb_mono_build_subst(
    MbMonoCtx *ctx,
    const MbMonoGenericParam *params,
    size_t param_count,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoSubst *out_subst
);
MbMonoStatus mb_mono_subst_type(
    MbMonoCtx *ctx,
    MbMonoTypeId ty,
    const MbMonoSubst *subst,
    MbMonoTypeId *out_ty
);

/* ---- Definition Registration ---- */
MbMonoStatus mb_mono_register_struct(MbMonoCtx *ctx, const MbMonoStructDef *def);
MbMonoStatus mb_mono_register_enum(MbMonoCtx *ctx, const MbMonoEnumDef *def);
MbMonoStatus mb_mono_register_fn(MbMonoCtx *ctx, const MbMonoFnDef *def);
MbMonoStatus mb_mono_register_trait(MbMonoCtx *ctx, const MbMonoTraitDef *def);
MbMonoStatus mb_mono_register_dyn_impl(MbMonoCtx *ctx, const MbMonoDynImplDef *def);

/* ---- Instantiation Requests & Worklist ---- */
MbMonoStatus mb_mono_request_struct(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
);
MbMonoStatus mb_mono_request_enum(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
);
MbMonoStatus mb_mono_request_fn(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *owner_type,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
);
MbMonoStatus mb_mono_request_dyn_vtable(
    MbMonoCtx *ctx,
    const char *trait_name,
    MbMonoTypeId concrete_ty,
    MbMonoInstId *out_id
);

/* Drain FIFO worklist: transitive mono, layout + cycle checks, capability lowering, vtables. */
MbMonoStatus mb_mono_run_worklist(MbMonoCtx *ctx);

/* ---- Mangling, Layout & Query Helpers ---- */
bool mb_mono_is_valid_c99_ident(const char *s);
bool mb_mono_mangle_type(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoBuf *out);
bool mb_mono_mangle_adt(
    const MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoBuf *out
);
bool mb_mono_mangle_fn(
    const MbMonoCtx *ctx,
    const char *module_path,
    const char *owner_type,
    const MbMonoGenericArg *owner_args,
    size_t owner_arg_count,
    const char *fn_name,
    const MbMonoGenericArg *fn_args,
    size_t fn_arg_count,
    MbMonoBuf *out
);

size_t mb_mono_inst_count(const MbMonoCtx *ctx);
const MbMonoInst *mb_mono_get_inst(const MbMonoCtx *ctx, MbMonoInstId id);
const MbMonoInst *mb_mono_find_inst_by_symbol(const MbMonoCtx *ctx, const char *c_symbol);

/* ---- Deterministic Strict ISO C99 Emission ---- */
MbMonoStatus mb_mono_emit_c99(const MbMonoCtx *ctx, MbMonoBuf *out);

#endif /* MBLAZE_MONO_H */
