#ifndef MBLAZE_CONST_EVAL_H
#define MBLAZE_CONST_EVAL_H

#include "arena.h"
#include "ast.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* =========================================================================
 * 128-bit exact two's-complement integer pairs (pure ISO C99, zero UB)
 * ========================================================================= */

typedef struct MbU128 {
    uint64_t hi;
    uint64_t lo;
} MbU128;

typedef struct MbI128 {
    uint64_t hi; /* two's-complement high 64 bits; sign bit is bit 63 of hi */
    uint64_t lo;
} MbI128;

/* =========================================================================
 * Compile-time values (MbConstVal)
 * ========================================================================= */

typedef enum MbConstValKind {
    MB_CVAL_UNIT = 0,
    MB_CVAL_BOOL,
    MB_CVAL_I64,
    MB_CVAL_U64,
    MB_CVAL_I128,
    MB_CVAL_U128,
    MB_CVAL_CHAR,
    MB_CVAL_STR,
    MB_CVAL_ARRAY,
    MB_CVAL_STRUCT,
    MB_CVAL_ENUM,
    MB_CVAL_BYTES,
    MB_CVAL_MUT_SLICE,
    MB_CVAL_MUT_REF
} MbConstValKind;

typedef struct MbConstVal MbConstVal;

typedef struct MbConstMutRef {
    MbConstVal *ptr;
    size_t local_idx;
} MbConstMutRef;

typedef struct MbConstField {
    MbStr name;
    MbConstVal *val;
} MbConstField;

typedef struct MbConstArrayVal {
    MbConstVal *elems;
    size_t len;
} MbConstArrayVal;

typedef struct MbConstStructVal {
    MbStr type_name;
    MbConstField *fields;
    size_t field_count;
    bool is_tuple;
} MbConstStructVal;

typedef struct MbConstEnumVal {
    MbStr enum_name;
    MbStr variant_name;
    int32_t variant_idx;
    MbConstVal *tuple_vals;
    size_t tuple_count;
    MbConstField *fields;
    size_t field_count;
} MbConstEnumVal;

struct MbConstVal {
    MbConstValKind kind;
    MbPrimKind int_prim; /* MB_PRIM_NONE = unsuffixed; or exact width prim */
    union {
        bool b;
        int64_t i64;
        uint64_t u64;
        MbI128 i128;
        MbU128 u128;
        uint32_t ch;
        MbStr str;
        MbConstArrayVal arr;
        MbConstMutRef mut_ref;
        MbConstStructVal st;
        MbConstEnumVal en;
    } v;
};

/* =========================================================================
 * Diagnostics & arithmetic mode
 * ========================================================================= */

typedef enum MbConstErrKind {
    MB_CERR_NONE = 0,
    MB_CERR_FUEL_EXHAUSTED,
    MB_CERR_RECURSION_LIMIT,
    MB_CERR_DIV_BY_ZERO,
    MB_CERR_OVERFLOW,
    MB_CERR_SHIFT_OVERFLOW,
    MB_CERR_TYPE_MISMATCH,
    MB_CERR_UNKNOWN_IDENT,
    MB_CERR_UNKNOWN_FN,
    MB_CERR_UNKNOWN_LAYOUT,
    MB_CERR_UNKNOWN_FIELD,
    MB_CERR_INDEX_OUT_OF_BOUNDS,
    MB_CERR_NON_CONST_EXPR,
    MB_CERR_IMMUTABLE_ASSIGN,
    MB_CERR_CYCLE,
    MB_CERR_MATCH_NON_EXHAUSTIVE,
    MB_CERR_ARITY_MISMATCH,
    MB_CERR_NEGATIVE_ARRAY_LEN,
    MB_CERR_LIMIT_EXCEEDED,
    MB_CERR_INVALID_CAST,
    MB_CERR_INVALID_FLOW
} MbConstErrKind;

typedef struct MbConstDiag {
    MbConstErrKind kind;
    MbSpan span;
    char message[256];
} MbConstDiag;

typedef enum MbConstArithMode {
    MB_CONST_ARITH_CHECKED = 0,
    MB_CONST_ARITH_WRAPPING
} MbConstArithMode;

/* =========================================================================
 * Type layout table (size_of<T>(), align_of<T>(), offset_of!(T, field))
 * ========================================================================= */

typedef struct MbLayoutField {
    MbStr name;
    const MbType *ty; /* continue an offset_of!(Parent, child.field) path */
    uint64_t offset;
    uint64_t size;
    uint64_t align;
} MbLayoutField;

typedef struct MbTypeLayout {
    MbStr type_name;
    uint64_t size;
    uint64_t align;
    MbLayoutField *fields;
    size_t field_count;
} MbTypeLayout;

/* =========================================================================
 * Const generics & monomorphization descriptors
 * ========================================================================= */

typedef enum MbGenericArgKind {
    MB_GARG_TYPE = 0,
    MB_GARG_CONST
} MbGenericArgKind;

typedef struct MbGenericArg {
    MbGenericArgKind kind;
    const MbType *ty; /* valid when kind == MB_GARG_TYPE */
    MbConstVal cval;  /* valid when kind == MB_GARG_CONST */
} MbGenericArg;

typedef struct MbTypeBinding {
    MbStr name;
    const MbType *ty;
} MbTypeBinding;

typedef struct MbConstBinding {
    MbStr name;
    MbConstVal val;
} MbConstBinding;

typedef struct MbConstMonoEntry {
    MbStr mangled_key;
    MbStr base_name;
    MbGenericArg *args;
    size_t arg_count;
    MbTypeLayout layout;
    bool has_layout;
} MbConstMonoEntry;

/* =========================================================================
 * Internal table entry structs (stored inside MbConstEnv)
 * ========================================================================= */

typedef enum MbConstEvalState {
    MB_CEVAL_UNVISITED = 0,
    MB_CEVAL_EVALUATING,
    MB_CEVAL_DONE
} MbConstEvalState;

typedef struct MbConstItemRec {
    MbStr name;
    MbStr owner_type;
    const MbType *ty;
    const MbExpr *expr;
    MbConstVal val;
    MbConstEvalState state;
} MbConstItemRec;

typedef struct MbConstFnRec {
    MbStr name;
    MbStr owner_type; /* empty for free const fn; type name for inherent method */
    const MbItem *fn_item;
} MbConstFnRec;

typedef struct MbConstTypeDefRec {
    MbStr name;
    const MbItem *item; /* MB_ITEM_STRUCT or MB_ITEM_ENUM */
} MbConstTypeDefRec;

typedef struct MbConstGenericFrame {
    MbTypeBinding *ty_binds;
    size_t ty_count;
    MbConstBinding *const_binds;
    size_t const_count;
} MbConstGenericFrame;

typedef struct MbConstLocal {
    MbStr name;
    MbConstVal val;
    bool is_mut;
    bool is_init;
    size_t scope_depth;
} MbConstLocal;

typedef struct MbConstIndexSlot MbConstIndexSlot;

typedef struct {
    MbConstIndexSlot *slots;
    size_t count;
    size_t cap;
} MbConstIndex;

typedef struct MbConstEnv {
    MbArena *arena;
    FILE *err_out;
    const struct MbResolvedProgram *resolved_program;
    const MbReflectType *reflect_types;
    size_t reflect_type_count;

    uint64_t fuel_limit;
    uint64_t fuel_used;
    uint32_t max_call_depth;
    uint32_t cur_call_depth;
    uint32_t layout_depth;
    MbStr cur_impl_type;
    MbStr cur_scope_prefix;
    size_t max_array_elems;
    uint64_t ptr_size;
    uint64_t ptr_align;
    MbConstArithMode arith_mode;

    MbConstDiag last_err;

    /* Registered const items */
    MbConstItemRec *consts;
    size_t const_count;
    size_t const_cap;
    MbConstIndex const_idx;

    /* Registered const fns & inherent const methods */
    MbConstFnRec *fns;
    size_t fn_count;
    size_t fn_cap;
    MbConstIndex fn_idx;
    uint32_t *fn_next;

    /* Registered struct / enum definitions */
    MbConstTypeDefRec *type_defs;
    size_t type_def_count;
    size_t type_def_cap;
    MbConstIndex type_def_idx;

    /* Registered / computed concrete layouts */
    MbTypeLayout *layouts;
    size_t layout_count;
    size_t layout_cap;
    MbConstIndex layout_idx;

    /* Active generic substitution frames (type + const generic parameters) */
    MbConstGenericFrame *generic_frames;
    size_t generic_frame_count;
    size_t generic_frame_cap;

    /* Active lexical local variable stack (for const fn & block eval) */
    MbConstLocal *locals;
    size_t local_count;
    size_t local_cap;
    size_t local_base; /* base index of current call frame */
    size_t scope_depth;

    /* Monomorphized specialization table keyed by canonical C99 mangled key */
    MbConstMonoEntry *monos;
    size_t mono_count;
    size_t mono_cap;
} MbConstEnv;

/* =========================================================================
 * Environment lifecycle & configuration
 * ========================================================================= */

void mb_const_env_init(MbConstEnv *env, MbArena *arena, FILE *err_out);
void mb_const_env_free(MbConstEnv *env);
void mb_const_env_reset_fuel(MbConstEnv *env);
void mb_const_env_set_fuel_limit(MbConstEnv *env, uint64_t limit);
void mb_const_env_set_max_call_depth(MbConstEnv *env, uint32_t max_depth);
void mb_const_env_set_arith_mode(MbConstEnv *env, MbConstArithMode mode);
void mb_const_env_set_target_ptr(MbConstEnv *env, uint64_t ptr_size, uint64_t ptr_align);
void mb_const_env_clear_err(MbConstEnv *env);

/* =========================================================================
 * Registration APIs
 * ========================================================================= */

bool mb_const_env_register_const(
    MbConstEnv *env,
    MbStr name,
    const MbType *ty,
    const MbExpr *expr
);
bool mb_const_env_register_const_val(MbConstEnv *env, MbStr name, MbConstVal val);
bool mb_const_env_register_fn(MbConstEnv *env, MbStr name, const MbItem *fn_item);
bool mb_const_env_register_method(
    MbConstEnv *env,
    MbStr owner_type,
    MbStr method_name,
    const MbItem *fn_item
);
bool mb_const_env_register_item(MbConstEnv *env, const MbItem *item);
bool mb_const_env_register_module(MbConstEnv *env, const MbModule *mod);
bool mb_const_env_register_layout(MbConstEnv *env, const MbTypeLayout *layout);
bool mb_const_env_register_struct_layout(MbConstEnv *env, const MbItem *struct_item);

/* =========================================================================
 * Value constructors, formatting & comparison
 * ========================================================================= */

MbConstVal mb_cval_unit(void);
MbConstVal mb_cval_bool(bool b);
MbConstVal mb_cval_i64(int64_t v, MbPrimKind prim);
MbConstVal mb_cval_u64(uint64_t v, MbPrimKind prim);
MbConstVal mb_cval_i128(MbI128 v);
MbConstVal mb_cval_u128(MbU128 v);
MbConstVal mb_cval_char(uint32_t ch);
MbConstVal mb_cval_str(MbStr s);
MbConstVal mb_cval_array(MbArena *arena, const MbConstVal *elems, size_t len);
MbConstVal mb_cval_struct(
    MbArena *arena,
    MbStr type_name,
    const MbConstField *fields,
    size_t field_count,
    bool is_tuple
);
MbConstVal mb_cval_enum_unit(MbStr enum_name, MbStr variant_name, int32_t variant_idx);
MbConstVal mb_cval_enum_tuple(
    MbArena *arena,
    MbStr enum_name,
    MbStr variant_name,
    int32_t variant_idx,
    const MbConstVal *vals,
    size_t count
);

bool mb_cval_eq(const MbConstVal *a, const MbConstVal *b);
bool mb_cval_as_u64(const MbConstVal *v, uint64_t *out);
bool mb_cval_as_i64(const MbConstVal *v, int64_t *out);
/* Requires an I64, U64, I128 or U128 value and a non-null sign output. */
MbU128 mb_cval_integer_magnitude(const MbConstVal *v, bool *negative);
MbPrimKind mb_integer_sign_prim(MbPrimKind prim, bool sign);
void mb_cval_format_into(MbStrBuf *sb, const MbConstVal *v);
const char *mb_const_err_name(MbConstErrKind err);

/* =========================================================================
 * Exact 128-bit arithmetic helpers (zero UB ISO C99)
 * ========================================================================= */

MbU128 mb_u128_from_u64(uint64_t lo);
MbU128 mb_u128_make(uint64_t hi, uint64_t lo);
MbI128 mb_i128_from_i64(int64_t lo);
MbI128 mb_i128_make(uint64_t hi, uint64_t lo);

int mb_u128_cmp(MbU128 a, MbU128 b);
int mb_i128_cmp(MbI128 a, MbI128 b);

bool mb_u128_checked_add(MbU128 a, MbU128 b, MbU128 *out);
bool mb_u128_checked_sub(MbU128 a, MbU128 b, MbU128 *out);
bool mb_u128_checked_mul(MbU128 a, MbU128 b, MbU128 *out);
bool mb_u128_divmod(MbU128 a, MbU128 b, MbU128 *out_q, MbU128 *out_r);

bool mb_i128_checked_neg(MbI128 a, MbI128 *out);
bool mb_i128_checked_add(MbI128 a, MbI128 b, MbI128 *out);
bool mb_i128_checked_sub(MbI128 a, MbI128 b, MbI128 *out);
bool mb_i128_checked_mul(MbI128 a, MbI128 b, MbI128 *out);
bool mb_i128_checked_div(MbI128 a, MbI128 b, MbI128 *out);
bool mb_i128_checked_rem(MbI128 a, MbI128 b, MbI128 *out);

/* =========================================================================
 * Expression, const item & const fn evaluation
 * ========================================================================= */

bool mb_const_eval_expr(MbConstEnv *env, const MbExpr *expr, MbConstVal *out);
/* Use a known module scope (including the root) without searching definitions. */
bool mb_const_eval_in_scope(MbConstEnv *env, const MbExpr *expr, MbStr scope, MbConstVal *out);
bool mb_const_eval_const(MbConstEnv *env, MbStr name, MbConstVal *out);
bool mb_const_eval_fn_call(
    MbConstEnv *env,
    MbStr fn_name,
    const MbConstVal *args,
    size_t arg_count,
    MbConstVal *out
);
bool mb_const_eval_array_len(MbConstEnv *env, const MbExpr *len_expr, uint64_t *out_len);

/* =========================================================================
 * Layout queries
 * ========================================================================= */

bool mb_const_layout_of_type(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout);
bool mb_const_size_of(MbConstEnv *env, const MbType *ty, uint64_t *out_size);
bool mb_const_align_of(MbConstEnv *env, const MbType *ty, uint64_t *out_align);
/* Consume one dotted field path segment. A NULL remainder ends the path. */
MbStr mb_offset_path_part(MbStr *path);
bool mb_offset_field_matches(const MbItem *item, MbStr name, MbStr part);
/* Resolve Variant.field for both constant layout and C member selection.
 * Tuple fields use decimal indices. Returns NULL for an invalid path. */
const MbType *mb_enum_offset_field(
    const MbItem *en,
    MbStr variant_name,
    MbStr field_name,
    const MbVariantDecl **variant,
    size_t *index
);
bool mb_const_offset_of(
    MbConstEnv *env,
    const MbType *ty,
    MbStr field_name,
    uint64_t *out_offset
);

/* =========================================================================
 * Const generics substitution & deterministic C99 mangling
 * ========================================================================= */

MbGenericArg mb_garg_type(const MbType *ty);
MbGenericArg mb_garg_const(MbConstVal cval);

bool mb_const_env_push_generic_scope(
    MbConstEnv *env,
    const MbTypeBinding *ty_binds,
    size_t ty_count,
    const MbConstBinding *const_binds,
    size_t const_count
);
void mb_const_env_pop_generic_scope(MbConstEnv *env);

bool mb_const_subst_type(MbConstEnv *env, const MbType *ty, MbType **out_ty);
bool mb_const_instantiate_array_type(
    MbConstEnv *env,
    const MbType *elem_ty,
    const MbExpr *len_expr,
    MbType **out_ty
);

void mb_const_mangle_val_into(MbStrBuf *sb, const MbConstVal *val);
void mb_const_mangle_type_into(MbConstEnv *env, MbStrBuf *sb, const MbType *ty);
MbStr mb_const_mangle_inst_key(
    MbConstEnv *env,
    MbStr base_name,
    const MbGenericArg *args,
    size_t arg_count
);

bool mb_const_instantiate_struct(
    MbConstEnv *env,
    const MbItem *struct_tmpl,
    const MbGenericArg *args,
    size_t arg_count,
    MbStr *out_mangled_name,
    MbTypeLayout *out_layout
);
const MbConstMonoEntry *mb_const_find_mono(const MbConstEnv *env, MbStr mangled_key);
uint64_t mb_reflect_type_id(const MbType *ty);
MbStr mb_reflect_field_name(MbArena *arena, const MbItem *def, const MbVariantDecl *variant, size_t index);

#endif /* MBLAZE_CONST_EVAL_H */
