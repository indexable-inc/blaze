#ifndef MBLAZE_AST_H
#define MBLAZE_AST_H

#include "arena.h"
#include "lexer.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef enum MbPrimKind {
    MB_PRIM_NONE = 0,
    MB_PRIM_UNIT,
    MB_PRIM_BOOL,
    MB_PRIM_U8,
    MB_PRIM_U16,
    MB_PRIM_U32,
    MB_PRIM_U64,
    MB_PRIM_U128,
    MB_PRIM_USIZE,
    MB_PRIM_I8,
    MB_PRIM_I16,
    MB_PRIM_I32,
    MB_PRIM_I64,
    MB_PRIM_I128,
    MB_PRIM_ISIZE,
    MB_PRIM_F32,
    MB_PRIM_F64,
    MB_PRIM_CHAR,
    MB_PRIM_STR,
    MB_PRIM_NEVER
} MbPrimKind;

typedef enum MbTypeKind {
    MB_TY_PRIM = 0,
    MB_TY_NAMED,
    MB_TY_TYPE_PARAM,
    MB_TY_CONST_VAL,
    MB_TY_REF,
    MB_TY_RAW_PTR,
    MB_TY_SLICE,
    MB_TY_ARRAY,
    MB_TY_TUPLE,
    MB_TY_ASSOC_PROJ,
    MB_TY_IMPL_TRAIT,
    MB_TY_DYN_TRAIT,
    MB_TY_FN_PTR,
    MB_TY_INFER            /* Explicit `_` in a type position. */
} MbTypeKind;

typedef struct MbType MbType;

struct MbType {
    MbTypeKind kind;
    MbSpan span;
    MbPrimKind prim;
    MbStr name;             /* MB_TY_NAMED (final / mangled name), MB_TY_TYPE_PARAM */
    MbStr assoc_binding_name; /* Associated binding name in `Trait<Assoc = Type>`. */
    MbStr receiver_param;    /* Original bounded parameter for method selection after substitution. */
    MbStr *path_segs;       /* MB_TY_NAMED optional multi-segment path */
    size_t path_seg_count;
    MbType **type_args;     /* MB_TY_NAMED generic args, MB_TY_TUPLE elements */
    size_t type_arg_count;
    MbType **projection_trait_args; /* MB_TY_ASSOC_PROJ qualifier args */
    size_t projection_trait_arg_count;
    struct MbProjectionContext *projection_context;
    bool is_mut;            /* MB_TY_REF, MB_TY_RAW_PTR, MB_TY_SLICE */
    MbType *inner;          /* Pointee, element, return type, or SIMD mask lane type. */
    uint64_t array_len;     /* Array or SIMD mask length, or MB_TY_CONST_VAL value. */
    MbStr array_len_const;  /* MB_TY_ARRAY if length is a const ident */
    struct MbExpr *array_len_expr; /* MB_TY_ARRAY if length is a const expr */
    bool const_is_bool;     /* MB_TY_CONST_VAL: true if bool literal */
    /* Populated by resolve.c */
    int32_t resolved_sym_idx;
    bool is_enum_ty;
    bool is_dst_struct;
    bool is_unsized_slice;
    bool is_builtin_bump;
    bool is_fn_trait;       /* MB_TY_IMPL_TRAIT / MB_TY_DYN_TRAIT for Fn/FnMut/FnOnce */
    bool is_from_fn_iterator;
    int32_t closure_id;     /* >= 0 if this named struct is a synthesized closure */
    int32_t dyn_trait_idx;  /* >= 0 for MB_TY_DYN_TRAIT */
};

/* Reserve both the type tags and their escapes. Neither a function
 * signature nor an unsized slice can start with the "named" component. */
static inline void mb_mangle_named_prefix(MbStrBuf *sb, MbStr name) {
    if (name.ptr == NULL) { return; }
    if (name.len >= 6u && memcmp(name.ptr, "fnptr_", 6u) == 0) {
        mb_strbuf_push_cstr(sb, "fnptr_named_");
    } else if (name.len >= 8u && memcmp(name.ptr, "unsized_", 8u) == 0) {
        mb_strbuf_push_cstr(sb, "unsized_named_");
    }
}

/* [T] and &[T] share an AST kind, but generic pointers to them have
 * different layouts. Keep the existing slice_ ABI for borrowed slices. */
static inline const char *mb_slice_mangle_prefix(const MbType *ty) {
    if (ty->kind == MB_TY_SLICE && ty->is_unsized_slice) { return "unsized_slice_"; }
    return ty->is_mut ? "mutslice_" : "slice_";
}

typedef struct MbPathRef {
    MbStr *segs;
    size_t seg_count;
    MbSpan span;
} MbPathRef;

typedef struct MbTraitBound {
    MbPathRef path;
    MbType **type_args;
    size_t type_arg_count;
    MbType *fn_ty;
} MbTraitBound;

typedef struct MbGenericParam {
    MbStr name;
    MbTraitBound *bounds;
    size_t bound_count;
    bool is_const;
    MbType *const_ty;
    MbType *default_ty;
    struct MbExpr *default_const_expr;
    MbSpan span;
} MbGenericParam;

typedef enum MbUnOp {
    MB_UN_NEG = 0,
    MB_UN_NOT,
    MB_UN_DEREF,
    MB_UN_REF,
    MB_UN_REF_MUT,
    MB_UN_RAW_CONST,
    MB_UN_RAW_MUT
} MbUnOp;

typedef enum MbBinOp {
    MB_BIN_ADD = 0,
    MB_BIN_SUB,
    MB_BIN_MUL,
    MB_BIN_DIV,
    MB_BIN_REM,
    MB_BIN_BIT_AND,
    MB_BIN_BIT_OR,
    MB_BIN_BIT_XOR,
    MB_BIN_SHL,
    MB_BIN_SHR,
    MB_BIN_AND,
    MB_BIN_OR,
    MB_BIN_EQ,
    MB_BIN_NE,
    MB_BIN_LT,
    MB_BIN_LE,
    MB_BIN_GT,
    MB_BIN_GE,
    MB_BIN_ASSIGN,
    MB_BIN_ADD_ASSIGN,
    MB_BIN_SUB_ASSIGN,
    MB_BIN_MUL_ASSIGN,
    MB_BIN_DIV_ASSIGN,
    MB_BIN_REM_ASSIGN,
    MB_BIN_BIT_AND_ASSIGN,
    MB_BIN_BIT_OR_ASSIGN,
    MB_BIN_BIT_XOR_ASSIGN,
    MB_BIN_SHL_ASSIGN,
    MB_BIN_SHR_ASSIGN
} MbBinOp;

typedef enum MbVariantKind {
    MB_VAR_UNIT = 0,
    MB_VAR_TUPLE,
    MB_VAR_STRUCT
} MbVariantKind;

typedef struct MbExpr MbExpr;

typedef struct MbFieldDecl {
    MbStr name;
    MbType *ty;
    MbSpan span;
    MbExpr *default_expr;
} MbFieldDecl;

typedef struct MbVariantDecl {
    MbStr name;
    MbVariantKind kind;
    MbSpan span;
    MbExpr *discriminant;
    uint64_t discriminant_value; /* Signed discriminants use two's complement bits. */
    MbType **tuple_tys;
    size_t tuple_count;
    MbFieldDecl *fields;
    size_t field_count;
} MbVariantDecl;

typedef struct MbPat MbPat;

typedef struct MbFieldPat {
    MbStr field_name;
    MbStr bind_name;
    MbPat *pat; /* non-NULL for nested field pattern `field: subpat` */
    MbSpan span;
} MbFieldPat;

typedef enum MbPatKind {
    MB_PAT_WILDCARD = 0,
    MB_PAT_INT,
    MB_PAT_BOOL,
    MB_PAT_CHAR,
    MB_PAT_IDENT,
    MB_PAT_REF,
    MB_PAT_TUPLE,
    MB_PAT_ARRAY,
    MB_PAT_STRUCT,
    MB_PAT_VARIANT,
    MB_PAT_OR,
    MB_PAT_BIND_AT,
    MB_PAT_RANGE,
    MB_PAT_STR
} MbPatKind;

struct MbPat {
    MbPatKind kind;
    MbSpan span;
    bool is_neg;
    bool is_mut;
    bool is_ref;
    bool is_ref_mut;
    bool has_rest;          /* `..` rest pattern in struct/tuple/variant */
    bool is_const_pattern;  /* Structural value expanded by the resolver */
    MbStr struct_const_name; /* Compare primitive fields against the emitted constant. */
    uint64_t int_val;
    uint64_t int_val_hi;
    MbStr range_start_suffix;
    MbStr range_end_suffix;
    uint64_t range_end_val; /* MB_PAT_RANGE upper bound */
    uint64_t range_end_val_hi;
    bool range_end_neg;     /* MB_PAT_RANGE negative upper bound */
    MbStr *range_end_segs;  /* Independent of the lower bound in path_segs. */
    size_t range_end_seg_count;
    bool range_inclusive;   /* MB_PAT_RANGE: `..=` vs `..` */
    bool range_is_char;     /* MB_PAT_RANGE: char bounds */
    bool range_no_start;    /* MB_PAT_RANGE: `..=hi` / `..hi` */
    bool range_no_end;      /* MB_PAT_RANGE: `lo..` */
    bool bool_val;
    uint32_t char_val;
    MbStr name;             /* MB_PAT_IDENT, MB_PAT_BIND_AT */
    MbPat *inner;           /* MB_PAT_REF, MB_PAT_BIND_AT */
    MbPat **sub_pats;       /* MB_PAT_TUPLE, MB_PAT_ARRAY, MB_PAT_OR, MB_PAT_VARIANT tuple */
    size_t sub_pat_count;
    MbStr *path_segs;       /* MB_PAT_VARIANT, MB_PAT_STRUCT */
    size_t path_seg_count;
    MbVariantKind var_kind; /* MB_PAT_VARIANT */
    MbStr *tuple_binds;     /* legacy simple binds (kept synced if ident-only) */
    size_t tuple_bind_count;
    MbFieldPat *field_pats; /* MB_PAT_VARIANT struct, MB_PAT_STRUCT */
    size_t field_pat_count;
    /* Populated by resolve.c */
    int32_t resolved_enum_idx;
    int32_t resolved_variant_idx;
    int32_t resolved_struct_idx;
    MbType **resolved_bind_tys;
    MbType *resolved_ident_ty;
    bool moves_value; /* By-value non-Copy binding, independent of drop glue. */
    bool transfers_context; /* All owned fields of a linear struct move to new owners. */
    struct MbDropWith *resolved_drop_with;
    MbType *resolved_pat_ty;
    MbStr resolved_c_name;
    MbStr resolved_range_start;
    MbStr resolved_range_end;
    MbStr const_enum_owner;
};

/* A nested pattern can itself contain `..` without being the rest element. */
static inline bool mb_pat_is_slice_rest(const MbPat *pat) {
    return pat->has_rest && (pat->kind == MB_PAT_WILDCARD || pat->kind == MB_PAT_IDENT);
}

typedef struct MbStmt MbStmt;

typedef struct MbFieldInit {
    MbStr name;
    MbExpr *value;
    MbSpan span;
} MbFieldInit;

typedef struct MbMatchArm {
    MbPat *pat;
    MbPat *guard_pat;     /* optional `if let Pat = scrut` match guard */
    MbExpr *guard_scrut;  /* scrutinee for `if let` match guard */
    MbExpr *guard;        /* optional `if cond` match guard */
    MbExpr *body;
    MbSpan span;
} MbMatchArm;

typedef struct MbUsingParam {
    MbStr name;
    MbStr resolved_c_name;
    MbType *ty;
    MbSpan span;
    bool is_mut;
} MbUsingParam;

typedef struct MbUsingArg {
    MbStr var_name;
    bool take_addr;
    int32_t provide_fn_idx; /* -1 for a direct binding, otherwise Provide::provide */
} MbUsingArg;

typedef struct MbDropWith {
    int32_t fn_idx;
    MbUsingArg provider;
} MbDropWith;

typedef struct MbParam {
    MbStr name;
    bool is_mut;
    MbType *ty; /* nullable for closure params */
    MbSpan span;
    MbDropWith *resolved_drop_with; /* Contextual teardown selected in this function. */
} MbParam;

typedef enum MbRtMethodKind {
    MB_RT_NONE = 0,
    MB_RT_BUMP_NEW,
    MB_RT_BUMP_ALLOC_U8,
    MB_RT_BUMP_ALLOC_U32,
    MB_RT_BUMP_ALLOC_U64,
    MB_RT_BUMP_ALLOC_I64,
    MB_RT_GLOBAL_ALLOCATE,
    MB_RT_GLOBAL_ALLOCATE_ZEROED,
    MB_RT_GLOBAL_DEALLOCATE,
    MB_RT_GLOBAL_GROW,
    MB_RT_GLOBAL_GROW_ZEROED,
    MB_RT_GLOBAL_SHRINK,
    MB_RT_BUMP_USED,
    MB_RT_BUMP_FREE,
    MB_RT_PTR_IS_NULL,
    MB_RT_PTR_AS_REF,
    MB_RT_PTR_AS_MUT,
    MB_RT_PTR_ADD,
    MB_RT_PTR_SUB,
    MB_RT_PTR_READ,
    MB_RT_PTR_WRITE,
    MB_RT_PTR_CAST,
    MB_RT_PTR_CAST_MUT,
    MB_RT_PTR_ADDR,
    MB_RT_PTR_WITH_ADDR,
    MB_RT_PTR_IS_ALIGNED,
    MB_RT_PTR_READ_UNALIGNED,
    MB_RT_PTR_WRITE_UNALIGNED,
    MB_RT_PTR_READ_VOLATILE,
    MB_RT_PTR_WRITE_VOLATILE,
    MB_RT_PTR_NULL,
    MB_RT_PTR_NULL_MUT,
    MB_RT_PTR_FROM_ADDR,
    MB_RT_PTR_COPY_NONOVERLAPPING,
    MB_RT_MEM_SIZE_OF,
    MB_RT_MEM_ALIGN_OF,
    MB_RT_INTRINSIC_DISCRIMINANT,
    MB_RT_RANGE_START_BOUND,
    MB_RT_RANGE_END_BOUND,
    MB_RT_SLICE_SORT_BY_KEY,
    MB_RT_SLICE_IS_SORTED,
    MB_RT_SLICE_IS_SORTED_BY_KEY,
    MB_RT_FLATTEN_MAX_BY_KEY,
    MB_RT_RANGE_MIN_BY_KEY,
    MB_RT_RANGE_MAX_BY_KEY,
    MB_RT_MEM_OFFSET_OF,
    MB_RT_REFLECT_ID,
    MB_RT_REFLECT_VARIANTS,
    MB_RT_REFLECT_FIELDS,
    MB_RT_REFLECT_FIELD,
    MB_RT_REFLECT_OFFSET,
    MB_RT_REFLECT_FIELD_NAME,
    MB_RT_REFLECT_FIELD_ID,
    MB_RT_MEM_SWAP,
    MB_RT_MEM_TRANSMUTE,
    MB_RT_MEM_TRANSMUTE_COPY,
    MB_RT_MEM_ZEROED,
    MB_RT_MEM_REPLACE,
    MB_RT_MEM_FORGET,
    MB_RT_MEM_DROP,
    MB_RT_MEM_NEEDS_DROP,
    MB_RT_SLICE_AS_PTR,
    MB_RT_SLICE_AS_MUT_PTR,
    MB_RT_SLICE_IS_EMPTY,
    MB_RT_SLICE_FIRST,
    MB_RT_SLICE_LAST,
    MB_RT_SLICE_GET,
    MB_RT_SLICE_GET_RANGE,
    MB_RT_SLICE_GET_MUT_RANGE,
    MB_RT_SLICE_ITER,
    MB_RT_SLICE_SPLIT_AT_CHECKED,
    MB_RT_SLICE_COPY_FROM_SLICE,
    MB_RT_SLICE_PARTITION_POINT,
    MB_RT_SLICE_CONTAINS,
    MB_RT_SLICE_WINDOWS,
    MB_RT_WIN_FILTER_COUNT,
    MB_RT_ITER_POSITION,
    MB_RT_ITER_FIND,
    MB_RT_ITER_EQ,
    MB_RT_ITER_FROM_FN,
    MB_RT_ARRAY_FROM_FN,
    MB_RT_INTO_FROM,
    MB_RT_ORD_MIN,
    MB_RT_ORD_MAX,
    MB_RT_ORD_CLAMP,
    MB_RT_SLICE_TRY_INTO_ARR,
    MB_RT_FMT_ARGS,
    MB_RT_FMT_ARGS_WRITE_STRING,
    MB_RT_FMT_ARGS_AS_STR,
    MB_RT_FMT_ARGS_ESTIMATED_CAPACITY,
    MB_RT_OPT_MAP_OR_ELSE,
    MB_RT_SIMD_FROM_ARRAY,
    MB_RT_SIMD_SPLAT,
    MB_RT_SIMD_FROM_SLICE,
    MB_RT_SIMD_FROM_NE_BYTES,
    MB_RT_SIMD_FROM_LE_BYTES,
    MB_RT_SIMD_TO_ARRAY,
    MB_RT_SIMD_EXTRACT,
    MB_RT_SIMD_AS_ARRAY,
    MB_RT_SIMD_TO_NE_BYTES,
    MB_RT_SIMD_ROTATE_LEFT,
    MB_RT_SIMD_ROTATE_RIGHT,
    MB_RT_SIMD_SWIZZLE_BYTES,
    MB_RT_MEM_TAKE,
    MB_RT_SLICE_SPLIT_AT,
    MB_RT_RANGE_STEP_BY,
    MB_RT_SIMD_INTERLEAVE,
    MB_RT_STR_STARTS_WITH,
    MB_RT_STR_ENDS_WITH,
    MB_RT_STR_FIND,
    MB_RT_STR_STRIP_PREFIX,
    MB_RT_STR_STRIP_SUFFIX,
    MB_RT_STR_GET_RANGE,
    MB_RT_MAKE_ASCII_CASE,
    MB_RT_STR_PATTERN_ITER,
    MB_RT_STR_IS_ASCII,
    MB_RT_STR_AS_BYTES,
    MB_RT_STR_CHARS,
    MB_RT_STR_ESCAPE_DEBUG,
    MB_RT_STR_CHAR_INDICES,
    MB_RT_STR_SPLIT_AT,
    MB_RT_STR_SPLIT_AT_CHECKED,
    MB_RT_CHARS_NEXT,
    MB_RT_CHARS_COUNT,
    MB_RT_CHARS_AS_STR,
    MB_RT_CHARS_CLONE,
    MB_RT_CHARS_RFOLD,
    MB_RT_CHAR_INDICES_NEXT,
    MB_RT_CHAR_INDICES_NTH,
    MB_RT_BOOL_THEN_SOME,
    MB_RT_RANGE_CONTAINS,
    MB_RT_CHAR_IS_ASCII,
    MB_RT_CHAR_IS_ASCII_ALPHA,
    MB_RT_CHAR_IS_ALPHA,
    MB_RT_CHAR_IS_CASED,
    MB_RT_CHAR_IS_CASE_IGNORABLE,
    MB_RT_CHAR_IS_ALNUM,
    MB_RT_CHAR_IS_ASCII_ALNUM,
    MB_RT_CHAR_IS_ASCII_DIGIT,
    MB_RT_CHAR_IS_ASCII_HEX,
    MB_RT_CHAR_IS_ASCII_CTRL,
    MB_RT_CHAR_IS_ASCII_WS,
    MB_RT_CHAR_LEN_UTF8,
    MB_RT_CHAR_FROM_U32,
    MB_RT_ARRAY_TRY_FROM,
    MB_RT_INT_IS_POW2,
    MB_RT_INT_CHECKED_ADD,
    MB_RT_NONZERO_CHECKED_ADD,
    MB_RT_INT_CHECKED_SUB,
    MB_RT_INT_CHECKED_MUL,
    MB_RT_INT_CHECKED_SHL,
    MB_RT_INT_CHECKED_SHR,
    MB_RT_INT_WRAPPING_ADD,
    MB_RT_INT_WRAPPING_SUB,
    MB_RT_INT_WRAPPING_MUL,
    MB_RT_NUM_CLAMP,
    MB_RT_INT_ABS_DIFF,
    MB_RT_INT_WRAPPING_DIV,
    MB_RT_INT_WRAPPING_REM,
    MB_RT_INT_WRAPPING_ADD_SIGNED,
    MB_RT_INT_CHECKED_ADD_SIGNED,
    MB_RT_INT_SATURATING_ADD_SIGNED,
    MB_RT_INT_CHECKED_NEXT_MULTIPLE_OF,
    MB_RT_INT_WRAPPING_NEG,
    MB_RT_INT_CHECKED_NEG,
    MB_RT_INT_SATURATING_NEG,
    MB_RT_INT_SATURATING_ADD,
    MB_RT_INT_SATURATING_SUB,
    MB_RT_INT_SATURATING_MUL,
    MB_RT_INT_DIV_CEIL,
    MB_RT_INT_NEXT_MULTIPLE_OF,
    MB_RT_INT_ROTATE_LEFT,
    MB_RT_INT_ROTATE_RIGHT,
    MB_RT_INT_LEADING_ZEROS,
    MB_RT_INT_TRAILING_ZEROS,
    MB_RT_INT_LEADING_ONES,
    MB_RT_INT_TRAILING_ONES,
    MB_RT_INT_COUNT_ONES,
    MB_RT_INT_FROM_LE,
    MB_RT_INT_TO_LE,
    MB_RT_INT_FROM_LE_BYTES,
    MB_RT_INT_TO_NE_BYTES,
    MB_RT_INT_FROM_NE_BYTES,
    MB_RT_INT_MIN,
    MB_RT_INT_MAX,
    MB_RT_INT_CAST_SIGNED,
    MB_RT_INT_CAST_UNSIGNED,
    MB_RT_INT_FROM,
    MB_RT_OPT_IS_SOME,
    MB_RT_OPT_IS_NONE,
    MB_RT_OPT_UNWRAP,
    MB_RT_OPT_UNWRAP_OR,
    MB_RT_OPT_UNWRAP_OR_ELSE,
    MB_RT_OPT_COPIED,
    MB_RT_OPT_CLONED,
    MB_RT_OPT_IS_SOME_AND,
    MB_RT_OPT_IS_NONE_OR,
    MB_RT_OPT_MAP,
    MB_RT_RES_IS_OK,
    MB_RT_RES_IS_ERR,
    MB_RT_RES_UNWRAP,
    MB_RT_RES_UNWRAP_OR,
    MB_RT_RES_OK,
    MB_RT_RES_ERR,
    MB_RT_RES_MAP_ERR,
    MB_RT_RES_IS_AND,
    MB_RT_PANIC,
    MB_RT_FORMAT_ARGS,
    MB_RT_FORMAT_STRING,
    MB_RT_FMT_WRITE_ARGS,
    MB_RT_FMT_WRITE,
    MB_RT_DERIVED_DEBUG_FMT,
    MB_RT_FMT_WRITE_STR,
    MB_RT_DUR_FROM_NANOS,
    MB_RT_DUR_FROM_SECS,
    MB_RT_DUR_NEW,
    MB_RT_DUR_AS_NANOS,
    MB_RT_IPV4_NEW,
    MB_RT_IPV4_FROM_BITS,
    MB_RT_IPV4_TO_BITS,
    MB_RT_IPV4_OCTETS,
    MB_RT_LAYOUT_FROM_SIZE_ALIGN,
    MB_RT_LAYOUT_FROM_SIZE_ALIGN_UNCHECKED,
    MB_RT_LAYOUT_NEW,
    MB_RT_LAYOUT_FOR_VALUE_RAW,
    MB_RT_LAYOUT_SIZE,
    MB_RT_LAYOUT_ALIGN,
    MB_RT_LAYOUT_ALIGN_TO,
    MB_RT_LAYOUT_PAD,
    MB_RT_LOCATION_CALLER,
    MB_RT_LOCATION_FILE,
    MB_RT_LOCATION_LINE,
    MB_RT_LOCATION_COLUMN,
    MB_RT_MANUALLY_DROP_TAKE,
    MB_RT_MANUALLY_DROP_DROP,
    MB_RT_THREAD_PANICKING,
    MB_RT_CELL_NEW,
    MB_RT_CELL_GET,
    MB_RT_UNSAFE_CELL_GET,
    MB_RT_UNSAFE_CELL_GET_MUT,
    MB_RT_CELL_SET,
    MB_RT_CELL_REPLACE,
    MB_RT_CELL_TAKE,
    MB_RT_NONNULL_NEW,
    MB_RT_NONNULL_DANGLING,
    MB_RT_NONNULL_AS_PTR,
    MB_RT_NONNULL_LEN,
    MB_RT_MAYBEUNINIT_UNINIT,
    MB_RT_MAYBEUNINIT_NEW,
    MB_RT_MAYBEUNINIT_WRITE,
    MB_RT_MAYBEUNINIT_ASSUME_INIT,
    MB_RT_MAYBEUNINIT_ASSUME_INIT_DROP,
    MB_RT_SLICE_ASSUME_INIT,
    MB_RT_SLICE_ASSUME_INIT_DROP,
    MB_RT_DYN_METADATA_ALIGN,
    MB_RT_DYN_METADATA_SIZE,
    MB_RT_MAYBEUNINIT_AS_PTR,
    MB_RT_MAYBEUNINIT_AS_MUT_PTR,
    MB_RT_ATOMIC_NEW,
    MB_RT_ATOMIC_FROM_PTR,
    MB_RT_ATOMIC_FENCE,
    MB_RT_ATOMIC_COMPILER_FENCE,
    MB_RT_ATOMIC_LOAD,
    MB_RT_ATOMIC_STORE,
    MB_RT_ATOMIC_FETCH_ADD,
    MB_RT_ATOMIC_FETCH_SUB,
    MB_RT_ATOMIC_SWAP,
    MB_RT_ATOMIC_FETCH_AND,
    MB_RT_ATOMIC_FETCH_OR,
    MB_RT_ATOMIC_FETCH_XOR,
    MB_RT_ATOMIC_CAS,
    MB_RT_ATOMIC_CAS_WEAK,
    MB_RT_ATOMIC_TRY_UPDATE,
    MB_RT_ATOMIC_GET_MUT,
    MB_RT_ATOMIC_INTO_INNER,
    MB_RT_STRING_AS_STR,
    MB_RT_STRING_NEW,
    MB_RT_STRING_FROM_STR,
    MB_RT_STRING_EXTEND_ESCAPE,
    MB_RT_STRING_PUSH_CHAR,
    MB_RT_STRING_PUSH_STR,
    MB_RT_STRING_WRITE_CHAR,
    MB_RT_STRING_WRITE_STR,
    MB_RT_STRING_FMT,
    MB_RT_TO_STRING,
    MB_RT_COW_STR_INTO_OWNED,
    MB_RT_COW_STR_FROM,
    MB_RT_COW_STR_IS_EMPTY,
    MB_RT_CHAR_IS_WHITESPACE,
    MB_RT_CHAR_IS_CONTROL,
    MB_RT_CHAR_TO_DIGIT,
    MB_RT_TL_WITH,
    MB_RT_TL_TRY_WITH,
    MB_RT_BORROW_REF,
    MB_RT_STR_LINES,
    MB_RT_LINES_NEXT,
    MB_RT_FROM_FN_ITER,
    MB_RT_ITER_MAP,
    MB_RT_RES_MAP,
    MB_RT_FLOAT_MIN,
    MB_RT_FLOAT_MAX,
    MB_RT_FLOAT_ABS,
    MB_RT_FLOAT_FLOOR,
    MB_RT_FLOAT_ROUND,
    MB_RT_FLOAT_TO_BITS,
    MB_RT_FLOAT_FROM_BITS,
    MB_RT_UNWRAP_OR_DEFAULT,
    MB_RT_SLICE_DEFAULT,
    MB_RT_ARRAY_DEFAULT,
    MB_RT_INT_NEXT_POW2,
    MB_RT_ITER_RPOSITION,
    MB_RT_SLICE_SPLIT_FIRST_CHUNK,
    MB_RT_ITER_ALL,
    MB_RT_INT_TRY_FROM,
    MB_RT_MEMCHR,
    MB_RT_CHARS_ALL,
    MB_RT_OPT_OR,
    MB_RT_OPT_OR_ELSE,
    MB_RT_OPT_MAP_OR,
    MB_RT_STR_RFIND,
    MB_RT_SLICE_GET_MUT,
    MB_RT_SLICE_FIRST_CHUNK,
    MB_RT_SLICE_LAST_CHUNK,
    MB_RT_SLICE_AS_CHUNKS,
    MB_RT_SLICE_SPLIT_FIRST,
    MB_RT_SLICE_SPLIT_LAST,
    MB_RT_SLICE_SWAP,
    MB_RT_SLICE_COPY_WITHIN,
    MB_RT_SLICE_SORT_UNSTABLE,
    MB_RT_SLICE_CHUNKS_EXACT,
    MB_RT_SLICE_CHUNKS_EXACT_MUT,
    MB_RT_CHUNKS_REMAINDER,
    MB_RT_OPT_FILTER,
    MB_RT_OPT_OK_OR,
    MB_RT_OPT_OK_OR_ELSE,
    MB_RT_OPT_INSERT,
    MB_RT_OPT_GET_OR_INSERT,
    MB_RT_OPT_GET_OR_INSERT_WITH,
    MB_RT_OPT_TAKE,
    MB_RT_OPT_REPLACE,
    MB_RT_RANGE_REV,
    MB_RT_RANGE_FIND,
    MB_RT_ITER_TAKE,
    MB_RT_ITER_SKIP,
    MB_RT_ITER_TAKE_WHILE,
    MB_RT_ITER_FILTER,
    MB_RT_ITER_COUNT,
    MB_RT_ITER_NTH,
    MB_RT_ITER_REV,
    MB_RT_ITER_ZIP,
    MB_RT_ITER_ALL_ASCII,
    MB_RT_ARRAY_AS_SLICE,
    MB_RT_SLICE_CHUNKS,
    MB_RT_OPT_AND_THEN,
    MB_RT_BOOL_THEN,
    MB_RT_ARRAY_MAP,
    MB_RT_ITER_FOLD,
    MB_RT_OPT_ZIP,
    MB_RT_CHAR_IS_ASCII_GRAPHIC,
    MB_RT_CHAR_IS_ASCII_LOWER,
    MB_RT_CHAR_IS_ASCII_UPPER,
    MB_RT_CHAR_IS_ASCII_PUNCT,
    MB_RT_INT_FROM_BE_BYTES,
    MB_RT_INT_TO_BE_BYTES,
    MB_RT_SLICE_STARTS_WITH,
    MB_RT_SLICE_ENDS_WITH,
    MB_RT_STR_FROM_UTF8,
    MB_RT_STR_FROM_UTF8_UNCHECKED,
    MB_RT_ITER_ANY,
    MB_RT_STR_CONTAINS,
    MB_RT_STR_REPLACE,
    MB_RT_STR_TRIM,
    MB_RT_STR_TRIM_START,
    MB_RT_STR_TRIM_END,
    MB_RT_STR_SPLIT_ONCE,
    MB_RT_STR_RSPLIT_ONCE,
    MB_RT_CHAR_TO_ASCII_LOWER,
    MB_RT_CHAR_TO_ASCII_UPPER,
    MB_RT_STR_TRIM_START_MATCHES,
    MB_RT_STR_TRIM_MATCHES,
    MB_RT_STR_TRIM_END_MATCHES,
    MB_RT_STR_SPLIT,
    MB_RT_STR_RSPLIT,
    MB_RT_STR_SPLIT_INCLUSIVE,
    MB_RT_STR_SPLIT_TERMINATOR,
    MB_RT_STR_SPLIT_NEXT,
    MB_RT_EQ_IGNORE_ASCII_CASE,
    MB_RT_NONZERO_NEW,
    MB_RT_NONZERO_NEW_UNCHECKED,
    MB_RT_INT_TO_LE_METH,
    MB_RT_INT_SWAP_BYTES_METH,
    MB_RT_INT_REVERSE_BITS,
    MB_RT_PTR_CAST_CONST,
    MB_RT_PTR_OFFSET_FROM,
    MB_RT_PTR_OFFSET_FROM_UNSIGNED,
    MB_RT_PTR_BYTE_ADD,
    MB_RT_PTR_BYTE_SUB,
    MB_RT_PTR_BYTE_OFFSET_FROM,
    MB_RT_PTR_BYTE_OFFSET_FROM_UNSIGNED,
    MB_RT_SLICE_FILL,
    MB_RT_PTR_COPY,
    MB_RT_PTR_WRITE_BYTES,
    MB_RT_PTR_DROP_IN_PLACE,
    MB_RT_PTR_EQ,
    MB_RT_PTR_ADDR_EQ,
    MB_RT_SLICE_FROM_RAW_PARTS,
    MB_RT_SLICE_FROM_REF,
    MB_RT_INT_WRAPPING_SHL,
    MB_RT_INT_WRAPPING_SHR,
    MB_RT_INT_UNSIGNED_ABS,
    MB_RT_INT_ABS,
    MB_RT_SIMD_SWIZZLE_DYN,
    MB_RT_SIMD_SATURATING_SUB,
    MB_RT_SIMD_EQ,
    MB_RT_SIMD_NE,
    MB_RT_SIMD_LT,
    MB_RT_SIMD_LE,
    MB_RT_SIMD_GT,
    MB_RT_SIMD_GE,
    MB_RT_SIMD_TO_BITMASK,
    MB_RT_SIMD_MASK_ANY,
    MB_RT_SIMD_MASK_ALL,
    MB_RT_SIMD_MASK_SELECT,
    MB_RT_SIMD_CAST,
    MB_RT_SIMD_REDUCE_SUM,
    MB_RT_SIMD_REDUCE_OR,
    MB_RT_SIMD_MASK_TO_SIMD,
    MB_RT_SIMD_DEINTERLEAVE,
    MB_RT_HINT_SPIN_LOOP,
    MB_RT_HINT_BLACK_BOX,
    MB_RT_HINT_PREFETCH_READ,
    MB_RT_NONNULL_AS_REF,
    MB_RT_NONNULL_CAST,
    MB_RT_INT_OVERFLOWING_ADD,
    MB_RT_INT_OVERFLOWING_SUB,
    MB_RT_INT_OVERFLOWING_MUL,
    MB_RT_FMT_DEBUG_BUILDER,
    MB_RT_FMT_DEBUG_FINISH,
    MB_RT_PRIM_CMP,
    MB_RT_PRIM_PARTIAL_CMP,
    MB_RT_STR_CMP,
    MB_RT_STR_PARTIAL_CMP,
    MB_RT_INT_IS_MULTIPLE_OF,
    MB_RT_UTF8_ERR_VALID_UP_TO,
    MB_RT_UTF8_ERR_ERROR_LEN,
    MB_RT_SLICE_UTF8_CHUNKS,
    MB_RT_SLICE_SPLIT,
    MB_RT_RES_MAP_SOME,
    MB_RT_ITER_NEXT,
    MB_RT_ITER_SIZE_HINT,
    MB_RT_ITER_LEN,
    MB_RT_PTR_FROM_REF,
    MB_RT_DROPGUARD_NEW,
    MB_RT_DROPGUARD_DISMISS,
    MB_RT_LAYOUT_ARRAY,
    MB_RT_LAYOUT_EXTEND,
    MB_RT_SLICE_GET_UNCHECKED,
    MB_RT_SLICE_GET_UNCHECKED_RANGE,
    MB_RT_SLICE_SPLIT_LAST_CHUNK,
    MB_RT_ITER_SUM,
    MB_RT_ITER_COPIED,
    MB_RT_NONNULL_ADD,
    MB_RT_NONNULL_SUB,
    MB_RT_NONNULL_OFFSET,
    MB_RT_NONNULL_BYTE_ADD,
    MB_RT_NONNULL_BYTE_SUB,
    MB_RT_ONCELOCK_NEW,
    MB_RT_ONCELOCK_GET,
    MB_RT_ONCELOCK_SET,
    MB_RT_ONCELOCK_GET_OR_INIT,
    MB_RT_COW_AS_REF,
    MB_RT_INT_CHECKED_NEXT_POW2,
    MB_RT_RANGE_FOR_EACH,
    MB_RT_PTR_FROM_RAW_PARTS,
    MB_RT_DUR_SAT_SUB,
    MB_RT_ORD_THEN_WITH,
    MB_RT_SLICE_CMP,
    MB_RT_SLICE_REVERSE,
    MB_RT_FLOAT_IS_NAN,
    MB_RT_VEC_NEW,
    MB_RT_VEC_LIST,
    MB_RT_VEC_REPEAT,
    MB_RT_VEC_DRAIN,
    MB_RT_DERIVE_CMP,
    MB_RT_DERIVE_PARTIAL_CMP,
    MB_RT_MUTEX_LOCK,
    MB_RT_SLICE_SPLIT_ALL,
    MB_RT_SLICE_SPLIT_ANY,
    MB_RT_STR_PARSE,
    MB_RT_RES_MAP_OR,
    MB_RT_RES_MAP_OR_ELSE,
    MB_RT_STR_SPLIT_ANY,
    MB_RT_STR_SPLIT_ALL,
    MB_RT_INT_CHECKED_ADD_UNSIGNED,
    MB_RT_INT_CHECKED_SUB_UNSIGNED,
    MB_RT_FLOAT_IS_INFINITE,
    MB_RT_STR_IS_CHAR_BOUNDARY,
    MB_RT_STR_FLOOR_CHAR_BOUNDARY,
    MB_RT_STR_CEIL_CHAR_BOUNDARY,
    MB_RT_CHAR_EQ_IGNORE_ASCII_CASE,
    MB_RT_SLICE_STRIP_PREFIX,
    MB_RT_SLICE_TRIM_ASCII,
    MB_RT_SLICE_STRIP_SUFFIX,
    MB_RT_CHARS_SKIP_WHILE,
    MB_RT_SKIP_WHILE_CHARS_NEXT,
    MB_RT_MAP_ITER_FOLD,
    MB_RT_FOR_RANGE_STRUCT,
    MB_RT_FOR_WINDOWS,
    MB_RT_FOR_MAP_ITER,
    MB_RT_CHAR_IS_LOWERCASE,
    MB_RT_CHAR_IS_UPPERCASE,
    MB_RT_SLICE_SORT_BY,
    MB_RT_SLICE_SPLIT_NEXT,
    MB_RT_VEC_INTO_BOXED_SLICE,
    MB_RT_VEC_IS_EMPTY,
    MB_RT_VEC_LEN,
    MB_RT_VEC_PUSH,
    MB_RT_VEC_POP,
    MB_RT_VEC_CLEAR,
    MB_RT_VEC_RESERVE,
    MB_RT_VEC_RESIZE,
    MB_RT_VEC_AS_SLICE,
    MB_RT_VEC_EXTEND,
    MB_RT_VEC_EXTEND_FROM_SLICE,
    MB_RT_VEC_CLONE,
    MB_RT_VALUE_CLONE,
    MB_RT_SLICE_TO_VEC,
    MB_RT_VEC_ITER,
    MB_RT_ORD_THEN,
    MB_RT_VEC_RETAIN,
    MB_RT_PTR_DANGLING,
    MB_RT_OPT_FLATTEN,
    MB_RT_OPT_TRANSPOSE,
    MB_RT_SLICE_SPLIT_FIND_MAP,
    MB_RT_SLICE_BSEARCH_BY_KEY,
    MB_RT_CHUNKS_MAP,
    MB_RT_VEC_EXTRACT_IF,
    MB_RT_SLICE_BSEARCH_BY,
    MB_RT_MAP_ITER_COLLECT,
    MB_RT_ORD_REVERSE,
    MB_RT_FLOAT_LN,
    MB_RT_FLOAT_CEIL,
    MB_RT_FLOAT_SQRT,
    MB_RT_STR_AS_PTR,
    MB_RT_FMT_WIDTH,
    MB_RT_FMT_FLAG_FALSE,
    MB_RT_FMT_FILL,
    MB_RT_OPT_AS_REF,
    MB_RT_AS_DEREF,
    MB_RT_ITER_FIND_MAP,
    MB_RT_FLOAT_IS_FINITE,
    MB_RT_FLOAT_IS_SIGN_NEG,
    MB_RT_FLOAT_IS_SIGN_POS,
    MB_RT_RES_UNWRAP_OR_ELSE,
    MB_RT_CHAR_ENCODE_UTF8,
    MB_RT_CHAR_ESCAPE_DEBUG,
    MB_RT_CHAR_ESCAPE_DEFAULT,
    MB_RT_CHAR_ESCAPE_UNICODE,
    MB_RT_CHAR_TO_LOWERCASE,
    MB_RT_NONNULL_SLICE_FROM_RAW_PARTS,
    MB_RT_NONNULL_WITHOUT_PROVENANCE,
    MB_RT_LAYOUT_FROM_SIZE_ALIGN_CHECKED,
    MB_RT_CHAR_IS_DIGIT,
    MB_RT_INT_POW,
    MB_RT_INT_SATURATING_POW,
    MB_RT_ITER_SUCCESSORS,
    MB_RT_SUCCESSORS_NEXT,
    MB_RT_CHARS_REV,
    MB_RT_REV_CHARS_NEXT,
    MB_RT_BOX_NEW,
    MB_RT_BOX_INTO_RAW,
    MB_RT_BOX_FROM_RAW,
    MB_RT_ITER_TRY_FOLD,
    MB_RT_ITER_SKIP_WHILE,
    MB_RT_ITER_ADAPTER,
    MB_RT_ITER_CONSUMER,
    MB_RT_ITER_ONCE,
    MB_RT_ITER_REPEAT_WITH,
    MB_RT_ITER_EMPTY,
    MB_RT_ITER_REPEAT_N,
    MB_RT_FMT_WRITE_CHAR,
    MB_RT_ARRAY_INTO_ITER,
    MB_RT_OPTION_ITER,
    MB_RT_RANGE_QUERY,
    MB_RT_ARRAY_EACH_REF,
    MB_RT_OPT_AND,
    MB_RT_RES_AND,
    MB_RT_RES_OR,
    MB_RT_RES_TRANSPOSE,
    MB_RT_OPT_AS_SLICE,
    MB_RT_RES_AS_REF,
    MB_RT_RES_AND_THEN,
    MB_RT_RES_OR_ELSE,
    MB_RT_PTR_ALIGN_OFFSET,
    MB_RT_STR_MIN,
    MB_RT_ITER_LOOP,
    MB_RT_SIMD_CONCAT_SWIZZLE,
    MB_RT_HASH,
    MB_RT_SLICE_ROTATE,
    MB_RT_SLICE_SWAP_WITH_SLICE,
    MB_RT_ORD_IS_EQ,
    MB_RT_ORD_IS_NE,
    MB_RT_ORD_IS_LT,
    MB_RT_ORD_IS_LE,
    MB_RT_ORD_IS_GT,
    MB_RT_ORD_IS_GE,
    MB_RT_NUM_REM_EUCLID,
    MB_RT_NUM_DIV_EUCLID,
    MB_RT_NUM_SIGNUM,
    MB_RT_FLOAT_COPYSIGN,
    MB_RT_FLOAT_PARTIAL_CMP,
    MB_RT_INT_CHECKED_DIV,
    MB_RT_INT_CHECKED_REM,
    MB_RT_INT_CHECKED_DIV_EUCLID,
    MB_RT_INT_CHECKED_ABS,
    MB_RT_INT_CHECKED_ILOG2,
    MB_RT_INT_ILOG2,
    MB_RT_INT_FROM_STR_RADIX,
    MB_RT_PARSE_INT_KIND,
} MbRtMethodKind;

typedef enum MbExprKind {
    MB_EXPR_UNIT = 0,
    MB_EXPR_INT,
    MB_EXPR_FLOAT,
    MB_EXPR_BOOL,
    MB_EXPR_CHAR,
    MB_EXPR_STR,
    MB_EXPR_BYTE_STR,
    MB_EXPR_IDENT,
    MB_EXPR_PATH,
    MB_EXPR_UNARY,
    MB_EXPR_BINARY,
    MB_EXPR_CAST,
    MB_EXPR_CALL,
    MB_EXPR_METHOD_CALL,
    MB_EXPR_FIELD,
    MB_EXPR_TUPLE_INDEX,
    MB_EXPR_INDEX,
    MB_EXPR_STRUCT_LIT,
    MB_EXPR_ARRAY_LIT,
    MB_EXPR_TUPLE,
    MB_EXPR_RANGE,
    MB_EXPR_BLOCK,
    MB_EXPR_IF,
    MB_EXPR_WHILE,
    MB_EXPR_FOR,
    MB_EXPR_LOOP,
    MB_EXPR_MATCH,
    MB_EXPR_BREAK,
    MB_EXPR_CONTINUE,
    MB_EXPR_RETURN,
    MB_EXPR_TRY,
    MB_EXPR_CLOSURE,
    MB_EXPR_PRINT
} MbExprKind;

typedef enum MbFormatKind {
    MB_FMT_DISPLAY,
    MB_FMT_DEBUG,
    MB_FMT_DEBUG_ALTERNATE,
    MB_FMT_LOWER_HEX,
    MB_FMT_UPPER_HEX,
    MB_FMT_KIND_COUNT
} MbFormatKind;

/* Format placeholder tokens pack the argument index above the format spec. */
#define MB_FMT_SPEC_BITS 32u
#define MB_FMT_ZERO_PAD UINT64_C(8)
#define MB_FMT_LEFT UINT64_C(16)
#define MB_FMT_RIGHT UINT64_C(32)
#define MB_FMT_PREFIX UINT64_C(64)
#define MB_FMT_HEX_DEBUG UINT64_C(128)
#define MB_FMT_PRECISION UINT64_C(256)
#define MB_FMT_WIDTH_SHIFT 9u
#define MB_FMT_WIDTH_MAX (UINT32_MAX >> MB_FMT_WIDTH_SHIFT)

static inline size_t mb_fmt_arg_index(uint64_t placeholder) {
    return (size_t)(placeholder >> MB_FMT_SPEC_BITS);
}

static inline MbFormatKind mb_fmt_kind(uint64_t placeholder) {
    return (MbFormatKind)(placeholder & UINT64_C(7));
}

static inline uint32_t mb_fmt_width(uint64_t placeholder) {
    return (uint32_t)placeholder >> MB_FMT_WIDTH_SHIFT;
}

static inline bool mb_fmt_align_left(uint64_t placeholder, bool numeric) {
    return (placeholder & (MB_FMT_LEFT | MB_FMT_RIGHT)) == 0u ? !numeric : (placeholder & MB_FMT_LEFT) != 0u;
}

static inline bool mb_fmt_zero_pad(uint64_t placeholder) {
    return (placeholder & MB_FMT_ZERO_PAD) != 0u;
}

typedef struct MbElementImpl {
    const MbType *ty;
    int32_t fn;
    struct MbElementImpl *next;
} MbElementImpl;

typedef struct MbHashPlan {
    int32_t writes[MB_PRIM_NEVER + 1u];
    MbElementImpl *impls;
} MbHashPlan;

struct MbExpr {
    MbExprKind kind;
    MbSpan span;

    /* Literals / names / paths */
    uint64_t int_val;
    uint64_t int_val_hi;
    MbPrimKind int_suffix;
    bool bool_val;
    uint32_t char_val;
    MbStr str_val;
    MbStr name;
    MbStr *path_segs;
    size_t path_seg_count;
    MbType **type_args;
    size_t type_arg_count;
    size_t path_type_arg_seg_count; /* Number of path segments before the final turbofish. */
    MbType **path_qualifier_type_args;
    size_t path_qualifier_type_arg_count;

    /* Unary / Binary / Cast / Range / Tuple index */
    MbUnOp un_op;
    MbBinOp bin_op;
    MbExpr *lhs;
    MbExpr *rhs;
    MbType *cast_ty;
    MbType *qual_trait_ty; /* explicit trait in `<Type as Trait>::item` */
    uint32_t tuple_idx;
    bool range_inclusive;

    /* Call / Method / Print */
    MbExpr *callee;
    MbExpr **args;
    size_t arg_count;
    bool print_newline;
    MbStr print_fmt;

    /* Struct / Array / Tuple literals */
    MbFieldInit *fields;
    size_t field_count;
    bool has_default_rest;
    MbExpr *struct_base; /* `..base` in struct update syntax */
    MbExpr **elems;
    size_t elem_count;
    bool is_array_repeat;
    bool is_vec_list;
    uint64_t repeat_count;
    MbExpr *repeat_count_expr; /* non-NULL when repeat count is a const/path expr `[x; N]` */

    /* Control flow / blocks / for / closure */
    MbStmt **stmts;
    size_t stmt_count;
    MbExpr *tail;
    bool is_const_block;
    bool is_pipe_block; /* A synthesized call still requires statement and arm separators. */
    MbExpr *cond;
    MbStr label;          /* optional `'lbl` for labeled loop/while/for/block/break/continue */
    MbPat *let_pat;       /* non-NULL for `if let Pat = scrut` and `while let Pat = scrut` */
    MbExpr *let_scrut;
    MbExpr *let_guard;    /* optional `&& cond` after `if let Pat = scrut` */
    MbExpr *then_branch;
    MbExpr *else_branch;
    MbMatchArm *arms;
    size_t arm_count;
    MbPat *for_pat;
    MbParam *closure_params;
    size_t closure_param_count;
    MbUsingParam *closure_usings;
    size_t closure_using_count;
    bool closure_explicit_empty_using;
    MbType *closure_ret_ty;
    bool closure_is_move;

    /* Populated by resolve.c */
    MbType *resolved_ty;
    MbStr resolved_ident_c_name; /* non-empty if ident resolves to module-prefixed const/static */
    MbStr const_enum_owner;
    int32_t resolved_fn_idx;
    int32_t resolved_alt_fn_idx;
    struct MbExpr *element_clone_plan;
    MbExpr *container_init; /* Constructor call for a collection macro expansion. */
    struct MbExpr **format_children; /* Derived Debug fields in declaration order. */
    int32_t resolved_struct_idx;
    int32_t resolved_enum_idx;
    int32_t resolved_variant_idx;
    int32_t resolved_closure_id;
    int32_t resolved_closure_call_id;
    int32_t resolved_try_ret_enum_idx;
    const struct MbItem *resolved_dyn_method;
    int32_t resolved_const_item_idx;
    void *resolved_const_cval; /* MbConstVal* evaluated via const_eval.c for const init subexprs */
    bool pre_resolved;
    bool is_auto_deref;
    bool is_prim_const;
    uint64_t prim_const_u64;
    int64_t prim_const_i64;
    bool is_try_option;
    bool is_method_self_ref;
    bool is_method_self_mut;
    bool is_compound_assign; /* Trait assignment call: capture the receiver place before RHS. */
    bool receiver_is_ptr;
    bool projection_moves; /* A value read of this source projection moves its referent. */
    bool clear_moved_place; /* Consumed local or direct field chain, safe to zero after transfer. */
    bool projection_reborrow_mut; /* The containing place permits exclusive access. */
    bool is_slice_len;
    bool is_array_index;
    bool is_slice_range_index;
    bool is_index_mutable;
    bool for_is_range;
    bool for_is_rev_range;
    bool for_is_chunks;
    bool for_is_enum_chunks;
    bool for_is_zip_chunks;
    bool for_is_zip_mut_chunks;
    bool for_is_zip_imm_chunks_mut;
    bool for_is_zip_mut_arr;
    bool for_is_zip_mut_mut_arr;
    bool for_is_array;
    bool for_is_enumerate;
    bool for_is_char_indices;
    bool for_is_chars;
    bool for_is_str_split;
    bool for_bind_by_val;
    uint64_t resolved_array_len;
    MbType *for_elem_ty;
    MbRtMethodKind rt_method;
    MbType *rt_extra_ty; /* auxiliary resolved type e.g. Option<T> or cast target */
    MbStr rt_name; /* field for offset_of, source file for Location::caller */
    union {
        uint64_t *simd_swizzle; /* validated Self::INDEX for concat_swizzle */
        MbHashPlan *hash;
        MbElementImpl *equality;
    } rt_indices;
    MbUsingArg *resolved_using_args;
    size_t resolved_using_arg_count;
    MbDropWith *resolved_drop_with; /* Explicit drop or discarded assignment RHS. */
    MbStr *closure_cap_names;
    MbStr *closure_cap_c_names;
    bool *closure_cap_by_ptr;
    size_t closure_cap_count;
};

typedef struct MbItem MbItem;

typedef enum MbStmtKind {
    MB_STMT_LET = 0,
    MB_STMT_EXPR,
    MB_STMT_ITEM
} MbStmtKind;

struct MbStmt {
    MbStmtKind kind;
    MbSpan span;
    MbStr name;
    bool is_mut;
    bool is_using_let;
    MbPat *pat; /* non-NULL for pattern destructuring / `let Pat = expr else { ... };` */
    MbType *ty;
    MbExpr *init;
    MbExpr *else_branch; /* non-NULL for `let Pat = expr else { ... };` */
    MbExpr *expr;
    MbItem *item; /* MB_STMT_ITEM: block-local struct/enum/const/static/type/use/fn/impl */
    bool has_semi;
    /* Populated by resolve.c */
    MbType *resolved_ty;
    MbStr resolved_c_name;
    MbDropWith *resolved_drop_with; /* Contextual teardown selected at the binding. */
};

typedef enum MbSelfKind {
    MB_SELF_NONE = 0,
    MB_SELF_VAL,
    MB_SELF_REF,
    MB_SELF_REF_MUT
} MbSelfKind;

typedef struct MbUseEntry {
    MbStr *segs;
    size_t seg_count;
    MbStr alias;
    bool is_glob;
    bool is_type_only; /* A grouped `self` import has no value-namespace binding. */
    MbSpan span;
} MbUseEntry;

typedef struct MbAssocType {
    MbStr name;
    MbGenericParam *generics;
    size_t generic_count;
    MbType *ty; /* NULL in trait declaration unless defaulted */
    MbTraitBound *bounds;
    size_t bound_count;
    MbSpan span;
} MbAssocType;

typedef enum MbItemKind {
    MB_ITEM_STRUCT = 0,
    MB_ITEM_ENUM,
    MB_ITEM_CONST,
    MB_ITEM_STATIC,
    MB_ITEM_TYPE_ALIAS,
    MB_ITEM_FN,
    MB_ITEM_TRAIT,
    MB_ITEM_IMPL,
    MB_ITEM_MOD,
    MB_ITEM_USE
} MbItemKind;

typedef struct MbErasedBody {
    MbStr name; /* Before monomorphization and mangling. */
    MbStr filename;
} MbErasedBody;

struct MbItem {
    MbItemKind kind;
    MbSpan span;
    bool resolve_failed;
    bool is_pub;
    bool is_mut;        /* MB_ITEM_STATIC */
    bool is_const_fn;   /* MB_ITEM_FN */
    bool is_unsafe;     /* MB_ITEM_FN */
    bool is_default;    /* MB_ITEM_FN or MB_ITEM_IMPL */
    bool derives_default; /* MB_ITEM_STRUCT */
    bool derives_copy;  /* MB_ITEM_STRUCT or MB_ITEM_ENUM */
    bool derives_debug;
    bool derives_clone; /* MB_ITEM_STRUCT or MB_ITEM_ENUM */
    bool derives_ord;
    bool derives_partial_eq;
    bool is_linear;     /* #[blaze::linear] */
    bool is_consumes;   /* #[blaze::consumes] discharges ownership of self. */
    MbDropWith *resolved_self_drop_with;
    bool is_provide;    /* #[blaze::provide] on a trait */
    bool is_drop_with;  /* #[blaze::drop_with] on a trait */
    MbStr debug_name;   /* Source name for a derived Debug impl. */
    bool format_as_field; /* Synthetic numeric wrapper forwards formatting to its sole field. */
    MbStr name;         /* local name (or mangled name once concrete) */
    MbStr mod_prefix;   /* module C prefix e.g. "" or "math__" */

    /* Generics */
    MbGenericParam *generics;
    size_t generic_count;
    MbGenericParam *outer_where_params; /* Method predicates on enclosing type parameters. */
    size_t outer_where_param_count;
    MbType **inst_type_args;
    size_t inst_type_arg_count;
    MbStr inst_struct_name; /* Unmangled declaration name, excluding generic arguments. */
    bool is_prelude_instance;

    /* Struct / Union */
    int32_t field_default_mod_id;
    MbFieldDecl *fields;
    size_t field_count;
    bool is_tuple_struct;
    uint32_t repr_align; /* Minimum alignment requested by repr(align(N)), zero if absent. */
    bool repr_c; /* Independent of the tag width in repr(C, integer). */
    MbPrimKind repr_tag_prim; /* Integer or C repr, MB_PRIM_NONE for default layout. */
    bool is_unit_struct;
    bool is_phantom_data; /* Built-in marker has size zero even in aggregate layouts. */
    MbType *atomic_storage; /* Private scalar representation of a runtime atomic. */
    bool borrows_captures; /* Non-move closure fields do not own the captured storage. */
    bool is_dst_struct;
    bool is_union;

    /* Resolved core::ops::Drop method for a concrete struct or enum. */
    bool drop_needed;
    struct MbItem *drop_method;

    /* Enum */
    MbVariantDecl *variants;
    size_t variant_count;
    bool is_option_enum;
    bool is_result_enum;

    /* Const / Static */
    MbType *const_ty;
    MbExpr *const_val;
    int64_t resolved_const_i64;
    uint64_t resolved_const_u64;
    bool has_resolved_const_int;
    void *resolved_const_cval; /* optional MbConstVal* from const_eval.c for array/struct consts */
    bool is_anon_const;

    /* Type alias */
    MbType *alias_ty;

    /* Fn / Method */
    MbStr impl_type;
    MbStr trait_name;
    MbSelfKind self_kind;
    MbParam *params;
    size_t param_count;
    MbUsingParam *usings;
    size_t using_count;
    bool explicit_empty_using; /* An explicit `using {}` suppresses inherited capabilities. */
    MbType *ret_ty;
    MbExpr *body; /* Only evaluable bodies have an expression. */
    const MbErasedBody *comptime_erased;
    bool is_closure_fn;
    int32_t closure_id;

    /* Impl / Trait */
    MbPathRef trait_path; /* empty seg_count for inherent impl */
    MbType *trait_ty;
    MbType *impl_target_ty;
    MbItem **methods;
    size_t method_count;
    MbAssocType *assoc_types;
    size_t assoc_type_count;
    MbItem **assoc_consts;
    size_t assoc_const_count;

    /* Module source, retained on resolved functions and initializers for diagnostics. */
    const char *mod_filename;
    /* Mod */
    MbItem **mod_items;
    size_t mod_item_count;
    bool is_extern_crate;
    bool is_extern_c;

    /* Use */
    MbUseEntry *use_entries;
    size_t use_entry_count;
};

/* Only primitive-only repr places the tag inside each variant struct. */
static inline bool mb_enum_tag_in_variant(const MbItem *en) {
    return !en->repr_c && en->repr_tag_prim != MB_PRIM_NONE;
}

/* For default layout the C backend stores dense variant indices. */
static inline MbPrimKind mb_enum_tag_prim(const MbItem *en) {
    return en->repr_tag_prim == MB_PRIM_NONE ? MB_PRIM_U32 : en->repr_tag_prim;
}

static inline MbPrimKind mb_enum_discriminant_prim(const MbItem *en) {
    return en->repr_tag_prim == MB_PRIM_NONE ? MB_PRIM_ISIZE : en->repr_tag_prim;
}

static inline bool mb_enum_unsigned_repr(const MbItem *en) {
    MbPrimKind p = en->repr_tag_prim;
    return p == MB_PRIM_U8 || p == MB_PRIM_U16 || p == MB_PRIM_U32 ||
           p == MB_PRIM_U64 || p == MB_PRIM_USIZE;
}

static inline int64_t mb_i64_from_bits(uint64_t bits) {
    return bits <= (uint64_t)INT64_MAX ? (int64_t)bits : -1 - (int64_t)~bits;
}

static inline bool mb_fn_has_definition(const MbItem *fn) {
    return fn->body != NULL || fn->comptime_erased != NULL;
}

typedef struct MbReflectType {
    uint64_t id;
    const MbType *ty;
    const MbItem *definition;
} MbReflectType;

typedef struct MbModule {
    const char *filename;
    MbItem **items;
    size_t item_count;
} MbModule;

#endif /* MBLAZE_AST_H */
