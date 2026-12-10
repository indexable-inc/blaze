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
    MB_PRIM_USIZE,
    MB_PRIM_I8,
    MB_PRIM_I16,
    MB_PRIM_I32,
    MB_PRIM_I64,
    MB_PRIM_ISIZE,
    MB_PRIM_STR
} MbPrimKind;

typedef enum MbTypeKind {
    MB_TY_PRIM = 0,
    MB_TY_NAMED,
    MB_TY_TYPE_PARAM,
    MB_TY_REF,
    MB_TY_RAW_PTR,
    MB_TY_SLICE,
    MB_TY_ARRAY,
    MB_TY_TUPLE
} MbTypeKind;

typedef struct MbType MbType;

struct MbType {
    MbTypeKind kind;
    MbSpan span;
    MbPrimKind prim;
    MbStr name;             /* MB_TY_NAMED (final / mangled name), MB_TY_TYPE_PARAM */
    MbStr *path_segs;       /* MB_TY_NAMED optional multi-segment path */
    size_t path_seg_count;
    MbType **type_args;     /* MB_TY_NAMED generic args, MB_TY_TUPLE elements */
    size_t type_arg_count;
    bool is_mut;            /* MB_TY_REF, MB_TY_RAW_PTR, MB_TY_SLICE */
    MbType *inner;          /* MB_TY_REF, MB_TY_RAW_PTR, MB_TY_SLICE, MB_TY_ARRAY */
    uint64_t array_len;     /* MB_TY_ARRAY */
    MbStr array_len_const;  /* MB_TY_ARRAY if length is a const ident */
    /* Populated by resolve.c */
    int32_t resolved_sym_idx;
    bool is_enum_ty;
    bool is_builtin_bump;
    int32_t closure_id;     /* >= 0 if this named struct is a synthesized closure */
};

typedef struct MbPathRef {
    MbStr *segs;
    size_t seg_count;
    MbSpan span;
} MbPathRef;

typedef struct MbGenericParam {
    MbStr name;
    MbPathRef *bounds;
    size_t bound_count;
    MbSpan span;
} MbGenericParam;

typedef enum MbUnOp {
    MB_UN_NEG = 0,
    MB_UN_NOT,
    MB_UN_DEREF,
    MB_UN_REF,
    MB_UN_REF_MUT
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

typedef struct MbFieldDecl {
    MbStr name;
    MbType *ty;
    MbSpan span;
} MbFieldDecl;

typedef struct MbVariantDecl {
    MbStr name;
    MbVariantKind kind;
    MbSpan span;
    MbType **tuple_tys;
    size_t tuple_count;
    MbFieldDecl *fields;
    size_t field_count;
} MbVariantDecl;

typedef struct MbFieldPat {
    MbStr field_name;
    MbStr bind_name;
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
    MB_PAT_VARIANT
} MbPatKind;

typedef struct MbPat MbPat;

struct MbPat {
    MbPatKind kind;
    MbSpan span;
    bool is_neg;
    bool is_mut;
    uint64_t int_val;
    bool bool_val;
    uint8_t char_val;
    MbStr name;             /* MB_PAT_IDENT */
    MbPat *inner;           /* MB_PAT_REF */
    MbPat **sub_pats;       /* MB_PAT_TUPLE */
    size_t sub_pat_count;
    MbStr *path_segs;       /* MB_PAT_VARIANT (e.g. [Enum, Variant] or [Some]) */
    size_t path_seg_count;
    MbVariantKind var_kind; /* MB_PAT_VARIANT */
    MbStr *tuple_binds;     /* MB_PAT_VARIANT tuple */
    size_t tuple_bind_count;
    MbFieldPat *field_pats; /* MB_PAT_VARIANT struct */
    size_t field_pat_count;
    /* Populated by resolve.c */
    int32_t resolved_enum_idx;
    int32_t resolved_variant_idx;
    MbType **resolved_bind_tys;
    MbType *resolved_ident_ty;
};

typedef struct MbExpr MbExpr;
typedef struct MbStmt MbStmt;

typedef struct MbFieldInit {
    MbStr name;
    MbExpr *value;
    MbSpan span;
} MbFieldInit;

typedef struct MbMatchArm {
    MbPat *pat;
    MbExpr *body;
    MbSpan span;
} MbMatchArm;

typedef struct MbUsingArg {
    MbStr var_name;
    bool take_addr;
} MbUsingArg;

typedef struct MbParam {
    MbStr name;
    bool is_mut;
    MbType *ty; /* nullable for closure params */
    MbSpan span;
} MbParam;

typedef enum MbRtMethodKind {
    MB_RT_NONE = 0,
    MB_RT_BUMP_NEW,
    MB_RT_BUMP_ALLOC_U8,
    MB_RT_BUMP_ALLOC_U32,
    MB_RT_BUMP_ALLOC_U64,
    MB_RT_BUMP_ALLOC_I64,
    MB_RT_BUMP_USED,
    MB_RT_BUMP_FREE,
    MB_RT_PTR_IS_NULL,
    MB_RT_PTR_ADD,
    MB_RT_PTR_SUB,
    MB_RT_PTR_READ,
    MB_RT_PTR_WRITE,
    MB_RT_SLICE_AS_PTR,
    MB_RT_SLICE_AS_MUT_PTR
} MbRtMethodKind;

typedef enum MbExprKind {
    MB_EXPR_UNIT = 0,
    MB_EXPR_INT,
    MB_EXPR_BOOL,
    MB_EXPR_CHAR,
    MB_EXPR_STR,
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

struct MbExpr {
    MbExprKind kind;
    MbSpan span;

    /* Literals / names / paths */
    uint64_t int_val;
    MbPrimKind int_suffix;
    bool bool_val;
    uint8_t char_val;
    MbStr str_val;
    MbStr name;
    MbStr *path_segs;
    size_t path_seg_count;
    MbType **type_args;
    size_t type_arg_count;

    /* Unary / Binary / Cast / Range / Tuple index */
    MbUnOp un_op;
    MbBinOp bin_op;
    MbExpr *lhs;
    MbExpr *rhs;
    MbType *cast_ty;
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
    MbExpr **elems;
    size_t elem_count;
    bool is_array_repeat;
    uint64_t repeat_count;

    /* Control flow / blocks / for / closure */
    MbStmt **stmts;
    size_t stmt_count;
    MbExpr *tail;
    MbExpr *cond;
    MbExpr *then_branch;
    MbExpr *else_branch;
    MbMatchArm *arms;
    size_t arm_count;
    MbPat *for_pat;
    MbParam *closure_params;
    size_t closure_param_count;
    MbType *closure_ret_ty;
    bool closure_is_move;

    /* Populated by resolve.c */
    MbType *resolved_ty;
    MbStr resolved_ident_c_name; /* non-empty if ident resolves to module-prefixed const/static */
    int32_t resolved_fn_idx;
    int32_t resolved_struct_idx;
    int32_t resolved_enum_idx;
    int32_t resolved_variant_idx;
    int32_t resolved_closure_id;
    int32_t resolved_closure_call_id;
    int32_t resolved_try_ret_enum_idx;
    bool is_try_option;
    bool is_method_self_ref;
    bool is_method_self_mut;
    bool receiver_is_ptr;
    bool is_slice_len;
    bool is_array_index;
    bool for_is_range;
    bool for_is_array;
    bool for_bind_by_val;
    uint64_t resolved_array_len;
    MbType *for_elem_ty;
    MbRtMethodKind rt_method;
    MbUsingArg *resolved_using_args;
    size_t resolved_using_arg_count;
    MbStr *closure_cap_names;
    size_t closure_cap_count;
};

typedef enum MbStmtKind {
    MB_STMT_LET = 0,
    MB_STMT_EXPR
} MbStmtKind;

struct MbStmt {
    MbStmtKind kind;
    MbSpan span;
    MbStr name;
    bool is_mut;
    MbPat *pat; /* non-NULL for tuple destructuring `let (a, b) = ...;` */
    MbType *ty;
    MbExpr *init;
    MbExpr *expr;
    bool has_semi;
    /* Populated by resolve.c */
    MbType *resolved_ty;
};

typedef enum MbSelfKind {
    MB_SELF_NONE = 0,
    MB_SELF_VAL,
    MB_SELF_REF,
    MB_SELF_REF_MUT
} MbSelfKind;

typedef struct MbUsingParam {
    MbStr name;
    MbType *ty;
    MbSpan span;
} MbUsingParam;

typedef struct MbUseEntry {
    MbStr *segs;
    size_t seg_count;
    MbStr alias;
    MbSpan span;
} MbUseEntry;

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

typedef struct MbItem MbItem;

struct MbItem {
    MbItemKind kind;
    MbSpan span;
    bool is_pub;
    bool is_mut;        /* MB_ITEM_STATIC */
    bool is_const_fn;   /* MB_ITEM_FN */
    bool is_unsafe;     /* MB_ITEM_FN */
    MbStr name;         /* local name (or mangled name once concrete) */
    MbStr mod_prefix;   /* module C prefix e.g. "" or "math__" */

    /* Generics */
    MbGenericParam *generics;
    size_t generic_count;

    /* Struct */
    MbFieldDecl *fields;
    size_t field_count;
    bool is_tuple_struct;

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
    MbType *ret_ty;
    MbExpr *body; /* NULL for required trait method declarations */
    bool is_closure_fn;
    int32_t closure_id;

    /* Impl / Trait */
    MbPathRef trait_path; /* empty seg_count for inherent impl */
    MbType *impl_target_ty;
    MbItem **methods;
    size_t method_count;

    /* Mod */
    MbItem **mod_items;
    size_t mod_item_count;

    /* Use */
    MbUseEntry *use_entries;
    size_t use_entry_count;
};

typedef struct MbModule {
    const char *filename;
    MbItem **items;
    size_t item_count;
} MbModule;

#endif /* MBLAZE_AST_H */
