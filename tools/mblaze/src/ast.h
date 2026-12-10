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
    MB_TY_REF,
    MB_TY_SLICE,
    MB_TY_ARRAY
} MbTypeKind;

typedef struct MbType MbType;

struct MbType {
    MbTypeKind kind;
    MbSpan span;
    MbPrimKind prim;
    MbStr name;             /* MB_TY_NAMED */
    bool is_mut;            /* MB_TY_REF, MB_TY_SLICE */
    MbType *inner;          /* MB_TY_REF, MB_TY_SLICE, MB_TY_ARRAY */
    uint64_t array_len;     /* MB_TY_ARRAY */
    MbStr array_len_const;  /* MB_TY_ARRAY if length is a const ident */
    /* Populated by resolve.c */
    int32_t resolved_sym_idx;
    bool is_enum_ty;
    bool is_builtin_bump;
};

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
    MB_PAT_VARIANT
} MbPatKind;

typedef struct MbPat {
    MbPatKind kind;
    MbSpan span;
    bool is_neg;
    uint64_t int_val;
    bool bool_val;
    uint8_t char_val;
    MbStr name;             /* MB_PAT_IDENT */
    MbStr enum_name;        /* MB_PAT_VARIANT */
    MbStr variant_name;     /* MB_PAT_VARIANT */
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
} MbPat;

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

typedef enum MbRtMethodKind {
    MB_RT_NONE = 0,
    MB_RT_BUMP_NEW,
    MB_RT_BUMP_ALLOC_U8,
    MB_RT_BUMP_ALLOC_U32,
    MB_RT_BUMP_ALLOC_U64,
    MB_RT_BUMP_ALLOC_I64,
    MB_RT_BUMP_USED,
    MB_RT_BUMP_FREE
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
    MB_EXPR_INDEX,
    MB_EXPR_STRUCT_LIT,
    MB_EXPR_ARRAY_LIT,
    MB_EXPR_BLOCK,
    MB_EXPR_IF,
    MB_EXPR_WHILE,
    MB_EXPR_LOOP,
    MB_EXPR_MATCH,
    MB_EXPR_BREAK,
    MB_EXPR_CONTINUE,
    MB_EXPR_RETURN,
    MB_EXPR_PRINT
} MbExprKind;

struct MbExpr {
    MbExprKind kind;
    MbSpan span;

    /* Literals / names */
    uint64_t int_val;
    MbPrimKind int_suffix;
    bool bool_val;
    uint8_t char_val;
    MbStr str_val;
    MbStr name;
    MbStr path_base;
    MbStr path_member;

    /* Unary / Binary / Cast */
    MbUnOp un_op;
    MbBinOp bin_op;
    MbExpr *lhs;
    MbExpr *rhs;
    MbType *cast_ty;

    /* Call / Method / Print */
    MbExpr *callee;
    MbExpr **args;
    size_t arg_count;
    bool print_newline;
    MbStr print_fmt;

    /* Struct / Array literals */
    MbFieldInit *fields;
    size_t field_count;
    MbExpr **elems;
    size_t elem_count;
    bool is_array_repeat;
    uint64_t repeat_count;

    /* Control flow / blocks */
    MbStmt **stmts;
    size_t stmt_count;
    MbExpr *tail;
    MbExpr *cond;
    MbExpr *then_branch;
    MbExpr *else_branch;
    MbMatchArm *arms;
    size_t arm_count;

    /* Populated by resolve.c */
    MbType *resolved_ty;
    int32_t resolved_fn_idx;
    int32_t resolved_struct_idx;
    int32_t resolved_enum_idx;
    int32_t resolved_variant_idx;
    bool is_method_self_ref;
    bool is_method_self_mut;
    bool receiver_is_ptr;
    bool is_slice_len;
    bool is_array_index;
    uint64_t resolved_array_len;
    MbRtMethodKind rt_method;
    MbUsingArg *resolved_using_args;
    size_t resolved_using_arg_count;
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

typedef struct MbParam {
    MbStr name;
    bool is_mut;
    MbType *ty;
    MbSpan span;
} MbParam;

typedef struct MbUsingParam {
    MbStr name;
    MbType *ty;
    MbSpan span;
} MbUsingParam;

typedef enum MbItemKind {
    MB_ITEM_STRUCT = 0,
    MB_ITEM_ENUM,
    MB_ITEM_CONST,
    MB_ITEM_FN,
    MB_ITEM_IMPL
} MbItemKind;

typedef struct MbItem MbItem;

struct MbItem {
    MbItemKind kind;
    MbSpan span;
    bool is_pub;
    MbStr name;

    /* Struct */
    MbFieldDecl *fields;
    size_t field_count;

    /* Enum */
    MbVariantDecl *variants;
    size_t variant_count;

    /* Const */
    MbType *const_ty;
    MbExpr *const_val;
    int64_t resolved_const_i64;
    uint64_t resolved_const_u64;
    bool has_resolved_const_int;

    /* Fn / Method */
    MbStr impl_type;
    MbSelfKind self_kind;
    MbParam *params;
    size_t param_count;
    MbUsingParam *usings;
    size_t using_count;
    MbType *ret_ty;
    MbExpr *body;

    /* Impl */
    MbItem **methods;
    size_t method_count;
};

typedef struct MbModule {
    const char *filename;
    MbItem **items;
    size_t item_count;
} MbModule;

#endif /* MBLAZE_AST_H */
