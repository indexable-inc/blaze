#ifndef MBLAZE_DROP_MATCH_H
#define MBLAZE_DROP_MATCH_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/*
 * mblaze ISO C99 Pattern-Match Decision-Tree Compiler &
 * Deterministic Drop / DropWith<Alloc> Scope-Exit Elaborator
 *
 * Self-contained, strict ISO C99 (zero POSIX extensions, zero external
 * link dependencies beyond libc).
 *
 * Part 1: Maranget-style pattern-match decision-tree compiler with:
 *   - Wildcard (_), bindings (x, mut x, ref x, ref mut x, x @ subpat)
 *   - Integer (signed/unsigned), bool, char, string slice literals
 *   - Inclusive & exclusive ranges (lo..=hi, lo..hi) on ints & chars
 *   - Enum variants (unit, tuple, struct fields) with exhaustiveness
 *   - Struct & tuple destructuring
 *   - Slice patterns ([], [a], [head, rest @ .., tail]) with length checks
 *   - Nested or-patterns (A | B | C) with binding consistency validation
 *   - Match guards (if cond) with DAG-shared fallthrough (zero tree blowup)
 *   - Exhaustiveness & unreachable-arm diagnostics
 *   - Clean, flat, strict-C99 pretty-printer
 *
 * Part 2: Deterministic reverse-declaration-order Drop / DropWith<Alloc>:
 *   - Lexical block scopes, labeled blocks, labeled/unlabeled loops
 *   - Static & dynamic move/init tracking (Uninit, Live, Moved, MaybeLive)
 *     emitting C99 `bool __drop_flag_N` only when statically unknown
 *   - Drop glue kinds: None (elided with zero noise), DropFn, DropWithAlloc
 *   - Exact LIFO reverse-declaration-order drops on:
 *       * Normal block exit (and value-producing block tail)
 *       * `return [expr];` (evaluate expr into temp first, drop all scopes)
 *       * `break ['label] [expr];` and `continue ['label];` (only scopes
 *         inside target loop, respecting loop-header locals on continue)
 *       * `?` early return on Option / Result
 *       * Variable reassignment (`x = new_val;`, evaluate rhs first, drop
 *         old value iff Live / MaybeLive, skip iff Moved / Uninit)
 */

/* =========================================================================
 * Shared Growable C99 String Buffer
 * ========================================================================= */

typedef struct MbDmBuf {
    char *data;
    size_t len;
    size_t cap;
    bool oom;
} MbDmBuf;

void mb_dm_buf_init(MbDmBuf *buf);
void mb_dm_buf_free(MbDmBuf *buf);
void mb_dm_buf_clear(MbDmBuf *buf);
void mb_dm_buf_putc(MbDmBuf *buf, char c);
void mb_dm_buf_putn(MbDmBuf *buf, const char *s, size_t n);
void mb_dm_buf_puts(MbDmBuf *buf, const char *s);
void mb_dm_buf_put_i64(MbDmBuf *buf, int64_t v);
void mb_dm_buf_put_u64(MbDmBuf *buf, uint64_t v);
void mb_dm_buf_put_indent(MbDmBuf *buf, uint32_t level);
const char *mb_dm_buf_cstr(const MbDmBuf *buf);

/* =========================================================================
 * PART 1: Pattern-Match Decision-Tree Compiler
 * ========================================================================= */

typedef enum MbDmBindMode {
    MB_DM_BIND_VALUE = 0,   /* x */
    MB_DM_BIND_MUT,         /* mut x */
    MB_DM_BIND_REF,         /* ref x */
    MB_DM_BIND_REF_MUT      /* ref mut x */
} MbDmBindMode;

typedef enum MbDmVariantKind {
    MB_DM_VAR_UNIT = 0,
    MB_DM_VAR_TUPLE,
    MB_DM_VAR_STRUCT
} MbDmVariantKind;

typedef enum MbDmPatKind {
    MB_DM_PAT_WILDCARD = 0,
    MB_DM_PAT_BIND,
    MB_DM_PAT_INT,
    MB_DM_PAT_BOOL,
    MB_DM_PAT_CHAR,
    MB_DM_PAT_STR,
    MB_DM_PAT_RANGE,
    MB_DM_PAT_VARIANT,
    MB_DM_PAT_STRUCT,
    MB_DM_PAT_TUPLE,
    MB_DM_PAT_SLICE,
    MB_DM_PAT_OR
} MbDmPatKind;

typedef struct MbDmPat MbDmPat;

typedef struct MbDmFieldPat {
    const char *field_name;
    const MbDmPat *pat;
} MbDmFieldPat;

struct MbDmPat {
    MbDmPatKind kind;

    /* MB_DM_PAT_BIND */
    const char *bind_name;
    const char *bind_c_type; /* C99 type for emitted binding decl (e.g. "int64_t") */
    MbDmBindMode bind_mode;
    const MbDmPat *subpat;   /* NULL for bare `x`, non-NULL for `x @ subpat` */

    /* MB_DM_PAT_INT / MB_DM_PAT_BOOL / MB_DM_PAT_CHAR */
    int64_t int_val;
    uint64_t uint_val;
    bool is_unsigned;
    bool bool_val;
    uint32_t char_val;

    /* MB_DM_PAT_STR */
    const char *str_val;
    size_t str_len;

    /* MB_DM_PAT_RANGE */
    int64_t range_lo_i;
    int64_t range_hi_i;
    uint64_t range_lo_u;
    uint64_t range_hi_u;
    bool range_inclusive;    /* true: lo..=hi, false: lo..hi */
    bool range_is_char;
    bool range_is_unsigned;

    /* MB_DM_PAT_VARIANT */
    const char *enum_name;
    const char *variant_name;
    const char *tag_c_expr;  /* optional C99 tag expr (e.g. "Expr__TAG_Lit"); falls back to tag_val */
    uint32_t tag_val;
    uint32_t total_variants; /* >0 enables enum exhaustiveness checking */
    MbDmVariantKind variant_kind;

    /* MB_DM_PAT_STRUCT */
    const char *struct_name;
    bool struct_has_rest;

    /* Sub-patterns for TUPLE, VARIANT(TUPLE), OR */
    const MbDmPat *const *sub_pats;
    size_t sub_pat_count;

    /* Named field patterns for STRUCT, VARIANT(STRUCT) */
    const MbDmFieldPat *field_pats;
    size_t field_pat_count;

    /* MB_DM_PAT_SLICE: [prefix..., rest @ .., suffix...] */
    const MbDmPat *const *slice_prefix;
    size_t slice_prefix_count;
    bool slice_has_rest;
    const char *slice_rest_name;    /* NULL for anonymous `..`, non-NULL for `rest @ ..` */
    const char *slice_rest_c_type;  /* C99 slice struct type for rest subslice literal */
    MbDmBindMode slice_rest_mode;
    const MbDmPat *const *slice_suffix;
    size_t slice_suffix_count;
};

/* Optional enum metadata so non-exhaustive diagnostics name exact missing variants */
typedef struct MbDmEnumVariantDesc {
    const char *name;
    uint32_t tag_val;
    const char *tag_c_expr; /* optional, e.g. "Opt__TAG_Some" */
} MbDmEnumVariantDesc;

typedef struct MbDmEnumDesc {
    const char *enum_name;
    const MbDmEnumVariantDesc *variants;
    size_t variant_count;
} MbDmEnumDesc;

/* Optional scrutinee type/domain metadata for exact exhaustiveness */
typedef enum MbDmScrutKind {
    MB_DM_SCRUT_AUTO = 0,   /* infer from patterns */
    MB_DM_SCRUT_BOOL,
    MB_DM_SCRUT_INT,
    MB_DM_SCRUT_UINT,
    MB_DM_SCRUT_CHAR,
    MB_DM_SCRUT_STR,
    MB_DM_SCRUT_ENUM,
    MB_DM_SCRUT_STRUCT,
    MB_DM_SCRUT_TUPLE,
    MB_DM_SCRUT_SLICE
} MbDmScrutKind;

typedef struct MbDmScrutDesc {
    MbDmScrutKind kind;
    const MbDmEnumDesc *enum_desc; /* for MB_DM_SCRUT_ENUM */
    bool has_finite_bounds;        /* e.g. u8 [0, 255] or i8 [-128, 127] */
    int64_t min_i;
    int64_t max_i;
    uint64_t min_u;
    uint64_t max_u;
} MbDmScrutDesc;

/* Match arm specification */
typedef struct MbDmMatchArm {
    uint32_t arm_idx;
    const MbDmPat *pat;
    const char *guard_expr; /* nullable C99 boolean expression */
    const char *body_code;  /* nullable C99 statements (or expr if result_var set) */
} MbDmMatchArm;

/* Compiled binding attached to a Leaf or Guard node */
typedef struct MbDmBinding {
    const char *name;
    const char *c_type;     /* nullable -> falls back to `int64_t` if emitted */
    const char *access_expr;/* C99 expression computing the bound value / lvalue */
    MbDmBindMode mode;
    bool is_subslice;       /* true for `rest @ ..` */
    size_t subslice_prefix;
    size_t subslice_suffix;
} MbDmBinding;

/* Decision tree node kinds */
typedef enum MbDecisionNodeKind {
    MB_DN_LEAF = 0,
    MB_DN_FAIL,
    MB_DN_GUARD,
    MB_DN_SWITCH_TAG,
    MB_DN_SWITCH_INT,
    MB_DN_SWITCH_STR,
    MB_DN_RANGE_CHECK,
    MB_DN_SLICE_LEN
} MbDecisionNodeKind;

typedef struct MbDecisionNode MbDecisionNode;

typedef struct MbDnTagCase {
    uint32_t tag_val;
    const char *variant_name;
    const char *tag_c_expr;
    MbDecisionNode *target;
} MbDnTagCase;

typedef struct MbDnIntCase {
    int64_t int_val;
    uint64_t uint_val;
    bool is_unsigned;
    bool is_bool;
    bool is_char;
    MbDecisionNode *target;
} MbDnIntCase;

typedef struct MbDnStrCase {
    const char *str_val;
    size_t str_len;
    MbDecisionNode *target;
} MbDnStrCase;

typedef struct MbDnSliceCase {
    size_t exact_len;
    MbDecisionNode *target;
} MbDnSliceCase;

struct MbDecisionNode {
    MbDecisionNodeKind kind;
    uint32_t node_id;
    uint32_t ref_count;     /* >1 => DAG-shared node emitted once with label */

    /* Scrutinee access expression for branching nodes */
    const char *scrut_expr;

    /* MB_DN_LEAF / MB_DN_GUARD */
    uint32_t arm_idx;
    MbDmBinding *bindings;
    size_t binding_count;

    /* MB_DN_GUARD */
    const char *guard_expr;
    MbDecisionNode *on_true;
    MbDecisionNode *on_false;

    /* MB_DN_SWITCH_TAG */
    const char *enum_name;
    MbDnTagCase *tag_cases;
    size_t tag_case_count;

    /* MB_DN_SWITCH_INT */
    bool int_is_unsigned;
    bool int_is_bool;
    bool int_is_char;
    MbDnIntCase *int_cases;
    size_t int_case_count;

    /* MB_DN_SWITCH_STR */
    MbDnStrCase *str_cases;
    size_t str_case_count;

    /* MB_DN_RANGE_CHECK */
    int64_t range_lo_i;
    int64_t range_hi_i;
    uint64_t range_lo_u;
    uint64_t range_hi_u;
    bool range_is_unsigned;
    bool range_is_char;
    MbDecisionNode *in_range;
    MbDecisionNode *out_of_range;

    /* MB_DN_SLICE_LEN */
    bool slice_is_ge;       /* true: check len >= slice_min_len; false: switch exact lens */
    size_t slice_min_len;
    MbDnSliceCase *slice_cases;
    size_t slice_case_count;
    MbDecisionNode *slice_ge_target;
    MbDecisionNode *slice_lt_target;

    /* Default branch for SWITCH_TAG / SWITCH_INT / SWITCH_STR / SLICE_LEN(exact) */
    MbDecisionNode *default_target;

    /* MB_DN_FAIL witness message */
    const char *fail_witness;
};

/* Match diagnostics */
typedef enum MbDmDiagKind {
    MB_DM_DIAG_NONE = 0,
    MB_DM_DIAG_NON_EXHAUSTIVE,
    MB_DM_DIAG_UNREACHABLE_ARM,
    MB_DM_DIAG_OR_BINDING_MISMATCH,
    MB_DM_DIAG_EMPTY_RANGE,
    MB_DM_DIAG_INTERNAL_LIMIT
} MbDmDiagKind;

typedef struct MbDmDiag {
    MbDmDiagKind kind;
    uint32_t arm_idx; /* UINT32_MAX if not arm-specific */
    const char *message;
} MbDmDiag;

/* Opaque arena & compiler context owning all compiled nodes & strings */
typedef struct MbMatchCompiler MbMatchCompiler;

typedef struct MbMatchResult {
    MbDecisionNode *root;
    bool is_exhaustive;
    bool has_error;
    uint32_t total_nodes;
    uint32_t shared_nodes;
    const MbDmDiag *diags;
    size_t diag_count;
} MbMatchResult;

MbMatchCompiler *mb_match_compiler_new(void);
void mb_match_compiler_free(MbMatchCompiler *mc);

/* Register optional enum metadata for richer exhaustiveness messages */
void mb_match_register_enum(MbMatchCompiler *mc, const MbDmEnumDesc *desc);

/* Pattern constructors (arena-allocated inside MbMatchCompiler) */
MbDmPat *mb_pat_wildcard(MbMatchCompiler *mc);
MbDmPat *mb_pat_bind(MbMatchCompiler *mc, const char *name, const char *c_type,
                     MbDmBindMode mode, const MbDmPat *subpat);
MbDmPat *mb_pat_int(MbMatchCompiler *mc, int64_t val);
MbDmPat *mb_pat_uint(MbMatchCompiler *mc, uint64_t val);
MbDmPat *mb_pat_bool(MbMatchCompiler *mc, bool val);
MbDmPat *mb_pat_char(MbMatchCompiler *mc, uint32_t ch);
MbDmPat *mb_pat_str(MbMatchCompiler *mc, const char *s, size_t len);
MbDmPat *mb_pat_range_i64(MbMatchCompiler *mc, int64_t lo, int64_t hi, bool inclusive);
MbDmPat *mb_pat_range_u64(MbMatchCompiler *mc, uint64_t lo, uint64_t hi, bool inclusive);
MbDmPat *mb_pat_range_char(MbMatchCompiler *mc, uint32_t lo, uint32_t hi, bool inclusive);
MbDmPat *mb_pat_variant_unit(MbMatchCompiler *mc, const char *enum_name,
                             const char *variant_name, uint32_t tag_val,
                             uint32_t total_variants, const char *tag_c_expr);
MbDmPat *mb_pat_variant_tuple(MbMatchCompiler *mc, const char *enum_name,
                              const char *variant_name, uint32_t tag_val,
                              uint32_t total_variants, const char *tag_c_expr,
                              const MbDmPat *const *subs, size_t sub_count);
MbDmPat *mb_pat_variant_struct(MbMatchCompiler *mc, const char *enum_name,
                               const char *variant_name, uint32_t tag_val,
                               uint32_t total_variants, const char *tag_c_expr,
                               const MbDmFieldPat *fields, size_t field_count);
MbDmPat *mb_pat_struct(MbMatchCompiler *mc, const char *struct_name,
                       const MbDmFieldPat *fields, size_t field_count, bool has_rest);
MbDmPat *mb_pat_tuple(MbMatchCompiler *mc, const MbDmPat *const *subs, size_t sub_count);
MbDmPat *mb_pat_slice(MbMatchCompiler *mc,
                      const MbDmPat *const *prefix, size_t prefix_count,
                      bool has_rest, const char *rest_name, const char *rest_c_type,
                      MbDmBindMode rest_mode,
                      const MbDmPat *const *suffix, size_t suffix_count);
MbDmPat *mb_pat_or(MbMatchCompiler *mc, const MbDmPat *const *alts, size_t alt_count);

/* Compile match arms against a scrutinee C99 expression into a DAG decision tree */
MbMatchResult mb_match_compile(MbMatchCompiler *mc,
                               const char *scrut_expr,
                               const MbDmScrutDesc *scrut_desc,
                               const MbDmMatchArm *arms,
                               size_t arm_count);

/* Options for C99 pretty-printing */
typedef struct MbMatchEmitOpts {
    uint32_t base_indent;
    uint32_t match_id;          /* unique suffix for labels (e.g. __mb_m0_end) */
    const char *result_var;     /* if non-NULL, arm body_code is assigned to result_var */
    const char *fail_stmt;      /* statement on MB_DN_FAIL (default: "abort();") */
    bool scrut_is_cstr;         /* false: MbStr {ptr,len}; true: NUL-terminated const char* */
    bool emit_unused_void_casts;/* true: emit `(void)binding;` to silence -Wunused-variable */
} MbMatchEmitOpts;

/* Emit strict, warning-free ISO C99 for a compiled decision tree */
bool mb_match_emit_c99(const MbMatchResult *res,
                       const MbDmMatchArm *arms,
                       size_t arm_count,
                       const MbMatchEmitOpts *opts,
                       MbDmBuf *out);

/* =========================================================================
 * PART 2: Deterministic Reverse-Order Drop / DropWith<Alloc> Elaborator
 * ========================================================================= */

typedef uint32_t MbLocalId;
#define MB_LOCAL_ID_NONE ((MbLocalId)0xFFFFFFFFu)

typedef enum MbDropGlueKind {
    MB_DROP_NONE = 0,       /* !needs_drop / Copy -> 0 generated noise */
    MB_DROP_FN,             /* Drop::drop(&var) */
    MB_DROP_WITH_ALLOC      /* DropWith::drop_with(var, alloc_expr) consumes self */
} MbDropGlueKind;

typedef enum MbLocalState {
    MB_LOCAL_UNINIT = 0,    /* declared, not yet initialized */
    MB_LOCAL_LIVE,          /* statically known live */
    MB_LOCAL_MOVED,         /* statically known moved out */
    MB_LOCAL_MAYBE_LIVE     /* conditionally live -> guarded by bool __drop_flag_N */
} MbLocalState;

typedef enum MbScopeKind {
    MB_SCOPE_FN = 0,
    MB_SCOPE_BLOCK,
    MB_SCOPE_LOOP
} MbScopeKind;

typedef enum MbDropErrKind {
    MB_DROP_ERR_NONE = 0,
    MB_DROP_ERR_NO_SCOPE,
    MB_DROP_ERR_UNKNOWN_LABEL,
    MB_DROP_ERR_INVALID_LOCAL,
    MB_DROP_ERR_NOT_A_LOOP,
    MB_DROP_ERR_OOM
} MbDropErrKind;

typedef struct MbDropLocalDesc {
    const char *name;           /* source name */
    const char *c_name;         /* C99 identifier */
    const char *c_type;         /* required for reassignment of a live owner */
    MbDropGlueKind glue_kind;
    const char *drop_fn;        /* required when glue_kind != MB_DROP_NONE */
    const char *alloc_expr;     /* required when glue_kind == MB_DROP_WITH_ALLOC */
    MbLocalState initial_state; /* MB_LOCAL_LIVE or MB_LOCAL_UNINIT */
    bool needs_dynamic_flag;    /* true => emit `bool __drop_flag_N` right away */
    bool lives_across_continue; /* true for loop iterator header locals */
} MbDropLocalDesc;

typedef struct MbDropScopeDesc {
    MbScopeKind kind;
    const char *label;           /* nullable, e.g. "outer" (without leading ') */
    const char *break_label_c;   /* nullable; if set, break emits `goto <break_label_c>;` */
    const char *continue_label_c;/* nullable; if set, continue emits `goto <continue_label_c>;` */
    const char *break_result_var;/* nullable; receives `break expr;` value */
    const char *break_result_ty; /* nullable; if set, evaluates break expr into temp first */
} MbDropScopeDesc;

/* `?` operator early-return specification */
typedef enum MbTryKind {
    MB_TRY_OPTION = 0,
    MB_TRY_RESULT
} MbTryKind;

typedef struct MbTrySpec {
    MbTryKind kind;
    const char *scrut_expr;        /* expression producing Option/Result */
    const char *scrut_c_type;      /* C99 type of scrut_expr */
    const char *tag_field;         /* nullable, defaults to "tag" */
    const char *ok_tag_expr;       /* e.g. "Opt_i32__TAG_Some" or "Res_i32_Err__TAG_Ok" */
    const char *ok_payload_field;  /* e.g. "data.Some._0" or "data.Ok._0" (NULL for unit) */
    const char *err_payload_field; /* e.g. "data.Err._0" (for Result) */
    const char *ok_var;            /* C99 var name for unwrapped ok value (NULL if discarded) */
    const char *ok_c_type;         /* C99 type of ok_var (NULL if already declared) */
    const char *ret_c_type;        /* enclosing fn return C99 type */
    const char *ret_none_expr;     /* for Option: e.g. "(Opt_i64){ .tag = Opt_i64__TAG_None }" */
    const char *ret_err_ctor_fn;   /* for Result: fn/macro taking err payload -> ret_c_type */
    const char *err_convert_fn;    /* optional From::from wrapper before ret_err_ctor_fn */
} MbTrySpec;

/* Snapshot of local states for branching control flow (if/else, match) */
typedef struct MbDropSnapshot {
    MbLocalState *states;
    size_t count;
    bool top_terminated;
} MbDropSnapshot;

typedef struct MbDropScope MbDropScope;

MbDropScope *mb_drop_scope_new(void);
void mb_drop_scope_free(MbDropScope *ds);

/* Configure indentation level for emitted C99 statements */
void mb_drop_set_indent(MbDropScope *ds, uint32_t indent);
uint32_t mb_drop_get_indent(const MbDropScope *ds);

/* Error inspection */
MbDropErrKind mb_drop_last_error(const MbDropScope *ds);
const char *mb_drop_last_error_msg(const MbDropScope *ds);

/* Scope push / normal exit */
bool mb_drop_enter_scope(MbDropScope *ds, const MbDropScopeDesc *desc);
bool mb_drop_exit_scope(MbDropScope *ds, MbDmBuf *out);
bool mb_drop_exit_scope_with_value(MbDropScope *ds, MbDmBuf *out,
                                   const char *result_var,
                                   const char *result_c_type,
                                   const char *tail_expr);

/* Local registration, initialization, move, reassignment, flag management */
MbLocalId mb_drop_declare_local(MbDropScope *ds, const MbDropLocalDesc *desc, MbDmBuf *out);
bool mb_drop_enable_flag(MbDropScope *ds, MbLocalId id, MbDmBuf *out);
bool mb_drop_emit_flag_decls(const MbDropScope *ds, MbDmBuf *out);
bool mb_drop_mark_init(MbDropScope *ds, MbLocalId id, MbDmBuf *out);
bool mb_drop_mark_moved(MbDropScope *ds, MbLocalId id, MbDmBuf *out);
bool mb_drop_emit_assign(MbDropScope *ds, MbLocalId id, const char *rhs_expr, MbDmBuf *out);
MbLocalState mb_drop_local_state(const MbDropScope *ds, MbLocalId id);
bool mb_drop_local_has_flag(const MbDropScope *ds, MbLocalId id);
uint32_t mb_drop_local_flag_id(const MbDropScope *ds, MbLocalId id);

/* Branch snapshots & control-flow join. When flags are inferred at a
 * merge, analyze with NULL output, then restore the pre-branch snapshot
 * and emit the branches with those flags enabled. Prepend flag_decls. */
MbDropSnapshot mb_drop_snapshot(const MbDropScope *ds);
void mb_drop_snapshot_free(MbDropSnapshot *snap);
void mb_drop_restore(MbDropScope *ds, const MbDropSnapshot *snap);
/* Merges two branch end-states into `ds`; returns number of locals promoted to MaybeLive */
size_t mb_drop_merge(MbDropScope *ds, const MbDropSnapshot *branch_a,
                     const MbDropSnapshot *branch_b);

/* Control-flow exit elaboration */
bool mb_drop_emit_return(MbDropScope *ds, const char *ret_c_type,
                         const char *ret_expr, MbDmBuf *out);
bool mb_drop_emit_break(MbDropScope *ds, const char *label,
                        const char *val_expr, MbDmBuf *out);
bool mb_drop_emit_continue(MbDropScope *ds, const char *label, MbDmBuf *out);
bool mb_drop_emit_try(MbDropScope *ds, const MbTrySpec *spec, MbDmBuf *out);

#endif /* MBLAZE_DROP_MATCH_H */
