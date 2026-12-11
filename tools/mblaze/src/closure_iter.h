#ifndef MBLAZE_CLOSURE_ITER_H
#define MBLAZE_CLOSURE_ITER_H

/*
 * mblaze ISO C99 Closure Capture Analyzer & Defunctionalized Iterator-Chain
 * Lowering Engine
 *
 * Self-contained, strict ISO C99 (zero POSIX extensions, zero external link
 * dependencies beyond libc).
 *
 * Part 1: Closure Capture Analysis & Environment Struct Synthesis (MbClosureEnv)
 *   - Free-variable capture classification:
 *       * MB_CAP_BY_REF      (&T      -> const T* in env)
 *       * MB_CAP_BY_MUT_REF  (&mut T  -> T* in env)
 *       * MB_CAP_BY_VALUE    (move T  -> T in env; non-Copy)
 *       * MB_CAP_COPY_VALUE  (move T  -> T in env; Copy)
 *   - Exact Rust trait determination (Fn / FnMut / FnOnce) and 0-capture
 *     function-pointer coercion (`fn(A) -> R` via `mb_clos_fnptr_<id>`).
 *   - Lexer-aware free-variable scanner + body rewriter (skips strings, char
 *     literals, comments, member accesses `.x` / `->x`, and parameter shadows).
 *   - Deterministic C99 emission of:
 *       * typedef struct MbEnv_<id> { ... } MbEnv_<id>;
 *       * static <ret> mb_clos_<id>([const] MbEnv_<id> *__env, <params...>)
 *       * static <ret> mb_clos_fnptr_<id>(<params...>)   (when 0 captures)
 *       * static <ret> mb_clos_tramp_<id>(void *__ctx, ...)
 *         or MbCmpFn-compatible trampolines for mb_slice_sort_unstable and
 *         mb_slice_binary_search (binary_search_by).
 *
 * Part 2: Defunctionalized Iterator-Chain Fusion to Flat Strict-C99 Loops
 *         (MbIterPipeline)
 *   - Sources:
 *       SliceIter (&[T]), SliceIterMut (&mut [T]), Range (a..b, a..=b),
 *       ChunksExact (n), ChunksExactMut (n), Windows (n), StrBytes, StrChars
 *       (forward & backward UTF-8 decoding), Repeat, Once.
 *   - Arbitrarily composable adapters:
 *       Map, Filter, FilterMap, Enumerate, Take, TakeWhile, Skip, SkipWhile,
 *       Zip (lockstep two-pipeline fusion), Rev (exact DoubleEndedIterator +
 *       ExactSizeIterator algebraic reversal), Copied, Cloned, StepBy, Chain.
 *   - Terminal consumers:
 *       ForEach, Fold, TryFold, Find, Position, Any, All, Count, Sum,
 *       Min, Max, Nth, CollectToVec, CollectToArray.
 *   - Compiles any valid adapter chain into ONE flat, zero-allocation, strict
 *     ISO C99 loop with zero recursive structs and zero -Wconversion/-Wshadow
 *     warnings.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* =========================================================================
 * Shared Growable C99 String Buffer & Diagnostics
 * ========================================================================= */

typedef struct MbCiBuf {
    char *data;
    size_t len;
    size_t cap;
    bool oom;
} MbCiBuf;

void mb_ci_buf_init(MbCiBuf *buf);
void mb_ci_buf_free(MbCiBuf *buf);
void mb_ci_buf_clear(MbCiBuf *buf);
void mb_ci_buf_putc(MbCiBuf *buf, char c);
void mb_ci_buf_putn(MbCiBuf *buf, const char *s, size_t n);
void mb_ci_buf_puts(MbCiBuf *buf, const char *s);
void mb_ci_buf_put_u32(MbCiBuf *buf, uint32_t v);
void mb_ci_buf_put_u64(MbCiBuf *buf, uint64_t v);
void mb_ci_buf_put_i64(MbCiBuf *buf, int64_t v);
void mb_ci_buf_put_indent(MbCiBuf *buf, uint32_t level);
const char *mb_ci_buf_cstr(const MbCiBuf *buf);

typedef enum MbCiErrKind {
    MB_CI_OK = 0,
    MB_CI_ERR_INVALID_ARG,
    MB_CI_ERR_OOM,
    MB_CI_ERR_DUPLICATE_PARAM,
    MB_CI_ERR_NOT_ANALYZED,
    MB_CI_ERR_NON_REVERSIBLE,
    MB_CI_ERR_MISSING_SOURCE,
    MB_CI_ERR_MISSING_TERMINAL,
    MB_CI_ERR_INVALID_STEP_OR_CHUNK,
    MB_CI_ERR_TYPE_MISMATCH,
    MB_CI_ERR_CONFLICTING_CAPTURE
} MbCiErrKind;

typedef struct MbCiResult {
    MbCiErrKind err;
    char msg[256];
} MbCiResult;

const char *mb_ci_err_name(MbCiErrKind err);

/* =========================================================================
 * PART 1: Closure Capture Analysis & Environment Struct Synthesis
 * ========================================================================= */

typedef enum MbCapMode {
    MB_CAP_BY_REF = 0,     /* &T     -> const T *field; */
    MB_CAP_BY_MUT_REF,     /* &mut T -> T *field; */
    MB_CAP_BY_VALUE,       /* move non-Copy T -> T field; */
    MB_CAP_COPY_VALUE      /* move Copy T     -> T field; */
} MbCapMode;

typedef enum MbClosureTrait {
    MB_CLOS_FN = 0,        /* Fn:     const MbEnv_<id> *__env */
    MB_CLOS_FN_MUT,        /* FnMut:  MbEnv_<id> *__env */
    MB_CLOS_FN_ONCE        /* FnOnce: MbEnv_<id> *__env (consumes owned capture) */
} MbClosureTrait;

typedef enum MbVarUseKind {
    MB_USE_READ = 0,       /* immutable read or shared borrow */
    MB_USE_MUTATE,         /* mutation / assignment / &mut borrow */
    MB_USE_CONSUME         /* move out of environment */
} MbVarUseKind;

typedef enum MbTrampKind {
    MB_TRAMP_NONE = 0,
    MB_TRAMP_GENERIC,      /* static Ret mb_clos_tramp_<id>(void *__ctx, <params...>) */
    MB_TRAMP_SLICE_CMP,    /* static int mb_clos_tramp_<id>(const void *__a, const void *__b, void *__ctx) */
    MB_TRAMP_BSEARCH_BY    /* static int mb_clos_tramp_<id>(const void *__elem, const void *__key, void *__ctx) */
} MbTrampKind;

typedef struct MbOuterVar {
    const char *name;
    const char *c_type;
    bool is_copy;
    bool is_mut;
    const char *init_expr; /* NULL => uses `name` */
} MbOuterVar;

typedef struct MbClosureParam {
    char *name;
    char *c_type;
    bool is_mut;
} MbClosureParam;

typedef struct MbCapture {
    char *name;
    char *c_type;          /* underlying T */
    char *init_expr;       /* outer expression for env initialization */
    MbCapMode mode;
    bool is_copy;
    bool is_mut_outer;
    bool read_used;
    bool mut_used;
    bool consume_used;
} MbCapture;

typedef struct MbClosureEnv {
    uint32_t id;
    bool is_move;
    char *ret_c_type;

    MbClosureParam *params;
    size_t param_count;
    size_t param_cap;

    MbCapture *captures;
    size_t capture_count;
    size_t capture_cap;

    char *body_c;
    bool body_is_expr;

    MbClosureTrait trait_kind;
    bool coercible_to_fn_ptr;
    bool analyzed;

    MbTrampKind tramp_kind;
    char *cmp_elem_c_type;
    bool cmp_params_are_ptrs;
} MbClosureEnv;

const char *mb_cap_mode_name(MbCapMode mode);
const char *mb_closure_trait_name(MbClosureTrait trait_kind);

void mb_closure_init(MbClosureEnv *env, uint32_t id, bool is_move, const char *ret_c_type);
void mb_closure_free(MbClosureEnv *env);

MbCiResult mb_closure_add_param(MbClosureEnv *env,
                                const char *name,
                                const char *c_type,
                                bool is_mut);

MbCiResult mb_closure_set_body(MbClosureEnv *env, const char *body_c, bool is_expr);

MbCiResult mb_closure_set_trampoline(MbClosureEnv *env,
                                     MbTrampKind kind,
                                     const char *cmp_elem_c_type,
                                     bool cmp_params_are_ptrs);

/*
 * Explicitly record a use of an outer variable inside the closure body.
 * Multiple uses of the same variable are merged (e.g. READ + MUTATE -> MUTATE).
 */
MbCiResult mb_closure_record_use(MbClosureEnv *env,
                                 const MbOuterVar *outer_var,
                                 MbVarUseKind use_kind);

/*
 * Automatically scan `env->body_c` against `outer_vars[0..outer_count)` to
 * discover free-variable references (skipping string/char literals, comments,
 * member names after `.` / `->`, and shadowed closure parameters) and classify
 * reads vs mutations (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`,
 * `<<=`, `>>=`, `++`, `--`).
 */
MbCiResult mb_closure_scan_body(MbClosureEnv *env,
                                const MbOuterVar *outer_vars,
                                size_t outer_count);

/*
 * Finalize capture modes (BY_REF / BY_MUT_REF / BY_VALUE / COPY_VALUE),
 * determine Fn / FnMut / FnOnce trait kind, and compute zero-capture
 * function-pointer coercibility.
 */
MbCiResult mb_closure_analyze(MbClosureEnv *env);

MbClosureTrait mb_closure_trait(const MbClosureEnv *env);
bool mb_closure_is_fn_ptr_coercible(const MbClosureEnv *env);
const MbCapture *mb_closure_find_capture(const MbClosureEnv *env, const char *name);

/* Deterministic C99 emission */
MbCiResult mb_closure_emit_env_typedef(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_env_init(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_fn(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_fnptr_wrapper(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_trampoline(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_all(const MbClosureEnv *env, MbCiBuf *out);
MbCiResult mb_closure_emit_call(const MbClosureEnv *env,
                                const char *env_var_expr,
                                const char *const *arg_exprs,
                                size_t arg_count,
                                MbCiBuf *out);

/* =========================================================================
 * PART 2: Defunctionalized Iterator-Chain Fusion to Flat Strict-C99 Loops
 * ========================================================================= */

typedef enum MbIterSourceKind {
    MB_ITER_SRC_NONE = 0,
    MB_ITER_SRC_SLICE,           /* &[T] */
    MB_ITER_SRC_SLICE_MUT,       /* &mut [T] */
    MB_ITER_SRC_RANGE,           /* a..b or a..=b */
    MB_ITER_SRC_CHUNKS_EXACT,    /* slice.chunks_exact(n) */
    MB_ITER_SRC_CHUNKS_EXACT_MUT,/* slice.chunks_exact_mut(n) */
    MB_ITER_SRC_WINDOWS,         /* slice.windows(n) */
    MB_ITER_SRC_STR_BYTES,       /* s.bytes() */
    MB_ITER_SRC_STR_CHARS,       /* s.chars() */
    MB_ITER_SRC_REPEAT,          /* core::iter::repeat(v) */
    MB_ITER_SRC_ONCE,            /* core::iter::once(v) */
    MB_ITER_SRC_CUSTOM
} MbIterSourceKind;

typedef enum MbIterAdapterKind {
    MB_ITER_ADAPT_MAP = 0,
    MB_ITER_ADAPT_FILTER,
    MB_ITER_ADAPT_FILTER_MAP,
    MB_ITER_ADAPT_ENUMERATE,
    MB_ITER_ADAPT_TAKE,
    MB_ITER_ADAPT_TAKE_WHILE,
    MB_ITER_ADAPT_SKIP,
    MB_ITER_ADAPT_SKIP_WHILE,
    MB_ITER_ADAPT_ZIP,
    MB_ITER_ADAPT_REV,
    MB_ITER_ADAPT_COPIED,
    MB_ITER_ADAPT_CLONED,
    MB_ITER_ADAPT_STEP_BY,
    MB_ITER_ADAPT_CHAIN
} MbIterAdapterKind;

typedef enum MbIterTermKind {
    MB_ITER_TERM_NONE = 0,
    MB_ITER_TERM_FOR_EACH,
    MB_ITER_TERM_FOLD,
    MB_ITER_TERM_TRY_FOLD,
    MB_ITER_TERM_FIND,
    MB_ITER_TERM_POSITION,
    MB_ITER_TERM_ANY,
    MB_ITER_TERM_ALL,
    MB_ITER_TERM_COUNT,
    MB_ITER_TERM_SUM,
    MB_ITER_TERM_MIN,
    MB_ITER_TERM_MAX,
    MB_ITER_TERM_NTH,
    MB_ITER_TERM_COLLECT_TO_VEC,
    MB_ITER_TERM_COLLECT_TO_ARRAY
} MbIterTermKind;

typedef struct MbIterPipeline MbIterPipeline;

typedef struct MbIterSource {
    MbIterSourceKind kind;
    char *ptr_expr;
    char *len_expr;
    char *start_expr;
    char *end_expr;
    char *val_expr;
    char *size_expr;        /* chunk_size or win_size */
    uint64_t static_size;   /* 0 means dynamic/unknown; non-zero validated > 0 */
    bool has_static_size;
    char *elem_c_type;      /* underlying T */
    char *yield_c_type;     /* actual yielded C99 type (e.g. T, const T*, T*) */
    char *state_c_type;
    char *next_fn_name;
    char *option_c_type;
    char *option_tag;
    char *option_payload;
    bool inclusive;         /* Range a..=b */
    bool yield_ptr;         /* SliceIter yields const T* vs T */
} MbIterSource;

typedef struct MbIterAdapter {
    MbIterAdapterKind kind;
    char *expr_tmpl;        /* Map/Filter/TakeWhile/SkipWhile/Cloned/FilterMap opt */
    char *val_tmpl;         /* FilterMap split value template */
    char *opt_c_type;       /* FilterMap option struct type (when using opt_expr) */
    char *some_field;       /* FilterMap option bool field name */
    char *val_field;        /* FilterMap option payload field name */
    char *count_expr;       /* Take / Skip / StepBy */
    uint64_t static_step;
    bool has_static_step;
    char *out_c_type;       /* Map / FilterMap / Copied / Cloned / Enumerate / Zip */
    bool auto_type;         /* true if Enumerate/Zip typedef is auto-synthesized */
    char *auto_lhs_type;    /* for auto-synthesized pair typedef */
    char *auto_rhs_type;    /* for auto-synthesized pair typedef */
    MbIterPipeline *other;  /* non-owning pointer for Zip / Chain */

    /* Computed during validation / normalization */
    bool stage_rev;
    bool is_double_ended;
    bool is_exact_size;
} MbIterAdapter;

typedef struct MbIterTerminal {
    MbIterTermKind kind;
    char *out_var;
    char *len_var;          /* CollectToArray length counter var */
    char *arr_cap_expr;     /* CollectToArray capacity */
    char *acc_c_type;       /* Fold / TryFold / Sum */
    char *err_c_type;       /* TryFold */
    char *res_c_type;       /* TryFold / Find / Position / Min / Max / Nth */
    bool auto_res_type;
    char *init_expr;        /* Fold / TryFold */
    char *body_tmpl;        /* ForEach / Fold / TryFold / Find / Position / Any / All / Min / Max */
    char *n_expr;           /* Nth */
    char *ok_check_field;   /* TryFold (default "is_ok") */
    char *ok_val_field;     /* TryFold (default "ok") */
    char *err_val_field;    /* TryFold (default "err") */
    char *push_fn;          /* CollectToVec push fn (NULL => inline struct push) */
    char *data_field;       /* CollectToVec inline struct fields */
    char *len_field;
    char *cap_field;
    bool out_already_declared;
} MbIterTerminal;

struct MbIterPipeline {
    uint32_t id;
    MbIterSource source;

    MbIterAdapter *adapters;
    size_t adapter_count;
    size_t adapter_cap;

    MbIterTerminal terminal;

    /* Computed during validation */
    bool source_rev;
    bool is_double_ended;
    bool is_exact_size;
    bool validated;
};

const char *mb_iter_source_kind_name(MbIterSourceKind kind);
const char *mb_iter_adapter_kind_name(MbIterAdapterKind kind);
const char *mb_iter_term_kind_name(MbIterTermKind kind);

void mb_iter_init(MbIterPipeline *pipe, uint32_t id);
void mb_iter_free(MbIterPipeline *pipe);

/* Source builders */
MbCiResult mb_iter_set_slice(MbIterPipeline *pipe,
                             const char *ptr_expr,
                             const char *len_expr,
                             const char *elem_c_type,
                             bool yield_ptr);

MbCiResult mb_iter_set_slice_mut(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr,
                                 const char *elem_c_type);

MbCiResult mb_iter_set_range(MbIterPipeline *pipe,
                             const char *start_expr,
                             const char *end_expr,
                             const char *elem_c_type,
                             bool inclusive);

MbCiResult mb_iter_set_chunks_exact(MbIterPipeline *pipe,
                                    const char *ptr_expr,
                                    const char *len_expr,
                                    const char *chunk_size_expr,
                                    bool has_static_size,
                                    uint64_t static_chunk_size,
                                    const char *elem_c_type,
                                    bool is_mut);

MbCiResult mb_iter_set_windows(MbIterPipeline *pipe,
                               const char *ptr_expr,
                               const char *len_expr,
                               const char *win_size_expr,
                               bool has_static_size,
                               uint64_t static_win_size,
                               const char *elem_c_type);

MbCiResult mb_iter_set_str_bytes(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr);

MbCiResult mb_iter_set_str_chars(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr);

MbCiResult mb_iter_set_repeat(MbIterPipeline *pipe,
                              const char *val_expr,
                              const char *elem_c_type);

MbCiResult mb_iter_set_once(MbIterPipeline *pipe,
                            const char *val_expr,
                            const char *elem_c_type);

MbCiResult mb_iter_set_custom(MbIterPipeline *pipe,
                              const char *state_c_type, const char *state_expr,
                              const char *next_fn_name, const char *option_c_type,
                              const char *option_tag, const char *option_payload,
                              const char *yield_c_type);

/* Adapter builders (templates use `{item}` for current item variable) */
MbCiResult mb_iter_add_map(MbIterPipeline *pipe,
                           const char *expr_tmpl,
                           const char *out_c_type);

MbCiResult mb_iter_add_map_closure(MbIterPipeline *pipe,
                                   const MbClosureEnv *clos,
                                   const char *env_var_expr,
                                   const char *out_c_type);

MbCiResult mb_iter_add_filter(MbIterPipeline *pipe, const char *pred_tmpl);

MbCiResult mb_iter_add_filter_closure(MbIterPipeline *pipe,
                                      const MbClosureEnv *clos,
                                      const char *env_var_expr);

MbCiResult mb_iter_add_filter_map(MbIterPipeline *pipe,
                                  const char *pred_tmpl,
                                  const char *val_tmpl,
                                  const char *out_c_type);

MbCiResult mb_iter_add_filter_map_opt(MbIterPipeline *pipe,
                                      const char *opt_expr_tmpl,
                                      const char *opt_c_type,
                                      const char *some_field,
                                      const char *val_field,
                                      const char *out_c_type);

MbCiResult mb_iter_add_enumerate(MbIterPipeline *pipe, const char *pair_c_type_opt);
MbCiResult mb_iter_add_take(MbIterPipeline *pipe, const char *count_expr);
MbCiResult mb_iter_add_take_while(MbIterPipeline *pipe, const char *pred_tmpl);
MbCiResult mb_iter_add_skip(MbIterPipeline *pipe, const char *count_expr);
MbCiResult mb_iter_add_skip_while(MbIterPipeline *pipe, const char *pred_tmpl);

/* `other` must remain alive until `mb_iter_emit_c99` finishes. */
MbCiResult mb_iter_add_zip(MbIterPipeline *pipe,
                           MbIterPipeline *other,
                           const char *pair_c_type_opt);

MbCiResult mb_iter_add_rev(MbIterPipeline *pipe);
MbCiResult mb_iter_add_copied(MbIterPipeline *pipe, const char *value_c_type);
MbCiResult mb_iter_add_cloned(MbIterPipeline *pipe,
                              const char *value_c_type,
                              const char *clone_expr_tmpl);

MbCiResult mb_iter_add_step_by(MbIterPipeline *pipe,
                               const char *step_expr,
                               bool has_static_step,
                               uint64_t static_step);

MbCiResult mb_iter_add_chain(MbIterPipeline *pipe, MbIterPipeline *other);

/* Terminal consumer setters */
MbCiResult mb_iter_term_for_each(MbIterPipeline *pipe, const char *body_tmpl);

MbCiResult mb_iter_term_fold(MbIterPipeline *pipe,
                             const char *out_var,
                             const char *acc_c_type,
                             const char *init_expr,
                             const char *step_tmpl);

MbCiResult mb_iter_term_try_fold(MbIterPipeline *pipe,
                                 const char *out_var,
                                 const char *acc_c_type,
                                 const char *err_c_type,
                                 const char *res_c_type_opt,
                                 const char *init_expr,
                                 const char *step_tmpl,
                                 const char *ok_check_field,
                                 const char *ok_val_field,
                                 const char *err_val_field);

MbCiResult mb_iter_term_find(MbIterPipeline *pipe,
                             const char *out_var,
                             const char *opt_c_type_opt,
                             const char *pred_tmpl);

MbCiResult mb_iter_term_position(MbIterPipeline *pipe,
                                 const char *out_var,
                                 const char *opt_c_type_opt,
                                 const char *pred_tmpl);

MbCiResult mb_iter_term_any(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *pred_tmpl);

MbCiResult mb_iter_term_all(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *pred_tmpl);

MbCiResult mb_iter_term_count(MbIterPipeline *pipe, const char *out_var);

MbCiResult mb_iter_term_sum(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *sum_c_type);

MbCiResult mb_iter_term_min(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *cmp_tmpl_opt);

MbCiResult mb_iter_term_max(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *cmp_tmpl_opt);

MbCiResult mb_iter_term_nth(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *n_expr);

MbCiResult mb_iter_term_collect_to_vec(MbIterPipeline *pipe,
                                       const char *vec_expr,
                                       const char *push_fn_or_null,
                                       const char *data_field,
                                       const char *len_field,
                                       const char *cap_field);

MbCiResult mb_iter_term_collect_to_array(MbIterPipeline *pipe,
                                         const char *arr_var,
                                         const char *len_var,
                                         const char *arr_cap_expr);

/* Introspection, validation & C99 emission */
const char *mb_iter_current_item_type(const MbIterPipeline *pipe);
MbCiResult mb_iter_validate(MbIterPipeline *pipe);
MbCiResult mb_iter_emit_c99(MbIterPipeline *pipe, MbCiBuf *out, uint32_t base_indent);

#endif /* MBLAZE_CLOSURE_ITER_H */
