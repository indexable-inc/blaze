#ifndef MBLAZE_MACRO_EXPAND_H
#define MBLAZE_MACRO_EXPAND_H

#include "lexer.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * mblaze ISO C99 Declarative Macro Expander
 *
 * Self-contained token-tree and macro_rules! expansion engine for Blaze's
 * C99 bootstrap compiler (tools/mblaze). Requires no link dependencies
 * beyond ISO C99 libc while sharing lexer.h's MbTokKind / MbSpan / MbTokenList
 * types directly for clean integration with parser.c.
 */

#define MB_ME_DEFAULT_MAX_DEPTH         128u
#define MB_ME_DEFAULT_MAX_OUTPUT_TOKENS 1000000u
#define MB_ME_DEFAULT_MAX_MATCH_STEPS   250000u

typedef enum MbDelimKind {
    MB_DELIM_NONE = 0,
    MB_DELIM_PAREN,
    MB_DELIM_BRACKET,
    MB_DELIM_BRACE
} MbDelimKind;

typedef enum MbTokFlags {
    MB_TOK_FLAG_NONE      = 0u,
    MB_TOK_FLAG_FLOAT     = 1u << 0,
    MB_TOK_FLAG_BYTE      = 1u << 1,
    MB_TOK_FLAG_RAW       = 1u << 2,
    MB_TOK_FLAG_SYNTHETIC = 1u << 3
} MbTokFlags;

typedef enum MbFragKind {
    MB_FRAG_IDENT = 0,
    MB_FRAG_TY,
    MB_FRAG_EXPR,
    MB_FRAG_PAT,
    MB_FRAG_PAT_PARAM,
    MB_FRAG_STMT,
    MB_FRAG_BLOCK,
    MB_FRAG_ITEM,
    MB_FRAG_LITERAL,
    MB_FRAG_TT,
    MB_FRAG_VIS,
    MB_FRAG_META,
    MB_FRAG_PATH,
    MB_FRAG_LIFETIME
} MbFragKind;

typedef enum MbMeErrorKind {
    MB_ME_OK = 0,
    MB_ME_ERR_LEX,
    MB_ME_ERR_UNBALANCED_DELIM,
    MB_ME_ERR_INVALID_DEF,
    MB_ME_ERR_NO_MATCHING_ARM,
    MB_ME_ERR_RECURSION_LIMIT,
    MB_ME_ERR_TOKEN_LIMIT,
    MB_ME_ERR_MATCH_STEP_LIMIT,
    MB_ME_ERR_LOCKSTEP_MISMATCH,
    MB_ME_ERR_UNBOUND_METAVAR,
    MB_ME_ERR_BUILTIN_ARGS,
    MB_ME_ERR_ENV_MISSING,
    MB_ME_ERR_INCLUDE_MISSING,
    MB_ME_ERR_UNKNOWN_MACRO,
    MB_ME_ERR_OOM,
    MB_ME_ERR_COMPILE_ERROR
} MbMeErrorKind;

typedef struct MbMeError {
    MbMeErrorKind kind;
    MbSpan span;
    char message[256];
} MbMeError;

/* Internal bump-allocated string chunk owned by a stream or expander. */
typedef struct MbMeMemChunk MbMeMemChunk;

typedef struct MbMePool {
    MbMeMemChunk *head;
} MbMePool;

/* Flat token with balanced delimiter link (match_idx) and hygiene scope ID. */
typedef struct MbTok {
    MbTokKind kind;
    MbSpan span;
    const char *text;       /* exact spelling (NUL-terminated) */
    size_t text_len;
    const char *str_val;    /* unescaped payload for STRING / BYTE_STRING, or NULL */
    size_t str_val_len;
    uint32_t hygiene_scope; /* 0 = root/call-site; >0 = macro expansion scope ID */
    uint32_t flags;         /* bitmask of MbTokFlags */
    size_t match_idx;       /* matching delim index in stream, or SIZE_MAX */
} MbTok;

typedef struct MbTokStream {
    MbTok *items;
    size_t len;
    size_t cap;
    MbMePool pool;
} MbTokStream;

typedef enum MbTtKind {
    MB_TT_TOKEN = 0,
    MB_TT_GROUP
} MbTtKind;

typedef struct MbTokenTree MbTokenTree;

struct MbTokenTree {
    MbTtKind kind;
    MbTok tok;              /* leaf token (MB_TT_TOKEN) or open delim (MB_TT_GROUP) */
    MbDelimKind delim;      /* delimiter kind (MB_TT_GROUP) */
    MbTok close_tok;        /* closing delimiter token (MB_TT_GROUP) */
    MbTokenTree *children;  /* child token trees (MB_TT_GROUP) */
    size_t child_count;
    size_t child_cap;
    MbMePool pool;          /* owned string storage (non-empty on root nodes) */
};

/*
 * Pluggable callbacks for cfg!, env!/option_env!, and include macros.
 */
typedef bool (*MbCfgPredicateFn)(
    void *user_data,
    const char *key,
    size_t key_len,
    const char *value,      /* NULL for bare flag predicates like cfg!(unix) */
    size_t value_len
);

typedef bool (*MbEnvLookupFn)(
    void *user_data,
    const char *name,
    size_t name_len,
    const char **out_val,
    size_t *out_len
);

typedef bool (*MbIncludeLookupFn)(
    void *user_data,
    const char *base_file,
    const char *rel_path,
    size_t rel_path_len,
    const char **out_data,
    size_t *out_len
);

/* Forward-declared internal registry entries */
typedef struct MbMeMacroDef MbMeMacroDef;
typedef struct MbMeKvEntry MbMeKvEntry;

typedef struct MbMacroExpander {
    MbMePool pool;

    /* Source & crate context */
    const char *crate_name;
    const char *file_name;
    const char *module_path;

    /* Fuel & safety bounds */
    uint32_t max_depth;
    uint32_t max_output_tokens;
    uint32_t max_match_steps;
    bool error_on_unknown_macro;

    /* Monotonic hygiene scope generator (0 reserved for root/call-site) */
    uint32_t next_hygiene_scope;

    /* Registered macro_rules! definitions */
    MbMeMacroDef *defs;
    size_t def_count;
    size_t def_cap;

    /* Pluggable callbacks + built-in key/value tables */
    MbCfgPredicateFn cfg_fn;
    void *cfg_ud;
    MbMeKvEntry *cfg_entries;
    size_t cfg_count;
    size_t cfg_cap;

    MbEnvLookupFn env_fn;
    void *env_ud;
    MbMeKvEntry *env_entries;
    size_t env_count;
    size_t env_cap;

    MbIncludeLookupFn include_fn;
    void *include_ud;
    MbMeKvEntry *vfiles;
    size_t vfile_count;
    size_t vfile_cap;

    /* Last error recorded during expansion or registration */
    MbMeError last_error;
} MbMacroExpander;

/* -------------------------------------------------------------------------
 * Token stream & token tree API
 * ------------------------------------------------------------------------- */

void mb_tok_stream_init(MbTokStream *s);
void mb_tok_stream_free(MbTokStream *s);

bool mb_tok_stream_lex(
    const char *src,
    size_t src_len,
    MbTokStream *out,
    MbMeError *err
);

bool mb_tok_stream_from_token_list(
    const MbTokenList *in,
    MbTokStream *out,
    MbMeError *err
);

bool mb_tok_stream_link_delims(MbTokStream *s, MbMeError *err);

/* Format token stream back to readable Rust source; caller must free(*out_buf). */
bool mb_tok_stream_format(
    const MbTokStream *s,
    char **out_buf,
    size_t *out_len
);

void mb_tt_init(MbTokenTree *tt);
void mb_tt_free(MbTokenTree *tt);

/* Build a root MB_TT_GROUP (delim = MB_DELIM_NONE) tree from a flat stream. */
bool mb_tt_from_stream(
    const MbTokStream *in,
    MbTokenTree *out_root,
    MbMeError *err
);

/* Flatten a token tree back to a flat token stream with balanced match_idx links. */
bool mb_tt_to_stream(
    const MbTokenTree *root,
    MbTokStream *out,
    MbMeError *err
);

/* -------------------------------------------------------------------------
 * Macro expander API
 * ------------------------------------------------------------------------- */

void mb_me_init(MbMacroExpander *me);
void mb_me_free(MbMacroExpander *me);

void mb_me_set_crate_name(MbMacroExpander *me, const char *crate_name);
void mb_me_set_file_name(MbMacroExpander *me, const char *file_name);
void mb_me_set_module_path(MbMacroExpander *me, const char *module_path);
void mb_me_set_max_depth(MbMacroExpander *me, uint32_t max_depth);
void mb_me_set_max_output_tokens(MbMacroExpander *me, uint32_t max_tokens);
void mb_me_set_max_match_steps(MbMacroExpander *me, uint32_t max_steps);
void mb_me_set_error_on_unknown_macro(MbMacroExpander *me, bool strict);

void mb_me_set_cfg_callback(MbMacroExpander *me, MbCfgPredicateFn fn, void *user_data);
bool mb_me_add_cfg_flag(MbMacroExpander *me, const char *key);
bool mb_me_add_cfg_kv(MbMacroExpander *me, const char *key, const char *value);

void mb_me_set_env_callback(MbMacroExpander *me, MbEnvLookupFn fn, void *user_data);
bool mb_me_set_env(MbMacroExpander *me, const char *key, const char *value);

void mb_me_set_include_callback(MbMacroExpander *me, MbIncludeLookupFn fn, void *user_data);
bool mb_me_add_virtual_file(MbMacroExpander *me, const char *path, const char *data, size_t len);

/* Register all macro_rules! definitions from a crate's source text. */
bool mb_me_register_source(
    MbMacroExpander *me,
    const char *crate_name,
    const char *src,
    size_t src_len
);

/* Lex and expand all macros in source text into out (caller frees out). */
bool mb_me_expand_source(
    MbMacroExpander *me,
    const char *src,
    size_t src_len,
    MbTokStream *out
);

/* Expand all macros in a pre-lexed token stream into out (caller frees out). */
bool mb_me_expand_stream(
    MbMacroExpander *me,
    const MbTokStream *in,
    MbTokStream *out
);

/* Expand all macros in a token tree into out_root (caller frees out_root). */
bool mb_me_expand_tree(
    MbMacroExpander *me,
    const MbTokenTree *in_root,
    MbTokenTree *out_root
);

/* Evaluate a cfg(...) predicate token slice directly. */
bool mb_me_eval_cfg(
    MbMacroExpander *me,
    const MbTok *toks,
    size_t len,
    bool *out_result
);

const MbMeError *mb_me_last_error(const MbMacroExpander *me);

bool mb_me_has_exported_macro(
    const MbMacroExpander *me,
    const char *crate_name,
    const char *macro_name
);

#endif /* MBLAZE_MACRO_EXPAND_H */
