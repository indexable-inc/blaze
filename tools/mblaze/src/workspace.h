#ifndef MBLAZE_WORKSPACE_H
#define MBLAZE_WORKSPACE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/*
 * mblaze Strict ISO C99 Multi-Crate Workspace Driver
 *
 * Standalone zero-dependency workspace loader, #[cfg(...)] evaluator,
 * .rs/.bl module tree resolver, deterministic .mbi cross-crate public
 * interface serializer (with O(1) lookup index), and parallel cc object
 * compiler & deterministic linker.
 */

/* =========================================================================
 * Error Reporting (explicit, zero ambient globals)
 * ========================================================================= */

typedef enum MbWsErrCode {
    MB_WS_OK = 0,
    MB_WS_ERR_INVALID_ARG,
    MB_WS_ERR_OOM,
    MB_WS_ERR_IO,
    MB_WS_ERR_TOML_SYNTAX,
    MB_WS_ERR_CFG_SYNTAX,
    MB_WS_ERR_MISSING_FIELD,
    MB_WS_ERR_NOT_FOUND,
    MB_WS_ERR_AMBIGUOUS_EXT,
    MB_WS_ERR_AMBIGUOUS_MOD,
    MB_WS_ERR_CYCLE,
    MB_WS_ERR_MBI_FORMAT,
    MB_WS_ERR_COMPILE_FAILED,
    MB_WS_ERR_LINK_FAILED
} MbWsErrCode;

typedef struct MbWsError {
    MbWsErrCode code;
    uint32_t line;
    char path[512];
    char message[512];
} MbWsError;

void mb_ws_error_clear(MbWsError *err);

/* =========================================================================
 * Target Configuration & Full #[cfg(...)] Evaluator
 * ========================================================================= */

typedef struct MbTargetCfg {
    const char *target_os;            /* e.g. "macos", "linux", "windows" */
    const char *target_arch;          /* e.g. "aarch64", "x86_64" */
    const char *target_vendor;        /* e.g. "apple", "pc", "unknown" */
    const char *target_family;        /* e.g. "unix", "windows" */
    const char *target_pointer_width; /* e.g. "64", "32" */
    const char *target_endian;        /* e.g. "little", "big" */
    const char *target_env;           /* optional, e.g. "gnu", "musl", "msvc", "" */
    const char *const *features;      /* active feature names */
    size_t feature_count;
    bool cfg_test;
    bool debug_assertions;
    bool blaze_check;
    bool blaze;
    const char *const *extra_flags;   /* optional extra bare cfg predicates */
    size_t extra_flag_count;
} MbTargetCfg;

/* Return an explicit host MbTargetCfg inferred from compile-time macros. */
MbTargetCfg mb_target_cfg_host(void);

/* Stage-0 scalar CAS widths. Macro tokens need not be NUL-terminated. */
bool mb_target_has_atomic(const MbTargetCfg *cfg, const char *width, size_t len);

/*
 * Evaluate a Rust #[cfg(...)] boolean predicate expression against `cfg`.
 *
 * Accepts either a raw predicate expression (e.g. `all(unix, not(test))`)
 * or a wrapped `cfg(...)` / `#[cfg(...)]` / `#![cfg(...)]` form.
 * Returns true on valid syntax (writing `*out_result`), false on syntax error.
 */
bool mb_cfg_eval(const char *expr, const MbTargetCfg *cfg, bool *out_result, MbWsError *err);

/* =========================================================================
 * .rs + .bl Module Tree & Crate Root Discovery
 * ========================================================================= */

typedef enum MbCrateRootKind {
    MB_ROOT_LIB = 0,
    MB_ROOT_BIN = 1
} MbCrateRootKind;

/*
 * Auto-discover a crate root:
 *   MB_ROOT_LIB -> <crate_dir>/src/lib.bl or <crate_dir>/src/lib.rs
 *   MB_ROOT_BIN -> <crate_dir>/src/main.bl or <crate_dir>/src/main.rs
 * Emits MB_WS_ERR_AMBIGUOUS_EXT if both .bl and .rs exist.
 */
bool mb_ws_discover_crate_root(
    const char *crate_dir,
    MbCrateRootKind kind,
    char *out_path,
    size_t out_cap,
    MbWsError *err
);

/*
 * Resolve `mod <mod_name>;` from `parent_file`.
 *
 * If `explicit_path_attr` is non-NULL (from `#[path = "..."]`), resolves it
 * relative to `dirname(parent_file)` (or directly if absolute).
 * Otherwise probes:
 *   <base>/<mod_name>.bl
 *   <base>/<mod_name>.rs
 *   <base>/<mod_name>/mod.bl
 *   <base>/<mod_name>/mod.rs
 * where `<base>` is `dirname(parent_file)` for crate/mod roots (`lib.{rs,bl}`,
 * `main.{rs,bl}`, `mod.{rs,bl}`, or a directory path) and
 * `<dirname>/<stem>` for non-root module files (`foo.rs` -> `foo/`).
 *
 * Emits MB_WS_ERR_AMBIGUOUS_EXT if both .bl and .rs exist at the same level,
 * or MB_WS_ERR_AMBIGUOUS_MOD if both flat and `<mod>/mod.*` exist.
 */
bool mb_ws_resolve_mod_path(
    const char *parent_file,
    const char *mod_name,
    const char *explicit_path_attr,
    char *out_path,
    size_t out_cap,
    MbWsError *err
);

/* =========================================================================
 * Cargo.toml Manifest & Workspace Graph Resolver
 * ========================================================================= */

typedef struct MbFeatureEntry {
    char *name;
    char **items;
    size_t item_count;
} MbFeatureEntry;

typedef struct MbBinTarget {
    char *name;
    char *path;
    char **required_features;
    size_t required_feature_count;
} MbBinTarget;

typedef struct MbDepSpec {
    char *dep_key;          /* key as written in [dependencies] (local alias) */
    char *package;          /* real package name if renamed via `package = "..."` */
    char *path;             /* path as written (or inherited from workspace) */
    char *cfg_expr;         /* non-NULL if from [target.'cfg(...)'.dependencies] */
    char **features;        /* explicitly requested features */
    size_t feature_count;
    bool default_features;  /* true unless `default-features = false` */
    bool default_features_set;
    bool optional;
    bool workspace;         /* true if `workspace = true` */
} MbDepSpec;

typedef struct MbCrateManifest {
    char *manifest_path;    /* normalized path to Cargo.toml */
    char *crate_dir;        /* normalized directory containing Cargo.toml */
    char *name;             /* [package] name */
    char *edition;          /* [package] edition (or inherited from workspace) */
    bool edition_workspace;

    bool has_lib;
    char *lib_name;         /* [lib] name (defaults to name with '-' -> '_') */
    char *lib_path;         /* normalized path to lib root (.bl/.rs) */

    MbBinTarget *bins;
    size_t bin_count;

    MbFeatureEntry *features;
    size_t feature_count;

    /* Normal + target-conditional dependencies ONLY (dev/build-deps excluded). */
    MbDepSpec *deps;
    size_t dep_count;
} MbCrateManifest;

typedef struct MbWorkspaceRoot {
    char *root_dir;
    char *manifest_path;
    char *pkg_edition;
    MbDepSpec *ws_deps;
    size_t ws_dep_count;
} MbWorkspaceRoot;

typedef struct MbGraphNode {
    MbCrateManifest manifest;
    char **active_features;
    size_t active_feature_count;
    size_t *dep_indices;    /* deduplicated indices into MbWorkspaceGraph.nodes */
    size_t dep_count;
} MbGraphNode;

typedef struct MbWorkspaceGraph {
    MbWorkspaceRoot workspace;
    bool has_workspace;
    MbGraphNode *nodes;
    size_t node_count;
    /* Deterministic topological build order (Kahn + lexicographic tie-break):
     * dependencies always appear strictly before dependents. */
    size_t *topo_order;
    size_t topo_count;
    /* Non-path external dependency names encountered (e.g. crates.io). */
    char **external_deps;
    size_t external_dep_count;
} MbWorkspaceGraph;

typedef struct MbResolveOpts {
    const MbTargetCfg *target_cfg;        /* required (if NULL, uses mb_target_cfg_host()) */
    const char *const *root_features;     /* extra features enabled on root crate */
    size_t root_feature_count;
    bool no_default_features;             /* disable root crate's "default" feature */
    bool allow_external_deps;             /* if false, fail on non-path deps */
    const char *workspace_root_override;  /* optional explicit workspace root dir */
} MbResolveOpts;

/*
 * Parse a single crate's Cargo.toml (`manifest_or_dir` may be either the
 * crate directory or its `Cargo.toml` file path).
 * Parses [package], [lib], [[bin]], [features], [dependencies], and
 * [target.'cfg(...)'.dependencies]; ignores [dev-dependencies] and
 * [build-dependencies]. Auto-discovers src/lib.{bl,rs} and src/main.{bl,rs}.
 */
bool mb_ws_load_crate(
    const char *manifest_or_dir,
    const MbWorkspaceRoot *ws_root, /* optional, may be NULL */
    MbCrateManifest *out_manifest,
    MbWsError *err
);
void mb_ws_crate_free(MbCrateManifest *manifest);

/*
 * Discover and load the nearest enclosing workspace Cargo.toml containing
 * `[workspace]`, starting from `start_dir`. Returns true and sets `*out_found`
 * accordingly; returns false only on parse/IO error.
 */
bool mb_ws_find_workspace_root(
    const char *start_dir,
    MbWorkspaceRoot *out_ws,
    bool *out_found,
    MbWsError *err
);
void mb_ws_root_free(MbWorkspaceRoot *ws);

/*
 * Resolve the full transitive local crate dependency closure starting at
 * `root_manifest_or_dir`, evaluating #[cfg(...)] target dependencies and
 * Cargo feature unification, and producing a 100% deterministic topological
 * build order via Kahn's algorithm with lexicographic tie-breaking.
 * Reports cycles cleanly with MB_WS_ERR_CYCLE.
 */
bool mb_ws_resolve_graph(
    const char *root_manifest_or_dir,
    const MbResolveOpts *opts,
    MbWorkspaceGraph *out_graph,
    MbWsError *err
);
void mb_ws_graph_free(MbWorkspaceGraph *graph);

/*
 * Select a resolved package or library and its transitive dependencies.
 * The output retains the original node indices, order, and active features.
 * out_order must have room for at least graph->topo_count indices.
 */
bool mb_ws_select_subgraph(
    const MbWorkspaceGraph *graph,
    const char *pkg_or_lib_name,
    size_t *out_root_idx,
    size_t *out_order,
    size_t out_cap,
    size_t *out_count,
    MbWsError *err
);

/* =========================================================================
 * Cross-Crate Public Interface Table (.mbi format, O(1) lookup)
 * ========================================================================= */

/* Shared with export_graph.h. Append kinds to preserve .mbi sort order. */
typedef enum MbSymKind {
    MB_SYM_STRUCT = 0,
    MB_SYM_ENUM,
    MB_SYM_FN,
    MB_SYM_CONST,
    MB_SYM_STATIC,
    MB_SYM_TRAIT,
    MB_SYM_TYPE_ALIAS,
    MB_SYM_REEXPORT,
    MB_SYM_MACRO,
    MB_SYM_UNION,
    MB_SYM_MOD,
    MB_SYM_VARIANT
} MbSymKind;

typedef struct MbExportSym {
    MbSymKind kind;
    char *module_path;      /* e.g. "" for crate root, or "foo::bar" */
    char *name;             /* exported item identifier */
    char *c_symbol;         /* lowered C99 link symbol name (may be "") */
    char *signature;        /* canonical Rust/mblaze type or fn signature */
    char *reexport_target;  /* target path for MB_SYM_REEXPORT (may be "") */
    char *generics;         /* generic parameter list e.g. "<T: Copy>" (may be "") */
    char *detail;           /* struct fields / enum variants / trait methods */
    bool is_unsafe;
    bool is_const;
} MbExportSym;

typedef struct MbCrateIface {
    char *crate_name;
    char *edition;
    uint64_t source_digest;
    MbExportSym *symbols;
    size_t symbol_count;
    size_t symbol_cap;
    /* Internal O(1) open-addressed lookup hash table (index + 1, 0 = empty). */
    size_t *index_slots;
    size_t index_cap;
} MbCrateIface;

void mb_mbi_init(MbCrateIface *iface, const char *crate_name, const char *edition, uint64_t source_digest);
void mb_mbi_free(MbCrateIface *iface);

bool mb_mbi_add_symbol(MbCrateIface *iface, const MbExportSym *sym, MbWsError *err);

/* O(1) lookup of an exported symbol by (module_path, name). */
const MbExportSym *mb_mbi_lookup(const MbCrateIface *iface, const char *module_path, const char *name);

/*
 * Deterministically serialize `iface` into a heap-allocated NUL-terminated
 * buffer (caller frees `*out_buf` with `free()`). Output is canonically
 * sorted and protected by a 64-bit FNV-1a integrity checksum.
 */
bool mb_mbi_serialize(const MbCrateIface *iface, char **out_buf, size_t *out_len, MbWsError *err);
bool mb_mbi_deserialize(const char *buf, size_t len, MbCrateIface *out_iface, MbWsError *err);

bool mb_mbi_write_file(const MbCrateIface *iface, const char *path, MbWsError *err);
bool mb_mbi_read_file(const char *path, MbCrateIface *out_iface, MbWsError *err);

/* =========================================================================
 * Parallel Multi-Core cc Object Compiler & Deterministic Linker
 * ========================================================================= */

typedef struct MbCompileUnit {
    const char *c_path;     /* input .c file path */
    const char *o_path;     /* output .o file path */
} MbCompileUnit;

typedef struct MbCompileOpts {
    const char *cc_bin;               /* defaults to "cc" if NULL */
    const char *const *extra_cflags;  /* optional extra compile flags */
    size_t extra_cflag_count;
    const char *const *extra_ldflags; /* optional extra link flags */
    size_t extra_ldflag_count;
    size_t jobs;                      /* max parallel workers; 0 = auto CPU count */
    bool suppress_output;             /* redirect child stdout/stderr to /dev/null */
} MbCompileOpts;

typedef struct MbCompileResult {
    bool ok;
    int exit_status;          /* non-zero exit code (or 128+sig) on failure */
    size_t compiled_count;    /* number of .o files successfully compiled */
    size_t failed_index;      /* index in `units` that failed (SIZE_MAX if link failed) */
    bool failed_in_link;
    char failed_path[512];    /* failing .c path or output executable path */
} MbCompileResult;

/*
 * Compile `unit_count` C99 files in parallel using a bounded fork/execvp/waitpid
 * pool with `-std=c99 -O2 -c`, and if `out_exe != NULL`, link the resulting `.o`
 * files into `out_exe` in exact deterministic input order (`units[0..unit_count-1]`).
 */
bool mb_ws_compile_objects_parallel(
    const MbCompileUnit *units,
    size_t unit_count,
    const char *out_exe,
    const MbCompileOpts *opts,
    MbCompileResult *out_result,
    MbWsError *err
);

#endif /* MBLAZE_WORKSPACE_H */
