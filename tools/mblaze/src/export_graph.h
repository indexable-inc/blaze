#ifndef MBLAZE_EXPORT_GRAPH_H
#define MBLAZE_EXPORT_GRAPH_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * mblaze Strict ISO C99 3-Namespace Transitive `pub use` & Cross-Crate
 * Symbol Export Graph
 *
 * Self-contained fixed-point name & re-export resolver supporting:
 *   - Rust's 3 orthogonal namespaces: TYPE, VALUE, MACRO (e.g. tuple/unit
 *     structs live in both TYPE and VALUE; `pub use a::Foo;` re-exports all
 *     visible namespaces bound to `Foo`).
 *   - Exact Rust visibility lattice: PRIVATE (owner + descendants),
 *     PUB_SUPER (parent + descendants), PUB_CRATE (same crate), PUB (all).
 *   - Multi-crate module hierarchies, `--extern` bindings, module aliasing,
 *     and enum variant scopes (`use MyEnum::*;`, `use MyEnum::Variant;`).
 *   - All `use` forms: simple, aliased (`as`), anonymous trait imports (`as _`),
 *     `self`-in-tree (`{self, Foo, Bar as Baz}`), globs (`*`), and leading
 *     paths (`crate::`, `self::`, chained `super::`, `::extern_crate::`, and
 *     extern crate root names).
 *   - Deterministic fixed-point solver across arbitrary transitive `pub use` +
 *     glob + cross-crate chains with guaranteed termination under cyclic globs,
 *     diamond re-export deduplication, true glob ambiguity detection, and
 *     explicit-shadows-glob precedence.
 *   - O(1) interned hash-indexed path resolution and `list_in_scope_traits`
 *     for method dispatch in `trait_solver.c`.
 */

/* =========================================================================
 * Identifiers & Sentinels (zero ULL literals; strict C99 UINT64_C)
 * ========================================================================= */

typedef uint32_t MbCrateId;
typedef uint32_t MbModId;
typedef uint64_t MbDefId;

#define MB_CRATE_NONE ((MbCrateId)0xFFFFFFFFu)
#define MB_MOD_NONE   ((MbModId)0xFFFFFFFFu)
#define MB_DEF_NONE   UINT64_C(0xFFFFFFFFFFFFFFFF)

/* =========================================================================
 * 3-Namespace Symbol Model & Visibility Lattice
 * ========================================================================= */

typedef enum MbNamespace {
    MB_NS_TYPE  = 0,
    MB_NS_VALUE = 1,
    MB_NS_MACRO = 2,
    MB_NS_COUNT = 3
} MbNamespace;

#define MB_NS_MASK_TYPE  ((uint8_t)(1u << 0u))
#define MB_NS_MASK_VALUE ((uint8_t)(1u << 1u))
#define MB_NS_MASK_MACRO ((uint8_t)(1u << 2u))
#define MB_NS_MASK_ALL   ((uint8_t)(MB_NS_MASK_TYPE | MB_NS_MASK_VALUE | MB_NS_MASK_MACRO))

typedef enum MbVis {
    MB_VIS_PRIVATE   = 0, /* Visible to owner_mod and all descendants */
    MB_VIS_PUB_SUPER = 1, /* Visible to parent(owner_mod) and all descendants */
    MB_VIS_PUB_CRATE = 2, /* Visible to all modules in the same crate */
    MB_VIS_PUB       = 3  /* Visible to all modules in all crates */
} MbVis;

typedef enum MbSymKind {
    MB_SYM_STRUCT = 0,
    MB_SYM_ENUM,
    MB_SYM_UNION,
    MB_SYM_TYPE_ALIAS,
    MB_SYM_TRAIT,
    MB_SYM_FN,
    MB_SYM_CONST,
    MB_SYM_STATIC,
    MB_SYM_MOD,
    MB_SYM_MACRO,
    MB_SYM_VARIANT
} MbSymKind;

/* =========================================================================
 * Use-Tree Registration Types
 * ========================================================================= */

typedef enum MbEgUseItemKind {
    MB_EG_USE_NAME = 0, /* `prefix::name` or `prefix::name as alias` */
    MB_EG_USE_SELF = 1, /* `prefix::self` or `prefix::self as alias` */
    MB_EG_USE_GLOB = 2  /* `prefix::*` */
} MbEgUseItemKind;

typedef struct MbEgUseTreeItem {
    MbEgUseItemKind kind;
    const char *name;          /* Required for MB_EG_USE_NAME; ignored otherwise */
    const char *alias_or_null; /* Optional rename (use "_" for anonymous trait import) */
} MbEgUseTreeItem;

/* =========================================================================
 * Solve Statistics & Query Result Types
 * ========================================================================= */

typedef enum MbEgResStatus {
    MB_EG_RES_OK = 0,
    MB_EG_RES_NOT_FOUND,
    MB_EG_RES_PRIVATE,
    MB_EG_RES_AMBIGUOUS,
    MB_EG_RES_INVALID_PATH
} MbEgResStatus;

typedef struct MbEgResolveResult {
    MbEgResStatus status;
    MbDefId def_id;
    MbDefId ambig_def_id;      /* Second distinct DefId on MB_EG_RES_AMBIGUOUS */
    MbCrateId crate_id;
    MbModId owner_mod;
    MbModId target_mod;        /* Module/enum scope if MB_SYM_MOD or MB_SYM_ENUM */
    MbSymKind kind;
    MbNamespace resolved_ns;   /* Matched namespace (first matched if multi-ns) */
    uint8_t matched_ns_mask;   /* Bitmask of namespaces matching this DefId */
    const char *name;          /* Canonical item name */
    const char *c_symbol;      /* Canonical C99 symbol name (may be NULL) */
    size_t failed_seg_idx;     /* Segment index where resolution failed */
} MbEgResolveResult;

typedef struct MbEgTraitEntry {
    MbDefId def_id;
    MbCrateId crate_id;
    MbModId owner_mod;
    const char *name;          /* Canonical trait name */
    const char *bound_name;    /* Bound name in from_mod (or "_" if anonymous) */
    const char *c_symbol;      /* Canonical C99 symbol name (may be NULL) */
} MbEgTraitEntry;

typedef struct MbEgExportEntry {
    MbDefId def_id;
    MbCrateId crate_id;
    MbModId owner_mod;
    MbModId target_mod;
    MbSymKind kind;
    MbNamespace ns;
    const char *bound_name;    /* Exported name in target_mod */
    const char *orig_name;     /* Canonical item name */
    const char *c_symbol;      /* Canonical C99 symbol name (may be NULL) */
} MbEgExportEntry;

typedef struct MbEgSolveStats {
    uint32_t iterations;       /* Number of fixed-point rounds executed */
    bool converged;            /* True if exact fixed point was reached */
    bool oom;                  /* True if any internal allocation failed */
    size_t total_uses;         /* Total registered use directives */
    size_t resolved_uses;      /* Use directives that resolved >= 1 binding */
    size_t unresolved_uses;    /* Use directives that resolved 0 bindings */
    size_t ambiguous_slots;    /* Distinct (mod, ns, name) slots with ambiguity */
    uint32_t cycle_breaks;     /* Rounds run in monotone stabilization mode */
} MbEgSolveStats;

/* =========================================================================
 * Opaque Graph Container (stack- or heap-allocatable via init/free)
 * ========================================================================= */

typedef struct MbExportGraphImpl MbExportGraphImpl;

typedef struct MbExportGraph {
    MbExportGraphImpl *impl;
} MbExportGraph;

/* =========================================================================
 * Lifecycle
 * ========================================================================= */

bool mb_eg_init(MbExportGraph *g);
void mb_eg_free(MbExportGraph *g);

/* =========================================================================
 * Crate, Module & Item Registration
 * ========================================================================= */

/*
 * Register a crate and automatically create its root module.
 * If `root_mod_def_id == MB_DEF_NONE`, a deterministic synthetic DefId is assigned.
 * Returns MB_CRATE_NONE on invalid arguments or OOM.
 */
MbCrateId mb_eg_add_crate(MbExportGraph *g, const char *crate_name, MbDefId root_mod_def_id);

/* Return the root module ID for `crate_id`, or MB_MOD_NONE if invalid. */
MbModId mb_eg_crate_root_mod(const MbExportGraph *g, MbCrateId crate_id);

/*
 * Bind an extern crate name inside `from_crate` (equivalent to
 * `--extern extern_name=target_crate`).
 */
bool mb_eg_add_extern_crate(
    MbExportGraph *g,
    MbCrateId from_crate,
    const char *extern_name,
    MbCrateId target_crate
);

/*
 * Register a child module `mod_name` under `parent_mod` with visibility `vis`.
 * Automatically binds `mod_name` in `parent_mod`'s TYPE namespace as MB_SYM_MOD.
 * If `mod_def_id == MB_DEF_NONE`, a deterministic synthetic DefId is assigned.
 * Returns MB_MOD_NONE on invalid arguments or OOM.
 */
MbModId mb_eg_add_mod(
    MbExportGraph *g,
    MbModId parent_mod,
    const char *mod_name,
    MbVis vis,
    MbDefId mod_def_id,
    const char *c_symbol
);

/*
 * Register an item in `owner_mod`.
 * If `ns_mask == 0`, the default namespace mask for `kind` is used.
 * For tuple/unit structs, pass `MB_NS_MASK_TYPE | MB_NS_MASK_VALUE` or use
 * `mb_eg_add_tuple_struct`.
 */
bool mb_eg_add_item(
    MbExportGraph *g,
    MbModId owner_mod,
    MbDefId def_id,
    const char *name,
    const char *c_symbol,
    MbSymKind kind,
    uint8_t ns_mask,
    MbVis vis
);

/* Convenience helper for tuple/unit structs (bound in both TYPE and VALUE). */
bool mb_eg_add_tuple_struct(
    MbExportGraph *g,
    MbModId owner_mod,
    MbDefId def_id,
    const char *name,
    const char *c_symbol,
    MbVis vis
);

/*
 * Register an enum variant under an existing MB_SYM_ENUM item (`enum_def_id`),
 * inheriting the enum's visibility so `use MyEnum::Variant;` and
 * `use MyEnum::*;` resolve cleanly.
 * If `ns_mask == 0`, defaults to `MB_NS_MASK_TYPE | MB_NS_MASK_VALUE`.
 */
bool mb_eg_add_enum_variant(
    MbExportGraph *g,
    MbDefId enum_def_id,
    MbDefId variant_def_id,
    const char *variant_name,
    const char *c_symbol,
    uint8_t ns_mask
);

/* =========================================================================
 * `use` Statement Registration
 * ========================================================================= */

/*
 * Register a single `use` directive in `in_mod`.
 *   - Simple/Aliased: `is_glob = false`, `segs = ["a", "b", "Foo"]`,
 *     `alias_or_null = NULL` (binds "Foo") or `"Bar"` (binds "Bar") or
 *     `"_"` (anonymous trait import).
 *   - Self import: if `is_glob == false` and the final segment of `segs` is
 *     `"self"` (with `seg_count >= 2`), imports the module designated by the
 *     prefix under its final segment name (or `alias_or_null`).
 *   - Glob: `is_glob = true`, `segs = ["a", "b"]` (or `["super"]`, `["crate", "prelude"]`,
 *     `["blaze_own"]`). `alias_or_null` must be NULL.
 */
bool mb_eg_add_use(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    const char *alias_or_null,
    bool is_glob
);

/*
 * Register an explicit `self` import (`use a::b::{self [as alias]};`).
 * `segs` is the path to the module itself (without a trailing `"self"` segment).
 */
bool mb_eg_add_use_self(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    const char *alias_or_null
);

/*
 * Register a `use` tree sharing a common prefix (`use a::b::{self, Foo, Bar as Baz, *};`).
 */
bool mb_eg_add_use_tree(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *prefix_segs,
    size_t prefix_count,
    const MbEgUseTreeItem *items,
    size_t item_count
);

/*
 * Parse and register a Rust `use` path expression string, e.g.:
 *   "a::b::Foo"
 *   "a::b::Foo as Bar"
 *   "a::b::*"
 *   "a::b::{self, Foo, Bar as Baz, sub::{X, *}}"
 *   "::blaze_own::prelude::*"
 *   "super::super::Item"
 *   "crate::traits::MyTrait as _"
 * Trailing semicolon and surrounding whitespace are allowed.
 */
bool mb_eg_add_use_str(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    const char *use_path_expr
);

/* =========================================================================
 * Fixed-Point Solver
 * ========================================================================= */

/*
 * Iterate all `use` directives to an exact deterministic fixed point across
 * arbitrary transitive `pub use`, glob `*`, and cross-crate re-export chains.
 * Safe to call multiple times after adding additional items or `use` entries.
 */
MbEgSolveStats mb_eg_solve(MbExportGraph *g);

/* =========================================================================
 * Queries (const-safe, O(1) per path segment)
 * ========================================================================= */

/*
 * Resolve `segs[0..seg_count]` starting from `from_mod` within `ns_mask`.
 * If `ns_mask == 0`, defaults to `MB_NS_MASK_ALL`.
 */
MbEgResolveResult mb_eg_resolve_path(
    const MbExportGraph *g,
    MbModId from_mod,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    uint8_t ns_mask
);

/*
 * Parse a `::`-delimited path string (with optional leading `::`) and resolve
 * from `from_mod` within `ns_mask`.
 */
MbEgResolveResult mb_eg_resolve_path_str(
    const MbExportGraph *g,
    MbModId from_mod,
    const char *path_str,
    uint8_t ns_mask
);

/*
 * Resolve a path simultaneously in all 3 namespaces (TYPE, VALUE, MACRO),
 * writing `out_per_ns[MB_NS_TYPE]`, `out_per_ns[MB_NS_VALUE]`, and
 * `out_per_ns[MB_NS_MACRO]`.
 */
void mb_eg_resolve_path_all_ns(
    const MbExportGraph *g,
    MbModId from_mod,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    MbEgResolveResult out_per_ns[MB_NS_COUNT]
);

/*
 * List every trait in scope in `from_mod` (direct definitions, explicit
 * imports, `as _` anonymous imports, and unshadowed glob imports),
 * deduplicated by `def_id` and sorted deterministically by `def_id`.
 *
 * Writes up to `out_cap` entries into `out_entries` (may be NULL if `out_cap == 0`).
 * Returns the total number of in-scope traits.
 */
size_t mb_eg_list_in_scope_traits(
    const MbExportGraph *g,
    MbModId from_mod,
    MbEgTraitEntry *out_entries,
    size_t out_cap
);

/*
 * List every symbol in `target_mod` visible to `viewer_mod` within `ns_mask`
 * (sorted deterministically by `(ns, bound_name)`).
 * Writes up to `out_cap` entries into `out_entries` (may be NULL if `out_cap == 0`).
 * Returns the total number of visible exports.
 */
size_t mb_eg_list_mod_exports(
    const MbExportGraph *g,
    MbModId target_mod,
    MbModId viewer_mod,
    uint8_t ns_mask,
    MbEgExportEntry *out_entries,
    size_t out_cap
);

/* =========================================================================
 * Helpers
 * ========================================================================= */

bool mb_eg_is_visible(
    const MbExportGraph *g,
    MbModId owner_mod,
    MbVis vis,
    MbModId viewer_mod
);

uint8_t mb_eg_default_ns_mask(MbSymKind kind);
const char *mb_eg_res_status_str(MbEgResStatus status);
const char *mb_eg_sym_kind_str(MbSymKind kind);

#endif /* MBLAZE_EXPORT_GRAPH_H */
