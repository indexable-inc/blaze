//! Item-layer name resolution. The cell solver decides imports, glob edges and macro
//! paths from module declarations and the scopes exported by dependencies. It expands
//! item macros as their paths become known and incorporates the declarations they write.
//!
//! The solver writes the resulting module scopes and can record the cell dependencies of
//! each group of modules for on-demand resolution. [`ScopeFacts`] supplies declarations,
//! crate roots and macro expansions. [`resolve::resolve_crates`] drives a graph of crates,
//! and [`crate_scope`] handles the records for individual crates.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
// `#![blaze::sans_io]` in each sans-IO module; inert under rustc.
#![register_tool(blaze)]
// Shipped code names no `std::` or `alloc::` path (the locks between the solver's threads are
// blaze_lock's); the tests still do until their collections move (phase 2 of the bstd wave).
#![deny(blaze::std_use)]

// The tests' `std` (their collections, threads, `thread_local!` plants); shipped code has none.
#[cfg(test)]
extern crate std;

pub mod apart;
pub mod asked;
// `#[link_name = concat!(..)]`: an attribute value written as a macro call, expanded at its item.
pub mod attr_values;
pub mod blocks;
pub mod call_refusal;
pub mod expanded_blocks;
pub mod expansion_origins;
#[cfg(feature = "records")]
pub mod expansion_records;
pub mod nested_input;
pub mod crate_roots;
mod builtin;
// The cell core (bottom.md section 6): the names records' one writer.
pub mod cell_key;
mod cells;
pub mod compact_index;
pub mod crate_env;
pub mod crate_scope;
mod dir_modules;
pub use dir_modules::{LowerDirModulesError, PositionOverflow, lower_with_dir_modules};
pub use task::lower;
pub mod expansions;
mod facts;
pub mod failed_call;
// D189 Step 1: held bodies record (`BZHB` v2) isolating function body scopes from CrateScope.
pub mod held_bodies_record;
pub mod main_call;
pub mod macro_effect;
pub mod surface;
// D189 step 4: a body's block scopes solved as the body's own.
#[cfg(feature = "records")]
pub mod body_scope;
/// Macro names and prepared definitions for expanding ZIR bodies.
pub mod body_macros;
pub mod graph;
pub(crate) mod guarded;
pub use guarded::{Guarded, GuardedString, GuardedVec};
pub mod include_place;
pub mod left_reads;
// The library features a toolchain crate declares for one cfg (the build-script probe's E0635).
pub mod lib_features;
pub mod included;
#[cfg(feature = "records")]
pub mod items_record;
// D116: names at module grain (tables of links, `Imports`, their part reads and the hop walk).
pub mod links;
pub mod names;
#[cfg(feature = "records")]
pub mod names_cells;
pub mod names_record;
pub mod package_path;
pub mod prepares;
pub mod public_api;
pub use public_api::PublicApiSlice;
mod read;
pub mod refused;
pub mod resolve;
mod scope;
pub mod scope_record;
mod shards;
pub(crate) mod sync_shim;
pub mod task;
pub mod tests_record;
pub mod tree_record;
pub mod units;
// A path that failed behind a failed dependency: unknown, not absent (turso c1647).
pub mod waits_on;

#[cfg(test)]
mod tests;

pub use builtin::{
    BUILTIN_TYPES, Builtin, PREFIX as BUILTIN_PREFIX, SMALL_FLOAT_TYPES, arbitrary_int_type, builtin_of, builtin_type, builtin_type_in,
    is_builtin_type,
};
pub use facts::{Name, RecordFacts, ScopeFacts};

pub use cells::{
    DecideCheck, DecideError, Difference as DecideDifference, Layer as CellLayer, Value as CellValue, GroupRecords, GroupRef, MemberRefusal as GroupMemberRefusal, Members as GroupMembers, OneGroup as OneGroupSolver, OneGroupRefusal, Solved as GroupsSolved, Edit as GroupsEdit, EditError as GroupsEditError, Edited as GroupsEdited, GROUP_ABSENT, GroupOwnError, GroupRead, GroupRecordError, GroupSeen, GroupShape, GroupSolver,
    GroupsError, ItemResult as CellResult, NameGroup, NodeAt as GroupNodeAt, Outcome as CellOutcome, globs_cell as group_globs_cell, most_entries as group_most_entries,
    own_digest as group_own_digest, re_solve as re_solve_groups, DemandError as GroupDemandError, Demanded as GroupsDemanded, DemandedOpts as GroupsDemandedOpts, MOST_DEMAND_DEPTH, MOST_DEMAND_SOLVES, MemberRefusalOf as GroupMemberRefusalOf, demand as demand_groups, names_on_demand, OnDemand as NamesOnDemand, OnDemandError as NamesOnDemandError, OnDemandRefused as NamesOnDemandRefused, LazyDep, Want as NamesWant, MOST_WANT_ROUNDS, textual_cell as group_textual_cell, write_groups,
};

/// Measures the cell core on one crate's module tree under `root` (bottom.md section 6).
/// `expand(call, def)` makes the expansion and [`ScopeFacts::with_expansion`] lends it
/// to the solver. At the end, `visit` receives each import's and call's answer.
pub fn cells_count<'a, F: ScopeFacts>(
    facts: &F,
    root: blaze_id::ItemKey,
    alloc: blaze_own::Alloc<'a>,
    now: &dyn Fn() -> u64,
    expand: &dyn Fn(blaze_id::ItemKey, Def),
    visit: &mut dyn FnMut(CellResult<'_, F::Name>),
) -> Result<cells::CellRun, cells::CellError> {
    let t0 = now();
    let mut c = cells::Cells::load(facts, root, alloc)?;
    let t1 = now();
    c.run(facts, expand, &[])?;
    let t2 = now();
    for r in c.results() {
        visit(r);
    }
    Ok(cells::CellRun { stats: c.stats, load_ns: t1.saturating_sub(t0), run_ns: t2.saturating_sub(t1), probe_centi_ns: c.probe_cost(now) })
}
pub use read::{NameAnswer, Read};
pub use scope::Resolved;

/// The bound on walks through macro expansion origins.
pub const MAX_EXPANSIONS: usize = 1 << 16;

/// The module nesting bound.
pub const MAX_MODULE_DEPTH: usize = 128;

/// The default expansion depth limit, overridden by a crate's `recursion_limit`.
pub const RECURSION_LIMIT: u16 = 128;

// The item layer's words and working forms, from their one home.
pub use blaze_surface::{
    AmbiguityKind, AnonImport, Binding, BindingState, CallShape, ChildModDecl, CrateRootBuilder,
    CrateRootHead, DeclaredItem, DeclsBuilder, Def, DefKind, Dep, Edition, ExpandedDecls,
    ExternCrateDecl, ExternTarget, GlobEdge, MacroCallDecl, MacroRulesDecl, MacroShapes, MacroUse,
    ModuleInfo, NameListView,
    Namespace, Origin, Path, PathKind, Rename, ScopeBuilder, ScopeEntry, ScopeError, Site,
    TextualDef, TextualMark, Unresolved, UseDecl, UseForm, UseSite, Visibility, VisibilityClass,
    WrittenVis, globs_digest, Asker, Node, Passed, SeenFrom, Sources, Through, through,
};
