//! The cell core of the name solver (bottom.md section 6, "The cell core (2026-11-16)"), stage 2:
//! named imports, glob imports and item-position macro calls of one crate.
//!
//! A macro call is an item like an import: its path reads the textual scope of `macro_rules!`
//! first, then cells in the macro namespace. A module's calls not expanded yet are its growth: a
//! `Globs` cell waits on them wherever an expansion could still write the name (always outside
//! the macro namespace; in it, while the globs bring nothing), so no cell is decided "not there"
//! before its module stops growing. A resolved call is expanded through the driver and
//! [`ScopeFacts::with_expansion`]. Its output becomes a new text fragment in its module.
//!
//! A cell is (module, namespace, name, layer) and is decided once. An item (an import) is run
//! from the top over final reads of cells; reading an undecided cell leaves one waiter record
//! and stops the item. At a quiet point the undecided nodes are condensed by an iterative Tarjan
//! pass: a sink of cells alone is a glob cycle decided as its least fixed point, a sink with
//! items is a stall whose items fail. The worklist is two ordered sets, so the outcome and the
//! counters never depend on the order anything was pushed in.

use core::fmt;

use blaze_id::{CrateItemKey, ItemKey};
use blaze_own::{ABTreeMap, ABTreeSet, Alloc, Int, blaze_int::idx};
use blaze_surface::{CallRole, DeclsBuilder, SurfaceError};

use crate::blocks::ModuleOrigin;
use crate::facts::ScopeFacts;
use crate::guarded::GuardedVec;
use crate::{AmbiguityKind, CallShape, Def, DefKind, Edition, ExternTarget, Namespace, Origin, PathKind, Rename, Unresolved, UseForm, Visibility};

// D116: the old scopes against the records at module grain, name by name.
mod agree;
// D189 step 4: one body's blocks solved over the crate's finished names.
mod body;
mod decide;
mod deps;
mod early;
// E4's incremental half: an edit re-solves the groups whose inputs moved, from the records.
mod edit;
// E4: what the cold solve writes, one record per group of modules (end-state.md D158).
mod groups;
// E13: a crate's groups solved on demand from the modules asked, never the whole crate.
mod lazy;
// E13 across crates: the root crates solved whole, every dependency's groups on demand.
mod lazy_deps;
// D116: a module's tables of links and its `Imports`, from what the core loaded and decided.
mod made;
mod switch;
#[cfg(test)]
mod tests;
mod vis;
#[cfg(test)]
mod world;
mod write;

use early::EarlyAmbiguity;

#[cfg(test)]
pub(crate) use world::{links_agree_world, solve_world};

pub use agree::{Agreed, Answer, AnswersDiffer, Asked, Disagreement};
pub(crate) use body::{BodyTree, FinishedScopes, LoggedEnums, solve_body_in};
#[cfg(feature = "records")]
pub(crate) use body::RecordFinishedScopes;
pub(crate) use made::Tables;
pub use made::TablesError;
pub(crate) use switch::solve_and_write;
pub use decide::{DecideCheck, DecideError, Difference};
pub use groups::{ABSENT as GROUP_ABSENT, GroupRead, GroupSeen, GroupShape, GroupsError, NameGroup, NodeAt, OwnError as GroupOwnError, RecordError as GroupRecordError, write_groups};
use groups::OwnError;
pub use lazy_deps::{LazyDep, MOST_ROUNDS as MOST_WANT_ROUNDS, OnDemand, OnDemandError, Refused as OnDemandRefused, Want, names_on_demand};
pub use lazy::{DemandError, Demanded, DemandedOpts, MOST_DEPTH as MOST_DEMAND_DEPTH, MOST_SOLVES as MOST_DEMAND_SOLVES, demand};
pub use edit::{Edit, EditError, Edited, GroupRecords, GroupRef, GroupSolver, MemberRefusal, MemberRefusalOf, Members, NotIncremental, OneGroup, OneGroupRefusal, Solved, most_entries, re_solve};
#[cfg(test)]
pub(crate) use edit::{EditPlant, re_solve_planted};
pub use groups::{globs_cell, own_digest, textual_cell};
pub use switch::Unwritten;

pub(crate) use deps::{BuiltDeps, DepAnswer, DepNames, EnumNames};

pub(crate) const NAMESPACES: [Namespace; 3] = [Namespace::Types, Namespace::Values, Namespace::Macros];

/// A cell's namespace and layer as one byte of its key.
fn cell_slot(ns: Namespace, layer: Layer) -> u8 {
    ns.byte() * 2 + match layer { Layer::Full => 0, Layer::Globs => 1 }
}

fn ns_at(ns: Namespace) -> usize {
    ns.index()
}

/// Which bindings of a name a cell holds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Layer {
    /// What a path reads: the explicit entry or named import, else the globs.
    Full,
    /// Through the module's globs alone: what a named import of this very name reads.
    Globs,
}

/// A decided cell.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Value {
    NotFound,
    Found(Def, Visibility),
    /// Two different items through globs (R2); the smaller def and its visibility.
    Ambiguous(Def, Visibility),
    /// Brought by an import whose path stage 1 does not follow (`Outcome::Outside`): unknown
    /// here, and so is every answer read from it (never taken as absent).
    Outside,
}

/// One import's or macro call's answer, as [`Cells::results`] lends it.
pub struct ItemResult<'r, N> {
    pub module: ItemKey,
    /// A macro call's key; `None` for an import.
    pub call: Option<ItemKey>,
    pub kind: PathKind,
    pub segments: &'r [N],
    pub glob: bool,
    /// The name a named import binds.
    pub binds: Option<N>,
    /// `None`: left undecided (a bug the run reports first).
    pub outcome: Option<Outcome>,
    /// Why the outcome is `Outside`, when it is.
    pub why: Option<Unfollowed>,
}

/// What an import came to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// What a named import binds in each namespace.
    Named([Option<(Def, Visibility)>; 3]),
    /// A glob's source module.
    Glob(ItemKey),
    Failed(Unresolved),
    /// A path stage 1 does not follow (a plain path missing here, `::`, `$crate`, an enum, another
    /// crate): stage 2's read modes and the extern prelude decide it.
    Outside,
    /// A macro call's path: the macro it names. Its expansion follows.
    Called(Def),
    /// A one-segment attribute naming a built-in attribute (`#[inline]`) that no nearer scope
    /// binds: inert, no macro and no expansion (Reference `attributes.builtin`, "Built-in
    /// attributes index": "built-in attributes"; rustc's built-in attribute scope).
    Inert,
}

/// Why an import or a call is [`Outcome::Outside`]: the form this core does not follow, by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unfollowed {
    /// `$crate` of a crate no dependency read here names.
    DollarCrateUnknown,
    /// A crate (`::name`, `$crate`) whose root module no record read here holds.
    CrateUnread,
    /// `use ::name;`: a crate alone.
    CrateAlone,
    /// A segment before the leaf is itself unknown.
    Through,
    /// A path through an enum to its variants.
    Enum,
    /// A segment names a module no record read here holds.
    ModuleUnread,
    /// The leaf is unknown in some namespace of the module it is read in.
    Leaf,
    /// `use name;` beside a `macro_rules! name` of the module's text.
    TextualImport,
}

impl Unfollowed {
    pub fn at(self) -> usize {
        match self {
            Self::DollarCrateUnknown => 0,
            Self::CrateUnread => 1,
            Self::CrateAlone => 2,
            Self::Through => 3,
            Self::Enum => 4,
            Self::ModuleUnread => 5,
            Self::Leaf => 6,
            Self::TextualImport => 7,
        }
    }
}

/// Why the core stopped, naming the thing.
#[derive(Clone, Debug)]
pub enum CellError {
    Facts { module: ItemKey, error: SurfaceError },
    /// A cycle's least fixed point did not settle within its bound.
    NoFixpoint { module: ItemKey, cells: usize },
    /// The driver was asked to expand the call and the facts still have no expansion of it.
    NotExpanded { call: ItemKey },
    /// Reading the call's expansion failed.
    Expansion { call: ItemKey, error: SurfaceError },
    /// Reading the helper attributes of derive `derive`, called by `call`, failed.
    Helpers { call: ItemKey, derive: ItemKey, error: SurfaceError },
    /// A bug in when cells decide: an expansion writes a name into `module` whose cell was
    /// already decided "not there" (finality, bottom.md section 6).
    DecidedTooEarly { module: ItemKey, ns: Namespace },
    /// A group of a quiet point whose every member is a call spared by the textual rule (R5).
    AllSpared { module: ItemKey },
    /// A call marked `textual_transparent` emitted a `macro_rules!`, `#[macro_use] mod`, or
    /// non-transparent macro call into its expansion fragment (soundness violation, rule 3).
    TextualEffectViolated { call: ItemKey, why: &'static str },
}

impl fmt::Display for CellError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CellError::NotExpanded { call } => write!(f, "call {call:?}: expanded by the driver, but the facts have no expansion"),
            CellError::Expansion { call, error } => write!(f, "call {call:?}: reading its expansion: {error}"),
            CellError::Helpers { call, derive, error } => write!(f, "call {call:?}: reading the helper attributes of derive {derive:?}: {error}"),
            CellError::DecidedTooEarly { module, ns } => {
                write!(f, "module {module:?}: an expansion writes a {ns:?} name whose cell was decided not found (a bug in the core)")
            }
            CellError::AllSpared { module } => write!(f, "module {module:?}: every member of a stalled group is spared by text order"),
            CellError::TextualEffectViolated { call, why } => {
                write!(f, "call {call:?}: marked textual-transparent, but its expansion violated transparency ({why})")
            }
            CellError::Facts { module, error } => write!(f, "module {module:?}: reading its facts: {error}"),
            CellError::NoFixpoint { module, cells } => {
                write!(f, "module {module:?}: a glob cycle of {cells} cells has no fixed point within its bound")
            }
        }
    }
}

/// One real-code run: its counters and its times by the passed clock.
#[derive(Clone, Copy, Debug)]
pub struct CellRun {
    pub stats: CellStats,
    /// Reading the facts into modules, entries and items.
    pub load_ns: u64,
    /// The solve alone.
    pub run_ns: u64,
    /// One hash probe of a cell key, measured on the run's own keys, in hundredths of a ns.
    pub probe_centi_ns: u64,
}

/// The counters that prove the shape.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CellStats {
    pub modules: u64,
    pub names_declared: u64,
    /// Imports.
    pub items: u64,
    /// Tool attributes (`#[rustfmt::skip]`) met: inert, no call made.
    pub tool_attrs: u64,
    /// Calls written at expansion depth `RECURSION_LIMIT` or deeper: errors, never expanded.
    pub too_deep: u64,
    pub cells: u64,
    pub decisions: u64,
    pub waiters: u64,
    pub wakes: u64,
    pub evaluations: u64,
    pub max_evaluations: u64,
    pub quiet_points: u64,
    /// Undecided cells and items condensed, summed over the quiet points.
    pub quiet_nodes: u64,
    /// Groups of cells alone decided as a least fixed point (glob cycles).
    pub cycle_passes: u64,
    pub cycle_cells: u64,
    pub largest_cycle: u64,
    /// Groups holding an import decided as a least fixed point (R5).
    pub stalls: u64,
    /// Imports such a group left not found.
    pub stalled_items: u64,
    /// Macro calls met (module texts and expansions).
    pub calls: u64,
    /// Calls expanded.
    pub expansions: u64,
    /// Walks of the textual scope.
    pub textual_reads: u64,
    /// Calls a stall spared for text order (R5's refinement).
    pub spared: u64,
    /// Plain first segments that missed the module and took an outer binding (R6).
    pub outward: u64,
    /// R6 errors: an expansion not enclosing a use wrote, into the module, the name the use
    /// took from an outer scope (or the use met it there beside a different outer binding).
    pub r6_errors: u64,
    /// Cells of dependencies' modules, each decided from the record when made.
    pub dep_reads: u64,
    /// Paths into another crate whose module no dependency read here holds: left unknown.
    pub dep_absent: u64,
}

/// A bug planted on purpose, one per rule, for the tests' controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CellPlant {
    None,
    /// A `use` that makes a binding more visible than it is writes no `WiderReexport`.
    NoWiderReexport,
    /// The `#[macro_export]` macros an expansion wrote are listed in the order their
    /// expansions were read, not in the module's text order.
    ExportsByExpansionTime,
    /// A tool attribute (`#[rustfmt::skip]`) is a call like any other: its path fails.
    ToolAttrIsACall,
    /// No expansion depth limit: a self-calling macro expands until the load's bound refuses.
    NoRecursionLimit,
    /// `use crate as name;` names nothing (the walk reads no leaf): `name` is not bound.
    CrateRootImportFails,
    /// An enum is no source of names: a path through one stays unknown.
    EnumIsOutside,
    /// A glob of an enum is as visible as the glob alone, not narrowed by the enum's binding.
    EnumGlobNotClamped,
    /// A macro name a glob brings waits for the module's other calls to expand (as a type or a
    /// value does), so two calls named through a glob in one module stall and fail.
    MacroGlobWaits,
    /// R1 broken: a glob binding shadows the module's own entries.
    GlobsShadowExplicit,
    /// R2 broken: the first glob wins over a second bringing another item.
    FirstGlobWins,
    /// R3 broken: a glob cycle is decided as not found.
    CycleNotFound,
    /// R4 broken: a glob brings in what the importer may not see.
    GlobLeaksPrivate,
    /// R5 broken: a stall fails every undecided item, not the sinks' alone.
    StallFailsAll,
    /// Calls are not growth: a cell is decided while its module's calls may still write it.
    CallsNoGrowth,
    /// A call skips the textual scope of `macro_rules!`.
    NoTextualScope,
    /// R5's refinement broken: a call waiting in text order on a call of its group is failed too.
    StallSparesNone,
    /// R6 broken: growth by expansion holds a first segment the outer scope binds.
    OutwardWaits,
    /// R6 broken: no watch, so a later definition by a non-enclosing expansion is no error.
    NoWatch,
    /// R7 broken: a glob candidate wins over a different outer one.
    GlobBeatsOuter,
    /// A block's lexical `use super::*;` is read as a glob import at a first segment: a name
    /// the module around the block binds by a named import is ambiguous with a different
    /// outer one (the `#[macro_use]` prelude's `format` beside `use dep::x as format;`).
    LexicalGlobIsAGlob,
    /// A stalled item whose guess is `Outside` is failed by the stall, not marked first.
    StallFailsOutside,
    /// A path into a dependency's module is unknown (`Outside`), its record unread.
    DepIsOutside,
    /// A glob of a dependency's module brings nothing.
    DepGlobEmpty,
    /// `$crate` of a dependency's macro is taken as this crate's root.
    DollarCrateIsRoot,
    /// A name brought by an `Outside` import is taken as not found.
    OutsideIsNotFound,
    /// A name a local standard prelude lacks stops there: the language prelude is not read.
    NoLanguagePrelude,
    /// R5 broken for calls: a stalled one-segment call an outer scope provides is failed.
    StallFailsOuterCall,
    /// An import through an enum is unknown in the macro namespace too.
    EnumHidesMacros,
    /// R6 broken by order: a definition an earlier expansion wrote beside a different outer
    /// binding wins over it (the answer then depends on which came first).
    InnerAfterWrite,
    /// An `extern crate` item binds nothing in its module (Reference `items.extern-crate`).
    ExternCrateBindsNothing,
    /// R8 broken: a macro-written root `extern crate` adds no extern-prelude name.
    R8AddsNothing,
    /// R8 broken: a macro-written root `extern crate .. as n;` replaces a dependency's `n`.
    R8MacroReplaces,
    /// A `use` of an `extern crate` item is narrowed to the item's own visibility.
    ExternReexportNarrowed,
    /// A `mod` line of a module the facts hold no text of refuses the whole crate.
    UnreadModuleRefuses,
    /// `use a::b::{self};` binds `b` in every namespace.
    SelfImportBindsAll,
    /// A 2015 crate's `use a::b;` starts lexically at its own module, as from 2018 on.
    Use2015Lexical,
    /// `use name;` does not read the textual scope of `macro_rules!`: beside a `macro_rules!
    /// name` of the module's text it is unknown (the core's answer until runner 11).
    NoTextualImport,
    /// `use ::name;` (a crate alone) is unknown (the core's answer until runner 11).
    CrateAloneUnknown,
    /// A block's module has no place in the text around its body: its textual scope ends at
    /// its own text (the core's answer until runner 13: zerocopy's `impl_for_transmute_from`).
    BlockHasNoPlace,
    /// The first segment of a call's path (`a::m!`) found through a glob waits for the module's
    /// other calls (the core's answer until runner 13: icu's `#[derive(yoke::Yokeable,
    /// zerofrom::ZeroFrom)]` under `use icu_provider::prelude::*;` stalled and failed).
    CallPrefixGlobWaits,
    /// A stalled call `a::m!` whose first segment only an outer scope holds fails with the
    /// stall (the core's answer until runner 14: alloy_primitives' `paste::paste!` in a module
    /// whose glob cycle waits on that very call).
    StallFailsOuterPrefixCall,
    /// A stalled one-segment call whose macro a glob source of its module holds decided fails
    /// with the stall (the core's answer until runner 14: objc2_core_foundation's
    /// `cf_objc2_type!` in `generated`, which globs its children and the root, which glob it).
    StallFailsGlobCall,
    /// What a stalled call took while its module's globs were weakly undecided is never read
    /// again: a glob that later brings another candidate of the name is no error.
    SpeculationUnchecked,
    /// At a stall a pending named import of the call's own name does not hold its lookup: the
    /// globs' candidate or an outer one is taken past it.
    StallPassesNamedImport,
    /// A call takes the first candidate of its name whatever its sub-namespace ([`same_sub`]),
    /// and a macro of the wrong shape is called (the core's answer until runner 16).
    SubNamespaceIgnored,
    /// D116's walk (decide.rs) keeps a node's value at once though it read a node still open on
    /// the walk's stack, instead of answering `Absent` until their group closes: a glob cycle
    /// keeps the bottom it saw.
    DecideCachesOpenCycle,
}

type ModId = u32;
type CellId = usize;
type ItemId = u32;
type FragId = u32;
/// An explicit entry of a module: the definition, its visibility, what wrote it (an item or
/// `mod`, an `extern crate`, a `#[macro_export]`) and the fragment it is written in.
type Entry = (Def, Visibility, Origin, FragId);

/// One entry of a text fragment the textual scope sees.
#[derive(Clone, Copy)]
enum Slot<N> {
    /// `macro_rules! name`, and whether it is `#[macro_export]`.
    Rules(N, Def, bool),
    /// `mod child;`, with `#[macro_use]` or not.
    Mod(ModId, bool),
    /// A macro call: its expansion is a fragment at this place.
    Call(ItemId),
}

/// A module's own text or one call's expansion: its textual-scope slots in text order.
struct Frag<'a, N> {
    module: ModId,
    /// Expansion depth, zero for a module's own text.
    depth: u32,
    /// The fragment and position of the call it is the expansion of; `None` for a module's text.
    up: Option<(FragId, u32)>,
    slots: GuardedVec<'a, (u32, Slot<N>)>,
    /// Lazily-populated path-compressed previous live slot index (1-based: 0 means no live slot
    /// at or before this index; `i + 1` means slot `i` may still contribute a `Slot::Rules`, a
    /// `#[macro_use]` `Slot::Mod`, or an ungrown/non-empty `Slot::Call`). Monotonic because
    /// `slots` is immutable after creation and `Item::grown` only transitions `false -> true`.
    prev_live: GuardedVec<'a, u32>,
    /// Permanently `true` once every slot in `slots` is known to contribute neither a
    /// `Slot::Rules`, nor a `#[macro_use]` `Slot::Mod`, nor an ungrown `Slot::Call`.
    textual_empty: bool,
    /// Epoch for which `guess_prev_live` holds a transient path-compressed skip table skipping
    /// permanently dead slots AND ungrown `Slot::Call(j)` present in the active `Guess::items`.
    guess_skip_epoch: u32,
    guess_prev_live: GuardedVec<'a, u32>,
}

/// Path-halving lookup in `prev_live` (1-based cursor `k`: `0` = exhausted, `1..=len` = slot `k - 1`).
#[inline]
fn live_at(prev_live: &mut [u32], mut k: usize) -> usize {
    while let Some(idx) = k.checked_sub(1) {
        let Some(&p32) = prev_live.get(idx) else {
            return 0;
        };
        let p = usize::try_from(p32).unwrap_or(0);
        if p == k {
            return k;
        }
        if let Some(&gp) = p.checked_sub(1).and_then(|i| prev_live.get(i)) {
            if let Some(slot) = prev_live.get_mut(idx) {
                *slot = gp;
            }
        }
        k = p;
    }
    0
}

/// Where a call is written.
#[derive(Clone, Copy)]
struct CallAt {
    key: ItemKey,
    frag: FragId,
    pos: u32,
    /// How it is written (`m!(..)`, `#[m]`, `#[derive(m)]`): which macros it may name.
    shape: CallShape,
}

/// Whether macro `def` is in the sub-namespace a call of `shape` reads (Reference
/// `names.resolution.expansion.macros.intro`: "Macros are split into two sub-namespaces, one
/// for function-like macros, and the other for attributes and derives. Resolution candidates
/// from the incorrect sub-namespace are ignored."). Not a macro: never.
/// What the built-in attribute scope binds a built-in attribute's name to (rustc's
/// `Res::NonMacroAttr(Builtin)`), read only by the attribute call that names it, which is then
/// [`Outcome::Inert`]: never bound in a module, never written to a record. Its first eight
/// bytes (`builtin ` with a space) are no builtin type's (`builtin\0`) and, but by a 2^-64
/// chance, no item's (an item key starts with its crate's hash).
const BUILTIN_ATTR: Def = Def {
    key: ItemKey(blaze_id::ContentId(*b"builtin attribute\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0")),
    kind: DefKind::Other,
};

/// What a derived item's keep call ([`CallRole::Keep`]) is called with when no attribute written
/// after its derives took the item ([`Cells::item_fate`], attr-bang-kind-2): no macro; the
/// driver lowers the call's input, the item, as its expansion (resolve.rs `keep_item`). Never
/// bound in a module, never written to a record. Its bytes are `BUILTIN_ATTR`'s neither and, but
/// by a 2^-64 chance, no item's (an item key starts with its crate's hash).
pub(crate) const KEEP_ITEM: Def = Def {
    key: ItemKey(blaze_id::ContentId(*b"kept item after its derives\0\0\0\0\0")),
    kind: DefKind::Other,
};

/// What a proc-macro crate's harness call ([`CallRole::ProcMacroHarness`], D175) is called
/// with: no macro; the driver lowers the call's input, the `_DECLS` static blaze-scope
/// task/lower.rs `Lower::proc_macro_harness` wrote, as its expansion, declaring no name
/// (resolve.rs `keep_item`, [`crate::resolve`]'s `KeepAs::Harness`). Never bound in a module,
/// never written to a record; its bytes are no other sentinel's and, but by a 2^-64 chance, no
/// item's.
pub(crate) const PROC_MACRO_HARNESS: Def = Def {
    key: ItemKey(blaze_id::ContentId(*b"proc-macro harness _DECLS\0\0\0\0\0\0\0")),
    kind: DefKind::Other,
};

/// What the calls written after a derive on an item decided for one attribute call on it
/// ([`Cells::item_fate`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fate {
    /// Nothing took the item before the call: it resolves by its path.
    Open,
    /// An attribute macro took the item: the call is that macro's input, inert.
    Taken,
    /// The item's keep call, and nothing took the item: the item is kept.
    Kept,
    /// Under a group's guess, a call before it of the same group is not decided: no answer
    /// that could expand ([`Cells::item_fate`]).
    Undecided,
}

/// The [`CallRole::AfterDerive`] and [`CallRole::AfterDeriveBeforeDerive`] calls of one item of
/// one fragment, in text order, the latter also listed alone, and its [`CallRole::Keep`] call.
struct AfterDeriveCalls<'a> {
    takers: GuardedVec<'a, ItemId>,
    before_derive: GuardedVec<'a, ItemId>,
    keep: Option<ItemId>,
}

fn same_sub(def: Def, shape: CallShape) -> bool {
    let DefKind::Macro(s) = def.kind else { return false };
    match shape {
        CallShape::FnLike => s.accepts(CallShape::FnLike),
        CallShape::Attr | CallShape::Derive => s.accepts(CallShape::Attr) || s.accepts(CallShape::Derive),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Node {
    Cell(CellId),
    Item(ItemId),
}

/// A module's textual sequence as its group's record holds it (a module outside a one-group
/// solve's members): what a `macro_rules!` walk out of a member, or into a `#[macro_use]`
/// child, reads in place of its text.
pub(crate) struct RecTextual<'a, N> {
    /// Its `macro_rules!` in text order, its `#[macro_use]` children's flattened in at their
    /// lines (`ModuleScope`'s `textual`).
    pub(crate) defs: GuardedVec<'a, blaze_surface::TextualDef<N>>,
    /// Where each child enters `defs`, sorted by child key (`ModuleScope`'s `marks`).
    pub(crate) marks: GuardedVec<'a, blaze_surface::TextualMark>,
    /// Its textual cell's digest in the record's `defines` (groups.rs `textual_cell`).
    pub(crate) digest: blaze_id::ContentId,
    /// Its children with `#[macro_use]`, by key (its `ModuleDecls`: the module tree,
    /// read by every group). `None`: a child its marks name is not in its `mod` lines (an
    /// expansion wrote it), so which children a walk enters is not known here.
    pub(crate) macro_use: Option<GuardedVec<'a, ItemKey>>,
}

impl<N> RecTextual<'_, N> {
    fn before(&self, child: ItemKey) -> Option<usize> {
        let Ok(i) = self.marks.binary_search_by_key(&child, |m| m.child) else { return None };
        Some(idx(self.marks.get(i)?.len))
    }
}

struct Module<'a, N> {
    key: ItemKey,
    origin: ModuleOrigin,
    /// Its name in its parent (none at the root or for an anonymous block).
    name: Option<N>,
    parent: Option<ModId>,
    /// Inherited while the module chain is built, before any import reads an outer scope.
    no_implicit_prelude: bool,
    /// Root depth is one. Equal-length jumps coalesce as children are added.
    depth: usize,
    /// Macro depth at the module's declaration. Fragment depths stay local to
    /// the module for textual ordering and macro exports.
    expansion_depth: u32,
    jump: Option<ModId>,
    normal: ModId,
    explicit: ABTreeMap<'a, (Namespace, N), Entry>,
    /// The named imports binding each name, by index.
    named: ABTreeMap<'a, N, GuardedVec<'a, ItemId>>,
    globs_pending: u32,
    /// Its glob imports, by index.
    glob_items: GuardedVec<'a, ItemId>,
    /// Resolved glob edges by use index: the source and the glob's visibility.
    edges: ABTreeMap<'a, u32, (ModId, Visibility)>,
    /// Its `Globs` cells, in creation order.
    glob_cells: GuardedVec<'a, CellId>,
    /// Its macro calls (its text's and its expansions'), by item id.
    calls: GuardedVec<'a, ItemId>,
    /// All earlier calls have grown permanently. New calls only append.
    first_ungrown: usize,
    /// Its calls whose expansion is not in yet: its growth.
    growth: u32,
    /// Its own text.
    text: FragId,
    /// Where its `mod` line is: a fragment of its parent and a position there.
    mod_line: Option<(FragId, u32)>,
    /// A block's module (no `mod` line): where its body is written, as the lowering files it
    /// (the fragment's owner, the last ordered entry's position before the body). Found, and
    /// kept in `mod_line`, when the textual scope first goes out of it ([`Cells::line_of`]).
    block_at: Option<(ItemKey, u32)>,
    /// Its imports read so far: the next one's index.
    uses: u32,
    /// A module of a dependency: each of its cells is decided when made, from the dependency's
    /// record ([`DepNames`]); it has no text, items or growth here.
    foreign: bool,
    /// A source of names that is an enum ([`Cells::enum_at`]): a glob edge of one is written
    /// with the enum's own definition kind (O(1) flag in place of an `ABTreeSet<ModId>`).
    is_enum: bool,
    /// A module a `mod` line names whose text the facts do not hold (its file was not read, or
    /// an attribute macro on the `mod` item was not expanded): the name is bound in its parent
    /// (Reference `items.mod`), and every name inside it is unknown (`Value::Outside`), never
    /// "not there". Listed in [`Cells::unread`].
    unread: bool,
    /// Where its names come from: its text, or (a one-group solve's module outside the group)
    /// its group's record.
    answered: Answered,
    /// Its `mod` lines as its declarations hold them: each child, and whether the line is
    /// `#[macro_use]` (the module tree; what a `macro_rules!` walk out of a child enters).
    /// `None` when the facts hold no declarations of it.
    lines: Option<GuardedVec<'a, (ItemKey, bool)>>,
}

impl<N> Module<'_, N> {
    /// Calls can grow out of order, so this suffix may still contain grown calls.
    fn growth_candidates(&self) -> &[ItemId] {
        &self.calls[self.first_ungrown..]
    }
}

/// Where a module of the crate is answered from (edit.rs, the one-group solve).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Answered {
    /// Its text, read here.
    Text,
    /// Outside a one-group solve's members, not read yet: filled from its group's record when
    /// first read ([`Cells::fill_pending`]), then `Record` or `NoRecord`. A module no member
    /// reads costs nothing.
    Pending,
    /// Its group's record: its own bindings and glob edges were filled from its scope there
    /// (no items, no growth); the digest of its globs cell, as that record defines it.
    Record(blaze_id::ContentId),
    /// Outside the group and in no record (a module just added): a read of it is refused
    /// ([`edit::MemberRefusal::NoRecord`]).
    NoRecord,
}

/// Where a walk of a recorded textual sequence ([`Cells::textual_recorded`]) stops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Cut {
    /// The whole sequence (a `#[macro_use]` child walked into).
    Whole,
    /// Before this child's `mod` line (its mark).
    Child(ItemKey),
}

/// A module outside a one-group solve's members as its group's record holds it ([`Outside`]).
pub(crate) struct Filled<'f, N> {
    pub(crate) bindings: GuardedVec<'f, blaze_surface::ScopeEntry<N>>,
    pub(crate) globs: GuardedVec<'f, blaze_surface::GlobEdge>,
    /// Its scope holds `#[macro_export]` macros an expansion wrote.
    pub(crate) macro_exports: bool,
    /// Its textual cell's digest, when its record defines one; then its sequence and marks.
    pub(crate) textual: Option<blaze_id::ContentId>,
    pub(crate) defs: GuardedVec<'f, blaze_surface::TextualDef<N>>,
    pub(crate) marks: GuardedVec<'f, blaze_surface::TextualMark>,
}

/// The records a one-group solve answers its modules outside the members from (switch.rs),
/// read when a member first reads such a module ([`Answered::Pending`]).
pub(crate) trait Outside<N> {
    /// `key`'s scope from its group's record into `into`, and the digest of its globs cell
    /// there; `None` when no record holds it.
    fn fill(&self, key: ItemKey, into: &mut Filled<'_, N>) -> Result<Option<blaze_id::ContentId>, edit::MemberRefusal>;

    /// The chain of `key`, a module of this crate the outside holds (itself first, the root
    /// last): how a module that no text read here names, and that no record filled yet
    /// declares, is reached ([`Cells::reach_outside`]: each ancestor filled from the root
    /// down, whose record declares the next). `None` (the default, a one-group solve's group
    /// records): such a module is reached only through its parent's record, as before.
    fn chain(&self, key: ItemKey) -> Option<&[ItemKey]> {
        let _ = key;
        None
    }
}

struct Cell<'a, N> {
    module: ModId,
    ns: Namespace,
    name: N,
    layer: Layer,
    /// Whether this cell is currently queued in [`Cells::cell_queue`] (O(1) deduplication).
    queued: bool,
    value: Option<Value>,
    waiters: GuardedVec<'a, Node>,
    waiting_on: Option<Node>,
}

struct Item<'a, N> {
    module: ModId,
    index: u32,
    kind: PathKind,
    segments: GuardedVec<'a, N>,
    glob: bool,
    /// The name a named import binds (`None` for a glob or `as _`).
    binds: Option<N>,
    vis: Visibility,
    outcome: Option<Outcome>,
    waiters: GuardedVec<'a, Node>,
    /// Waiters blocked SOLELY in [`Cells::textual`] on this call: woken immediately upon
    /// `settle_with` when `textual_transparent` is set, or upon `grown` otherwise. Kept separate
    /// from `waiters` so `Globs`/growth/`item_fate`/`derive_helper`/`line_of` waiters still wait
    /// for `grown`.
    textual_waiters: GuardedVec<'a, Node>,
    /// The undecided nodes the last evaluation stopped on.
    waits: GuardedVec<'a, Node>,
    evaluations: u64,
    /// A macro call: where it is written. `None` for an import.
    call: Option<CallAt>,
    /// A call that has added what it writes (its expansion, or nothing once it failed).
    grown: bool,
    /// A settled `Outcome::Called(def)` proven unable to emit `Slot::Rules`, `Slot::Mod(_, true)`,
    /// or non-transparent item-position macro calls: skipped in `Cells::textual` before expansion,
    /// verified at runtime in `Cells::expand_calls`.
    textual_transparent: bool,
    /// Set on any non-builtin-attribute `Slot::Call` emitted inside a `textual_transparent`
    /// expansion fragment: if this call settles to `Outcome::Called(_)`, it MUST also be
    /// `textual_transparent` or `expand_calls` fails with `CellError::TextualEffectViolated`.
    require_textual_transparent: bool,
    /// A call's expansion, once read.
    expansion: Option<FragId>,
    /// The fragment it is written in (its module's text or an expansion).
    at: FragId,
    /// Its place in that fragment's text: what the textual scope before it is cut at.
    pos: u32,
    /// An import whose path goes through an enum: `Outside` in types and values only (a
    /// variant is never a macro).
    of_enum: bool,
    /// `use a::b::{self};`: it binds in the type namespace alone.
    types_only: bool,
    /// Why its outcome is `Outside`, when it is.
    why: Option<Unfollowed>,
    /// The enum declaration's visibility bounds both named and glob imports of variants.
    clamp: Option<Visibility>,
    /// The segment the last evaluation's walk was at: where a failure is reported (the scope
    /// record's `segment` of an `Import` or `Macro` error).
    seg: u32,
    /// A call written at expansion depth [`crate::RECURSION_LIMIT`] or deeper: never resolved
    /// or expanded, a `RecursionLimit` error of its scope (rustc's default `recursion_limit`).
    deep: bool,
    /// Whether this item is a proc-macro harness call ([`CallRole::ProcMacroHarness`]): answered
    /// [`PROC_MACRO_HARNESS`] at once, its path never read (O(1) flag on `Item`).
    harness_call: bool,
    /// The item this call is written on (`MacroCallDecl::item`), if any: a derive's helper scope
    /// is its item's ([`Cells::derive_helper`]) (O(1) field on `Item`).
    call_on: Option<u32>,
}

/// What a module's own view leaves out of its growth (calls not expanded yet).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Skip {
    /// Nothing: the cell's own value waits on every call.
    No,
    /// The asking call, which never waits on itself.
    Call(ItemId),
    /// All of it: R6's inner scope, which growth by expansion alone does not hold.
    Growth,
    /// All of it, and the module's glob imports not resolved yet: the weak view
    /// ([`Cells::weak_view`]), read at a stall under a guess of its own.
    Weak,
}

/// How far [`Cells::make_modules_in`] makes modules from the ones it is given.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Extent {
    /// Their subtrees by their `mod` lines: a crate solve's whole tree.
    Subtrees,
    /// The given modules alone, each with its `mod` lines: a body solve's chain
    /// ([`Cells::load_body`]).
    Listed,
}

/// What holds the lookup of a plain first segment in its module ([`Cells::first_segment`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Hold {
    /// Whatever is undecided there: the answer every order of evaluation gives.
    Undecided,
    /// A pending named import of the name alone: a stalled call's lookup, asked at a quiet point
    /// (the one state every order reaches). A scope only weakly undecided (it binds nothing now;
    /// only an expansion or a glob import not resolved yet could add the name) does not hold it:
    /// the candidate its globs bring now is taken, else the lookup goes on outward, and what was
    /// taken is validated when the run ends (Reference `names.resolution.expansion.speculation`).
    NamedImport,
}

/// What a stalled call's lookup took while a scope was weakly undecided ([`Hold::NamedImport`]):
/// kept only when the call is decided by it.
#[derive(Clone, Copy)]
enum Taken<N> {
    /// R6's watch: a later write of the name into the module by an expansion that does not
    /// enclose the call is the error, of the kind given (the definition taken was an outer
    /// scope's or a glob's).
    Watch(ModId, Namespace, N, Def, AmbiguityKind),
    /// The module's `Globs` cell of the name, read again when the run ends: the definition
    /// taken, and whether the globs brought it (else an outer scope did, and the globs had none).
    Globs(CellId, Def, bool),
    /// An outer-macro selection made while crate-root expansions may still add a
    /// `#[macro_use] extern crate ...`: revalidated against the final `#[macro_use]` prelude.
    MacroUseWatch(N, Def, Option<CallShape>),
    /// The error is known already (a definition an expansion wrote beside another candidate).
    Error(EarlyAmbiguity<N>),
}

/// Where a module's own view of a name came from (R6, R7).
#[derive(Clone, Copy, PartialEq, Eq)]
enum From {
    /// An item, `mod` or named import of the module (an item an expansion wrote is `Wrote`).
    Own,
    /// An item or `mod` the expansion at this fragment wrote.
    Wrote(FragId),
    /// A glob import (at least one non-lexical glob contributed, or the module has no lexical glob).
    Glob,
    /// A block module's globs where no non-lexical glob contributed the name: reached solely via
    /// the synthetic lexical `use super::*;` ([`Cells::lexical_glob`]).
    LexicalGlob,
}

/// The outer scopes a plain first segment reaches (R6, R8), read at load.
struct Outer<'a, N> {
    /// The extern prelude, sorted by name: each name to a dependency's root module (R8: final).
    externs: GuardedVec<'a, (N, ItemKey)>,
    /// The names macro-written root `extern crate` items added (R8), asked after `externs`: a
    /// dependency's name is never replaced.
    added: ABTreeMap<'a, N, ItemKey>,
    /// The standard prelude's module when it is one of this crate's (core's `#[prelude_import]`).
    local: Option<ModId>,
    /// A standard prelude of another crate: its own items and modules by name.
    foreign: ABTreeMap<'a, (Namespace, N), Def>,
    /// That prelude also imports: a name its own items miss is not known here.
    foreign_open: bool,
    /// The `#[macro_use]` prelude of other crates' exported macros is not empty: a macro name
    /// that misses before it is not known here.
    macro_use: bool,
    /// Whether any macro-expanded root `#[macro_use] extern crate` mutated `Cells::macro_use`.
    macro_use_changed: bool,
}

/// One entry in `Cells::macro_use`: the dependency root module, optional selective allowlist,
/// and canonical expanded source-order key.
struct MacroUseSlot<'a, N> {
    root: ItemKey,
    only: Option<GuardedVec<'a, N>>,
    /// Canonical source-order path `[root_pos, ..., item_pos]` for root-text and macro-expanded
    /// `#[macro_use] extern crate` entries; `None` for injected `std`/`core` or pre-loaded
    /// `CrateRoot` entries when root text is not read.
    order: Option<GuardedVec<'a, u32>>,
    base_idx: usize,
}

impl<N: PartialEq + AsRef<str>> MacroUseSlot<'_, N> {
    fn allows(&self, name: N) -> bool {
        match &self.only {
            None => true,
            Some(names) => names.iter().any(|n| blaze_unicode::eq_canonical(n.as_ref(), name.as_ref())),
        }
    }

    fn cmp_order(&self, other: &Self) -> core::cmp::Ordering {
        match (&self.order, &other.order) {
            (None, None) => self.base_idx.cmp(&other.base_idx),
            (None, Some(_)) => core::cmp::Ordering::Less,
            (Some(_), None) => core::cmp::Ordering::Greater,
            (Some(a), Some(b)) => a[..].cmp(&b[..]).then_with(|| self.base_idx.cmp(&other.base_idx)),
        }
    }
}

pub(crate) struct Cells<'a, N> {
    alloc: Alloc<'a>,
    krate: CrateItemKey,
    root: ModId,
    modules: GuardedVec<'a, Module<'a, N>>,
    /// Lookup-only module index by key (O(1) hash lookup; sorted on demand only by `tables()`).
    by_key: blaze_hash::HashMap<ItemKey, ModId, Alloc<'a>>,
    /// Local declarations indexed independently of the aliases that lead to them.
    enum_vis: blaze_hash::HashMap<ItemKey, Visibility, Alloc<'a>>,
    cells: GuardedVec<'a, Cell<'a, N>>,
    /// Lookup only, never iterated: a hash map keeps the order-free outcome.
    cell_ids: blaze_hash::HashMap<(ModId, u8, N), CellId, Alloc<'a>>,
    items: GuardedVec<'a, Item<'a, N>>,
    frags: GuardedVec<'a, Frag<'a, N>>,
    /// Reusable traversal stack for [`Cells::textual`], avoiding per-call bump allocations.
    textual_stack: GuardedVec<'a, (FragId, usize)>,
    /// Set to `Some(j)` when [`Cells::textual`] returns `Step::Wait(Node::Item(j))` on an
    /// unexpanded `Slot::Call(j)` during a real (`guess.is_none()`) evaluation, so [`Cells::eval`]
    /// registers the waiter in `items[j].textual_waiters` instead of `items[j].waiters`.
    textual_wait: Option<ItemId>,
    /// Reusable working buffers for `globs_value`, `quiet_point`, `fixpoint`, `stall_with_calls`
    /// and `weak_guess` so repeated quiet points and glob evaluations do not leak bump memory
    /// (rule 11).
    scratch: SolverScratch<'a, N>,
    /// Monotonic epoch stamped on `Guess` instances for transient `Frag::guess_prev_live` skips.
    guess_epoch: u32,
    /// O(1) deduplicated FIFO queue of ready cells (deduplicated via `Cell::queued`).
    cell_queue: GuardedVec<'a, CellId>,
    cell_queue_head: usize,
    item_queue: ABTreeSet<'a, ItemId>,
    /// Ready macro calls (`items[i].call.is_some()`), kept separate from `item_queue` (imports)
    /// so `turn` can batch all simultaneously-ready macro calls into one parallel wave without
    /// evaluating `use` imports ahead of pending macro expansions.
    call_queue: ABTreeSet<'a, ItemId>,
    /// Calls resolved and not expanded yet.
    expand_queue: ABTreeSet<'a, ItemId>,
    /// Inputs a group's fixed point met outside the group (a node reads the second): edges the
    /// quiet point adds to the wait graph, indexed by reader in O(1) (never iterated).
    extra: blaze_hash::HashMap<Node, GuardedVec<'a, Node>, Alloc<'a>>,
    outer: Outer<'a, N>,
    /// The crate's tool namespaces (`rustfmt`, `clippy`, `blaze`, the root's `register_tool`s),
    /// from its root record: an attribute whose path starts with one is inert.
    tools: GuardedVec<'a, N>,
    /// The toolchain's built-in attribute names (`inline`, `test`, ...), from the root record:
    /// the built-in attribute scope of a one-segment attribute call ([`Outcome::Inert`]).
    builtin_attrs: GuardedVec<'a, N>,
    /// The root's `#![blaze::arbitrary_ints]`: `u24`, `i80` are builtin types in this crate's
    /// language prelude (docs/plan/design/arbitrary-ints.md, "The opt-in").
        arbitrary_ints: bool,
    /// The crate's effective macro expansion recursion limit (`#![recursion_limit = "N"]`).
    recursion_limit: u32,
    /// The derive calls on each item of each fragment, in text order (lookup-only, O(1)).
    derives_on: blaze_hash::HashMap<(FragId, u32), GuardedVec<'a, ItemId>, Alloc<'a>>,
    /// The calls written after a derive on each item of each fragment ([`CallRole`]): what
    /// [`Cells::item_fate`] reads (lookup-only, O(1)).
    after_derive_on: blaze_hash::HashMap<(FragId, u32), AfterDeriveCalls<'a>, Alloc<'a>>,
    /// The last place of a one-segment attribute call on each item of each fragment: a derive
    /// before it has its helpers read when it expands ([`Cells::expand_call`]) (lookup-only, O(1)).
    attr_after: blaze_hash::HashMap<(FragId, u32), u32, Alloc<'a>>,
    /// Each derive's helper attributes, sorted, by the derive's key.
    helpers: ABTreeMap<'a, ItemKey, GuardedVec<'a, N>>,
    /// R6's watches: a use whose plain first segment took an outer binding while its module could
    /// still grow, by module and name (lookup-only, O(1)).
    /// Each with the definition taken and the ambiguity a later write makes of it.
    watches: blaze_hash::HashMap<(ModId, Namespace, N), GuardedVec<'a, (ItemId, Def, AmbiguityKind)>, Alloc<'a>>,
    /// Names an expansion wrote into a module as items or `mod`s: the fragment that wrote each
    /// (lookup-only, O(1)).
    written: blaze_hash::HashMap<(ModId, Namespace, N), FragId, Alloc<'a>>,
    /// The uses and calls an R6 error is reported for, each with its error (the least, when
    /// one item meets two: `EarlyAmbiguity`'s order), written by `scope` at the item.
    pub(crate) r6: ABTreeMap<'a, ItemId, EarlyAmbiguity<N>>,
    /// GlobVsExpanded's candidates: a use whose plain first segment took a name an expansion
    /// wrote into its module, by the use and namespace: the name, the expanded definition and
    /// the module's `Globs` cell of the name, read when the run ends ([`Cells::validate_expanded`]).
    expanded_uses: ABTreeMap<'a, (ItemId, Namespace), (N, Def, CellId)>,
    /// GlobVsExpanded's errors, by the use and namespace: the name, the expanded definition and
    /// the different one the module's globs bring.
    pub(crate) glob_vs_expanded: ABTreeMap<'a, (ItemId, Namespace), (N, Def, Def)>,
    pub(crate) stats: CellStats,
    pub(crate) plant: CellPlant,
    /// Items are evaluated from the last id first (and so their calls expanded in that order):
    /// a second schedule the tests run, so that what the core writes is shown not to depend on
    /// the order its work happened to finish in (rule 25). Production runs forward.
    pub(crate) backward: bool,
    /// The dependencies' decided names; `None`: every path into another crate is unknown.
    deps: Option<&'a dyn DepNames<N>>,
    /// This crate's enums' variants; `None`: every path through one of them is unknown.
    pub(crate) enums: Option<&'a dyn EnumNames<N>>,
    /// The crate's edition: what `::name` starts from.
    edition: Edition,
    /// The `#[macro_use]` prelude's crates in canonical expanded source order.
    macro_use: GuardedVec<'a, MacroUseSlot<'a, N>>,
    /// Every dependency by name, sorted (the root record's): what an `extern crate` names.
    dep_roots: GuardedVec<'a, (N, ItemKey)>,
    /// Dependency crate prefixes (`[u8; 8]`) explicitly referenced via `extern crate` declarations
    /// (including `extern crate dep as _;`, `#[macro_use] extern crate dep;`, and macro-expanded
    /// `extern crate` items).
    pub(crate) used_externs: GuardedVec<'a, [u8; 8]>,
    /// The `extern crate` items naming no dependency: the module and the name written.
    pub(crate) bad_extern: GuardedVec<'a, (ItemKey, N)>,
    /// Visibilities naming no ancestor wherever names resolve: each its item's error (vis.rs).
    bad_vis: GuardedVec<'a, vis::BadVisAt<'a, N>>,
    /// R8's errors: a macro-written root `extern crate .. as n;` whose `n` a dependency holds,
    /// each with the fragment (an expansion at the root) it is written in.
    pub(crate) r8: GuardedVec<'a, (FragId, EarlyAmbiguity<N>)>,
    /// The modules a `mod` line names whose text the facts do not hold, in the order met.
    pub(crate) unread: GuardedVec<'a, ItemKey>,
    /// R6's watches for the extern prelude: a use whose first segment took a later outer scope's
    /// binding while the root's calls could still add an extern-prelude name, by name.
    extern_watches: ABTreeMap<'a, N, GuardedVec<'a, (ItemId, Def)>>,
    /// Speculative outer-macro selections made while crate-root calls could still add a
    /// `#[macro_use] extern crate ...`: revalidated once expansion settles ([`Cells::validate_macro_use`]).
    macro_use_watches: GuardedVec<'a, (ItemId, N, Def, Option<CallShape>)>,
    /// Every macro call by its key: a block's body written by an expansion is found by it
    /// (lookup-only, O(1)).
    call_ids: blaze_hash::HashMap<ItemKey, ItemId, Alloc<'a>>,
    /// What stalled calls took while their module's globs were weakly undecided
    /// ([`Hold::NamedImport`]): the call, its module's `Globs` cell of the name, the definition
    /// taken and whether the globs brought it; validated when the run ends.
    speculated: GuardedVec<'a, (ItemId, CellId, Def, bool)>,
    /// What the stalled call being asked has taken so far ([`Taken`]).
    taken: GuardedVec<'a, Taken<N>>,
    /// A weak view whose fixed point did not settle: the stall's error.
    weak_error: Option<CellError>,
    /// The modules of the crate's walked tree are `0..walked`: those an expansion or a block
    /// made come after (their `#[macro_export]` macros are published to the root by the
    /// record writer, not read from the root record).
    walked: ModId,
    /// D116's read log (decide.rs): while a decision runs, every cell it reads, in order.
    decide_log: Option<GuardedVec<'a, CellId>>,
    /// The groups' textual log (groups.rs): while armed, every fragment a textual walk reads.
    textual_log: Option<GuardedVec<'a, FragId>>,
    /// The groups' textual log of the modules outside a one-group solve's members whose
    /// textual sequence a walk read from their records ([`Cells::textual_recorded`]).
    textual_rec_log: Option<GuardedVec<'a, ModId>>,
    /// Each module outside a one-group solve's members, filled from its record: its textual
    /// sequence there ([`Cells::fill_pending`]).
    recorded_textual: ABTreeMap<'a, ModId, RecTextual<'a, N>>,
    /// A one-group solve's records of the modules outside its members ([`Answered::Pending`]).
    outside: Option<&'a dyn Outside<N>>,
    /// A one-group solve met what it cannot answer from the members' texts and the records
    /// (the first met): the solve is refused with it, and edit.rs sorts it into a construct
    /// not solved incrementally yet or a failure ([`edit::MemberRefusal::not_incremental`]).
    pub(crate) member_refusal: Option<edit::MemberRefusal>,
    /// A body solve's (body.rs) outermost block modules, each with the length of its body's
    /// module's textual sequence at the body's place: a `macro_rules!` walk out of the block
    /// reads that module's finished sequence cut there ([`Cells::textual`]). Empty otherwise
    /// (lookup-only, O(1)).
    body_cuts: blaze_hash::HashMap<ItemKey, u32, Alloc<'a>>,
}

/// A read of a cell by an item: decided, or the item now waits on it.
enum Read {
    Ready(Value),
    Wait(CellId),
}

#[derive(Clone, Copy)]
enum Step<T> {
    Done(T),
    Wait(Node),
}

/// The current values of a group's members while its least fixed point is computed: `None` is
/// the bottom (a cell not found, an import that brings nothing yet).
/// A member's new guess.
enum GuessStep {
    Cell(Option<Value>),
    Item(Option<Outcome>),
}

/// Sparse-touched dense table keyed by `CellId` or `ItemId`: O(1) array lookup,
/// O(|inserted|) `clear()`, and zero bump growth after warmup across thousands of small sinks.
struct DenseMap<'a, K: Copy, V: Copy> {
    slots: GuardedVec<'a, Option<V>>,
    touched: GuardedVec<'a, K>,
}

impl<'a, K: Copy + TryInto<usize>, V: Copy> DenseMap<'a, K, V> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        DenseMap {
            slots: GuardedVec::new_in(alloc),
            touched: GuardedVec::new_in(alloc),
        }
    }

    #[inline]
    fn get(&self, key: &K) -> Option<&V> {
        let Ok(i) = (*key).try_into() else { return None };
        self.slots.get(i).and_then(Option::as_ref)
    }

    #[inline]
    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) -> Option<V> {
        let Ok(i) = key.try_into() else { return None };
        if i >= self.slots.len() {
            self.slots.resize(i + 1, None);
        }
        let slot = self.slots.get_mut(i)?;
        let prev = slot.replace(value);
        if prev.is_none() {
            self.touched.push(key);
        }
        prev
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.touched.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        for &key in self.touched.iter() {
            if let Ok(i) = key.try_into() {
                if let Some(slot) = self.slots.get_mut(i) {
                    *slot = None;
                }
            }
        }
        self.touched.clear();
    }
}

struct Guess<'a> {
    cells: DenseMap<'a, CellId, Option<Value>>,
    items: DenseMap<'a, ItemId, Option<Outcome>>,
    /// Non-zero monotonic epoch assigned when this guess is active for `Frag::guess_prev_live`.
    epoch: u32,
}

impl<'a> Guess<'a> {
    fn new_in(alloc: Alloc<'a>) -> Guess<'a> {
        Guess {
            cells: DenseMap::new_in(alloc),
            items: DenseMap::new_in(alloc),
            epoch: 0,
        }
    }

    fn clear(&mut self) {
        self.cells.clear();
        self.items.clear();
        self.epoch = 0;
    }
}

/// A vertex in the on-demand quiet-point Tarjan walk: an undecided cell/item, or a module's
/// growth hub standing for all un-grown undecided calls of that module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QuietVertex {
    Node(Node),
    Hub(ModId),
}

/// Active frame on the iterative on-demand Tarjan walk in [`Cells::run_quiet_point`].
#[derive(Clone, Copy, Debug)]
struct QuietFrame {
    vid: usize,
    stack_pos: usize,
    edge_cursor: usize,
    edge_end: usize,
}

/// Reusable scratch buffers for [`Cells::quiet_point`]: generation-stamped arrays for O(1)
/// quiet-point setup and on-demand dynamic Tarjan SCC discovery with incremental Round-1 closure.
struct QuietScratch<'a> {
    /// Persistent cursors over `cells` and `items` so finding the next undecided vertex is O(1)
    /// amortized (decided nodes never become undecided during `run`; `decide::unsolve` resets).
    scan_cell: usize,
    scan_item: usize,
    /// Generation stamp for `visited_gen`, `on_stack_gen`, and `passed_r1_gen` (avoids O(V) clear).
    epoch: u32,
    visited_gen: GuardedVec<'a, u32>,
    on_stack_gen: GuardedVec<'a, u32>,
    passed_r1_gen: GuardedVec<'a, u32>,
    index: GuardedVec<'a, usize>,
    low: GuardedVec<'a, usize>,
    stack: GuardedVec<'a, QuietVertex>,
    frames: GuardedVec<'a, QuietFrame>,
    adj: GuardedVec<'a, QuietVertex>,
    buf: GuardedVec<'a, Node>,
    srcs: GuardedVec<'a, ModId>,
    discovered: GuardedVec<'a, Node>,
    sink_members: GuardedVec<'a, Node>,
    /// Incremental bottom (`None`) guess for Phase-A closure checks on the active stack suffix
    /// `stack[guess_start..guess_end]`.
    base_guess: Guess<'a>,
    guess_start: Option<usize>,
    guess_end: usize,
}

impl<'a> QuietScratch<'a> {
    fn new_in(alloc: Alloc<'a>) -> QuietScratch<'a> {
        QuietScratch {
            scan_cell: 0,
            scan_item: 0,
            epoch: 0,
            visited_gen: GuardedVec::new_in(alloc),
            on_stack_gen: GuardedVec::new_in(alloc),
            passed_r1_gen: GuardedVec::new_in(alloc),
            index: GuardedVec::new_in(alloc),
            low: GuardedVec::new_in(alloc),
            stack: GuardedVec::new_in(alloc),
            frames: GuardedVec::new_in(alloc),
            adj: GuardedVec::new_in(alloc),
            buf: GuardedVec::new_in(alloc),
            srcs: GuardedVec::new_in(alloc),
            discovered: GuardedVec::new_in(alloc),
            sink_members: GuardedVec::new_in(alloc),
            base_guess: Guess::new_in(alloc),
            guess_start: None,
            guess_end: 0,
        }
    }

    pub(super) fn reset_cursors(&mut self) {
        self.scan_cell = 0;
        self.scan_item = 0;
    }

    fn next_epoch(&mut self, verts: usize) -> u32 {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.visited_gen.fill(0);
            self.on_stack_gen.fill(0);
            self.passed_r1_gen.fill(0);
            self.epoch = 1;
        }
        if self.visited_gen.len() < verts {
            self.visited_gen.resize(verts, 0);
            self.on_stack_gen.resize(verts, 0);
            self.passed_r1_gen.resize(verts, 0);
            self.index.resize(verts, 0);
            self.low.resize(verts, 0);
        }
        self.epoch
    }
}

/// Reusable scratch buffers for [`Cells::stall_with_calls`].
struct StallScratch<'a, N> {
    calls: Guess<'a>,
    picked: GuardedVec<'a, (ItemId, Outcome)>,
    kept: GuardedVec<'a, (ItemId, Taken<N>)>,
    spared: GuardedVec<'a, ItemId>,
    spared_set: DenseMap<'a, ItemId, ()>,
    blocking: GuardedVec<'a, ItemId>,
}

impl<'a, N> StallScratch<'a, N> {
    fn new_in(alloc: Alloc<'a>) -> StallScratch<'a, N> {
        StallScratch {
            calls: Guess::new_in(alloc),
            picked: GuardedVec::new_in(alloc),
            kept: GuardedVec::new_in(alloc),
            spared: GuardedVec::new_in(alloc),
            spared_set: DenseMap::new_in(alloc),
            blocking: GuardedVec::new_in(alloc),
        }
    }
}

/// Reusable scratch buffers for [`Cells::weak_guess`].
struct WeakScratch<'a> {
    view: Guess<'a>,
    todo: GuardedVec<'a, CellId>,
    srcs: GuardedVec<'a, ModId>,
    members: GuardedVec<'a, CellId>,
}

impl<'a> WeakScratch<'a> {
    fn new_in(alloc: Alloc<'a>) -> WeakScratch<'a> {
        WeakScratch {
            view: Guess::new_in(alloc),
            todo: GuardedVec::new_in(alloc),
            srcs: GuardedVec::new_in(alloc),
            members: GuardedVec::new_in(alloc),
        }
    }
}

/// Per-stall memoization of [`Cells::weak_view`] and [`Cells::weak_globs`]: while
/// [`Cells::stall_with_calls_in`] evaluates stalled calls, no cell value, glob edge, or item
/// outcome changes, so repeated calls for the same `(module, ns, name)` share one weak fixed point.
struct WeakCache<'a, N> {
    active: bool,
    views: ABTreeMap<'a, (ModId, Namespace, N), Step<(Value, From)>>,
    globs: ABTreeMap<'a, (ModId, Namespace, N), Step<Value>>,
}

impl<'a, N: crate::Name> WeakCache<'a, N> {
    fn new_in(alloc: Alloc<'a>) -> WeakCache<'a, N> {
        WeakCache {
            active: false,
            views: ABTreeMap::new_in(alloc),
            globs: ABTreeMap::new_in(alloc),
        }
    }

    fn begin(&mut self) {
        self.views.clear();
        self.globs.clear();
        self.active = true;
    }

    fn end(&mut self) {
        self.active = false;
        self.views.clear();
        self.globs.clear();
    }
}

/// Reusable per-solver scratch buffers kept across evaluations and quiet points.
struct SolverScratch<'a, N> {
    edges: GuardedVec<'a, (ModId, Visibility, bool)>,
    quiet: QuietScratch<'a>,
    fixpoint: Guess<'a>,
    stall: StallScratch<'a, N>,
    weak: WeakScratch<'a>,
    weak_cache: WeakCache<'a, N>,
}

impl<'a, N: crate::Name> SolverScratch<'a, N> {
    fn new() -> SolverScratch<'a, N> using alloc: Alloc<'a> {
        SolverScratch {
            edges: GuardedVec::new_in(alloc),
            quiet: QuietScratch::new_in(alloc),
            fixpoint: Guess::new_in(alloc),
            stall: StallScratch::new_in(alloc),
            weak: WeakScratch::new_in(alloc),
            weak_cache: WeakCache::new_in(alloc),
        }
    }
}

impl<'a, N: crate::Name> Cells<'a, N> {
    /// Reads the crate's module tree under `root` from `facts`: modules, explicit entries and
    /// imports. Modules are numbered in key order, so nothing depends on the order they are met.
    pub(crate) fn load<F: ScopeFacts<Name = N>>(facts: &F, root: ItemKey, alloc: Alloc<'a>) -> Result<Cells<'a, N>, CellError> {
        Cells::load_with(facts, root, None, alloc)
    }

    /// [`Cells::load`] with the dependencies' decided names: a path into one of their modules
    /// reads it (R8's extern prelude, `$crate`, `::name`, the `#[macro_use]` prelude, globs).
    pub(crate) fn load_with<F: ScopeFacts<Name = N>>(
        facts: &F,
        root: ItemKey,
        deps: Option<&'a dyn DepNames<N>>,
        alloc: Alloc<'a>,
    ) -> Result<Cells<'a, N>, CellError> {
        Cells::load_planted(facts, root, deps, CellPlant::None, alloc)
    }

    /// [`Cells::load_with`] with a planted bug the load itself reads (a control of the tests).
    pub(crate) fn load_planted<F: ScopeFacts<Name = N>>(
        facts: &F,
        root: ItemKey,
        deps: Option<&'a dyn DepNames<N>>,
        plant: CellPlant,
        alloc: Alloc<'a>,
    ) -> Result<Cells<'a, N>, CellError> {
        Cells::load_reading(facts, root, deps, plant, &|_| true, alloc)
    }

    fn module_count(&self, root: ItemKey) -> Result<ModId, CellError> {
        ModId::try_from(self.modules.len()).map_err(|_| CellError::Facts {
            module: root,
            error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method: "module count limit", item: root }),
        })
    }

    /// [`Cells::load_with`] reading the text of the modules `read` holds alone (a one-group
    /// solve's members, edit.rs): every other module of the tree is made with its parent and
    /// chain and no text, for the caller to fill from its record. The root's outer scopes (the
    /// extern and `#[macro_use]` preludes, the edition, the standard prelude) are read always.
    pub(crate) fn load_reading<F: ScopeFacts<Name = N>>(
        facts: &F,
        root: ItemKey,
        deps: Option<&'a dyn DepNames<N>>,
        plant: CellPlant,
        read: &dyn Fn(ItemKey) -> bool,
        alloc: Alloc<'a>,
    ) -> Result<Cells<'a, N>, CellError> {
        let mut cells = with alloc = alloc { Cells::empty(facts, root, deps, plant) }?;
        let made = cells.make_modules(facts, &[root])?;
        cells.walked = cells.module_count(root)?;
        cells.root = *cells.by_key.get(&root).ok_or(CellError::Facts {
            module: root, error: SurfaceError::NoRecord { fact: "ModuleDecls", item: root },
        })?;
        for &m in made.iter() {
            if read(cells.modules[idx(m)].key) {
                cells.read_text(facts, m)?;
            } else if m == cells.root {
                cells.read_outer(facts, m)?;
            }
        }
        Ok(cells)
    }

    /// A body solve's load (cells/body.rs `solve_body_in`): the crate's root, the chain of
    /// modules `prelude` names (the crate's own standard prelude and its ancestors, empty when
    /// the prelude is a dependency's: [`Cells::read_outer`] reads a prelude of this crate as one
    /// of its modules), the root's outer scopes, and the modules `chain` names (the body's
    /// module's ancestors from the root, `BodyTree::chain`), each with its `mod` lines and no
    /// text, and the `#[macro_use]`
    /// children of each module of `chain`, to the end of that closure (a `macro_rules!` walk
    /// out of the body enters them, [`Cells::textual_recorded`]). No subtree is walked: every
    /// other module of the crate is made when a lookup first reaches it
    /// ([`Cells::reach_outside`] through the finished scopes' chains, or
    /// [`Cells::fill_pending`] as a child its parent's scope declares), so a body's load is its
    /// chain and what it reads, never its crate's whole tree (rule 77: the tree is the crate's
    /// records, made once by the crate's solve).
    pub(crate) fn load_body<F: ScopeFacts<Name = N>>(
        facts: &F,
        root: ItemKey,
        chain: &[ItemKey],
        prelude: &[ItemKey],
        deps: Option<&'a dyn DepNames<N>>,
        alloc: Alloc<'a>,
    ) -> Result<Cells<'a, N>, CellError> {
        let mut cells = with alloc = alloc { Cells::empty(facts, root, deps, CellPlant::None) }?;
        cells.make_modules_in(facts, &[root], Extent::Listed)?;
        let r = *cells.by_key.get(&root).ok_or(CellError::Facts {
            module: root, error: SurfaceError::NoRecord { fact: "ModuleDecls", item: root },
        })?;
        cells.root = r;
        cells.make_modules_in(facts, prelude, Extent::Listed)?;
        cells.read_outer(facts, r)?;
        let mut made = cells.make_modules_in(facts, chain, Extent::Listed)?;
        made.push(r);
        // The `#[macro_use]` closure from the chain (the root's own children included): each
        // round makes the children not made yet of the last round's modules; a module is made
        // once, so it ends within the crate's tree.
        while !made.is_empty() {
            let mut kids: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
            for &m in made.iter() {
                let lines = cells.modules[idx(m)].lines.iter().flatten();
                kids.extend(lines.filter(|l| l.1 && !cells.by_key.contains_key(&l.0)).map(|l| l.0));
            }
            made = cells.make_modules_in(facts, &kids, Extent::Listed)?;
        }
        cells.walked = cells.module_count(root)?;
        Ok(cells)
    }

    /// The cells of the crate under `root` with no module made yet: the crate's dependencies by
    /// name, its tools and built-in attributes read from its root record.
    fn empty<F: ScopeFacts<Name = N>>(
        facts: &F,
        root: ItemKey,
        deps: Option<&'a dyn DepNames<N>>,
        plant: CellPlant,
    ) -> Result<Cells<'a, N>, CellError> using alloc: Alloc<'a> {
        let info = facts.module(root).map_err(|error| CellError::Facts { module: root, error })?;
        let mut cells = Cells {
            alloc,
            krate: info.krate,
            root: 0,
            modules: GuardedVec::new_in(alloc),
            by_key: blaze_hash::HashMap::new_in(alloc),
            enum_vis: blaze_hash::HashMap::new_in(alloc),
            cells: GuardedVec::new_in(alloc),
            cell_ids: blaze_hash::HashMap::new_in(alloc),
            items: GuardedVec::new_in(alloc),
            frags: GuardedVec::new_in(alloc),
            textual_stack: GuardedVec::new_in(alloc),
            textual_wait: None,
            scratch: SolverScratch::new(),
            guess_epoch: 0,
            cell_queue: GuardedVec::new_in(alloc),
            cell_queue_head: 0,
            item_queue: ABTreeSet::new_in(alloc),
            call_queue: ABTreeSet::new_in(alloc),
            expand_queue: ABTreeSet::new_in(alloc),
            extra: blaze_hash::HashMap::new_in(alloc),
            outer: Outer {
                externs: GuardedVec::new_in(alloc),
                added: ABTreeMap::new_in(alloc),
                local: None,
                foreign: ABTreeMap::new_in(alloc),
                foreign_open: false,
                macro_use: false,
                macro_use_changed: false,
            },
            tools: GuardedVec::new_in(alloc),
            builtin_attrs: GuardedVec::new_in(alloc),
            arbitrary_ints: false,
            recursion_limit: u32::from(crate::RECURSION_LIMIT),
            derives_on: blaze_hash::HashMap::new_in(alloc),
            after_derive_on: blaze_hash::HashMap::new_in(alloc),
            attr_after: blaze_hash::HashMap::new_in(alloc),
            helpers: ABTreeMap::new_in(alloc),
            watches: blaze_hash::HashMap::new_in(alloc),
            written: blaze_hash::HashMap::new_in(alloc),
            r6: ABTreeMap::new_in(alloc),
            expanded_uses: ABTreeMap::new_in(alloc),
            glob_vs_expanded: ABTreeMap::new_in(alloc),
            stats: CellStats::default(),
            plant,
            backward: false,
            deps,
            enums: None,
            edition: Edition::E2021,
            macro_use: GuardedVec::new_in(alloc),
            dep_roots: GuardedVec::new_in(alloc),
            used_externs: GuardedVec::new_in(alloc),
            bad_extern: GuardedVec::new_in(alloc),
            bad_vis: GuardedVec::new_in(alloc),
            r8: GuardedVec::new_in(alloc),
            unread: GuardedVec::new_in(alloc),
            extern_watches: ABTreeMap::new_in(alloc),
            macro_use_watches: GuardedVec::new_in(alloc),
            call_ids: blaze_hash::HashMap::new_in(alloc),
            speculated: GuardedVec::new_in(alloc),
            taken: GuardedVec::new_in(alloc),
            weak_error: None,
            walked: 0,
            decide_log: None,
            textual_log: None,
            textual_rec_log: None,
            recorded_textual: ABTreeMap::new_in(alloc),
            outside: None,
            member_refusal: None,
            body_cuts: blaze_hash::HashMap::new_in(alloc),
        };
        // The dependencies by name before any text is read: an `extern crate` of any module
        // names one.
        facts
            .with_crate_root(info.krate, |r| {
                cells.dep_roots.extend(r.deps.iter().map(|d| (d.name, d.root)));
                cells.tools.extend(r.tools.iter().copied());
                cells.builtin_attrs.extend(r.builtin_attrs.iter().copied());
                cells.arbitrary_ints = r.head.arbitrary_ints;
                cells.recursion_limit = r.head.recursion_limit;
            })
            .map_err(|error| CellError::Facts { module: root, error })?;
        Ok(cells)
    }

    /// Collects the sorted, deduplicated list of foreign crate prefixes (`[u8; 8]`) semantically
    /// referenced by this crate's resolved `extern crate` declarations (including `as _`),
    /// `#[macro_use]` imports, `use` imports (including `as _` and globs), and resolved macro,
    /// attribute, and derive calls.
    pub(crate) fn used_dep_prefixes<'o>(&self, alloc: Alloc<'o>) -> GuardedVec<'o, [u8; 8]> {
        let own = self.krate.prefix();
        let mut out: GuardedVec<'o, [u8; 8]> = GuardedVec::new_in(alloc);
        let mut push = |prefix: [u8; 8]| {
            if prefix != own && prefix != [0u8; 8] {
                out.push(prefix);
            }
        };
        for &prefix in self.used_externs.iter() {
            push(prefix);
        }
        for slot in self.macro_use.iter() {
            push(slot.root.crate_prefix());
        }
        for it in self.items.iter() {
            match it.outcome {
                Some(Outcome::Named(b)) => {
                    for slot in b.iter().flatten() {
                        push(slot.0.key.crate_prefix());
                    }
                }
                Some(Outcome::Glob(key)) => {
                    push(key.crate_prefix());
                }
                Some(Outcome::Called(def)) => {
                    push(def.key.crate_prefix());
                }
                Some(Outcome::Failed(_) | Outcome::Outside | Outcome::Inert) | None => {}
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Makes the modules of the subtrees under `tops` that are not made yet (the `mod` lines of
    /// their texts; those an expansion writes come with it), numbered in key order after the
    /// modules already made, with parents and chains. Their texts are read by the caller.
    fn make_modules<F: ScopeFacts<Name = N>>(&mut self, facts: &F, tops: &[ItemKey]) -> Result<GuardedVec<'a, ModId>, CellError> {
        self.make_modules_in(facts, tops, Extent::Subtrees)
    }

    /// [`Cells::make_modules`] to the extent `extent`: the subtrees under `tops`, or the modules
    /// `tops` alone (each with its `mod` lines, its children not made).
    fn make_modules_in<F: ScopeFacts<Name = N>>(&mut self, facts: &F, tops: &[ItemKey], extent: Extent) -> Result<GuardedVec<'a, ModId>, CellError> {
        let alloc = self.alloc;
        let mut todo: GuardedVec<'a, ItemKey> = GuardedVec::from_slice_in(tops, alloc);
        // Presence marks a visited module. None is unread, distinct from a leaf with no lines.
        let mut lines: ABTreeMap<'a, ItemKey, Option<GuardedVec<'a, (ItemKey, bool)>>> = ABTreeMap::new_in(alloc);
        while let Some(m) = todo.pop() {
            if self.by_key.contains_key(&m) {
                continue;
            }
            let blaze_own::btree::Entry::Vacant(entry) = lines.entry(m) else { continue };
            // The module tree record's lines: no text of it is lowered for them.
            let mut own: GuardedVec<'a, (ItemKey, bool)> = GuardedVec::new_in(alloc);
            if facts.mod_lines(m, &mut own) {
                if extent == Extent::Subtrees {
                    todo.extend(own.iter().map(|l| l.0));
                }
                entry.insert(Some(own));
                continue;
            }
            match facts.with_decls(m, |d| {
                own.reserve(d.mods.len());
                for c in d.mods.iter() {
                    if extent == Extent::Subtrees {
                        todo.push(c.module);
                    }
                    own.push((c.module, c.macro_use));
                }
            }) {
                Ok(()) => {}
                // A `mod` line of a module the facts hold no text of: bound, its inside unknown.
                Err(SurfaceError::NoRecord { .. })
                    if self.plant != CellPlant::UnreadModuleRefuses && !(self.modules.is_empty() && tops.first() == Some(&m)) =>
                {
                    entry.insert(None);
                    self.unread.push(m);
                    continue;
                }
                Err(error) => return Err(CellError::Facts { module: m, error }),
            }
            entry.insert(Some(own));
        }
        let mut made: GuardedVec<'a, ModId> = GuardedVec::with_capacity_in(lines.len(), alloc);
        for (k, own) in lines {
            let unread = own.is_none();
            let id = self.next_module_id(k).ok_or_else(|| CellError::Facts {
                module: k,
                error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method: "module id limit", item: k }),
            })?;
            self.by_key.insert(k, id);
            self.modules.push(Module {
                // An unread module has none: nothing of its text is known.
                lines: own,
                key: k,
                origin: ModuleOrigin::Named,
                name: None,
                parent: None,
                no_implicit_prelude: false,
                depth: if unread { 1 } else { 0 },
                expansion_depth: 0,
                jump: None,
                normal: id,
                explicit: ABTreeMap::new_in(alloc),
                named: ABTreeMap::new_in(alloc),
                globs_pending: 0,
                glob_items: GuardedVec::new_in(alloc),
                edges: ABTreeMap::new_in(alloc),
                glob_cells: GuardedVec::new_in(alloc),
                calls: GuardedVec::new_in(alloc),
                first_ungrown: 0,
                growth: 0,
                text: FragId::MAX,
                mod_line: None,
                block_at: None,
                uses: 0,
                foreign: false,
                is_enum: false,
                unread,
                answered: Answered::Text,
            });
            if !unread {
                made.push(id);
            }
        }
        for &m in made.iter() {
            let key = self.modules[idx(m)].key;
            let (info, origin) = facts.module_with_origin(key).map_err(|error| CellError::Facts { module: key, error })?;
            self.modules[idx(m)].origin = origin;
            self.modules[idx(m)].parent = info.parent.and_then(|p| self.by_key.get(&p).copied());
            self.modules[idx(m)].no_implicit_prelude = info.no_implicit_prelude;
            // Its name in its parent: `pub(in path)` walks the chain by name, reading no entries.
            if !self.anonymous(m) {
                self.modules[idx(m)].name = info.name;
            }
        }
        // Module ids are in key order. Finish each pending parent path once, from
        // the nearest finished ancestor down, without copying any chain.
        let mut path = GuardedVec::new_in(alloc);
        for &m in made.iter() {
            let mut at = Some(m);
            while let Some(a) = at {
                let md = &self.modules[idx(a)];
                if md.depth != 0 {
                    break;
                }
                if path.len() == made.len() {
                    return Err(CellError::Facts {
                        module: md.key,
                        error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method: "cyclic module ancestry", item: md.key }),
                    });
                }
                path.push(a);
                at = md.parent;
            }
            while let Some(child) = path.pop() {
                self.finish_ancestry(child);
            }
        }
        self.stats.modules += made.len().widen_to::<u64>();
        Ok(made)
    }

    /// Makes module `key`, named `name` in `parent`, with no text: a child its parent's record
    /// declares that no `mod` line of a text read names (a module an expansion of a module
    /// outside a one-group solve's members wrote, which no call here makes). It is filled from
    /// its own record when first read ([`Answered::Pending`]).
    fn make_recorded_child(&mut self, parent: ModId, key: ItemKey, name: N) -> Option<ModId> {
        let alloc = self.alloc;
        let id = self.next_module_id(key)?;
        self.by_key.insert(key, id);
        self.modules.push(Module {
            key,
            // Only a declared binding in the parent can reach this constructor.
            origin: ModuleOrigin::Named,
            name: Some(name),
            parent: Some(parent),
            no_implicit_prelude: false,
            depth: 0,
            expansion_depth: 0,
            jump: None,
            normal: id,
            explicit: ABTreeMap::new_in(alloc),
            named: ABTreeMap::new_in(alloc),
            globs_pending: 0,
            glob_items: GuardedVec::new_in(alloc),
            edges: ABTreeMap::new_in(alloc),
            glob_cells: GuardedVec::new_in(alloc),
            calls: GuardedVec::new_in(alloc),
            first_ungrown: 0,
            growth: 0,
            text: FragId::MAX,
            mod_line: None,
            block_at: None,
            uses: 0,
            foreign: false,
            is_enum: false,
            unread: false,
            answered: Answered::Pending,
            lines: None,
        });
        self.finish_ancestry(id);
        self.stats.modules += 1;
        Some(id)
    }

    /// Marks each of the modules `ms` with no text read (outside a one-group solve's members)
    /// to be filled from its group's record when first read ([`Cells::fill_pending`]).
    pub(crate) fn pend(&mut self, ms: impl Iterator<Item = ModId>) {
        for m in ms {
            let md = &mut self.modules[idx(m)];
            if !md.foreign && !md.unread && md.text == FragId::MAX && md.answered == Answered::Text {
                md.answered = Answered::Pending;
            }
        }
    }

    /// Fills each pending `#[macro_use]` child of a module whose text is read: its sequence is
    /// flattened into its parent's when the parent's scope is written (write.rs).
    pub(crate) fn fill_macro_use_children(&mut self) {
        for m in 0..self.modules.len() {
            if self.modules[m].text == FragId::MAX {
                continue;
            }
            let kids = self.modules[m].lines.iter().flatten().filter(|l| l.1).filter_map(|l| self.by_key.get(&l.0).copied());
            let kids: GuardedVec<'a, ModId> = GuardedVec::from_iter_in(kids, self.alloc);
            for c in kids {
                self.fill_pending(c);
            }
        }
    }

    /// Fills module `m` from its group's record if it waits for its first read
    /// ([`Answered::Pending`]): its own bindings as explicit entries (no fragment), its glob
    /// edges, no items and no growth; its cells then follow the core's own rules
    /// ([`Cells::cell_value`]). Its textual sequence is kept for a `macro_rules!` walk
    /// ([`RecTextual`]), with its `#[macro_use]` children from its `mod` lines. Its glob sources
    /// are filled with it (a glob brings every name of its source, which the scopes' writing
    /// enumerates), and each child its record declares that no text read here names (a module
    /// an expansion outside wrote) is made, pending. A record that does not answer refuses the
    /// solve ([`Cells::member_refusal`], rule 3). Each module leaves `Pending` once, so the walk
    /// ends within the crate's modules.
    pub(crate) fn fill_pending(&mut self, m: ModId) {
        let mut work = GuardedVec::new_in(self.alloc);
        self.fill_record(m, &mut work);
        self.fill_globs(&mut work);
    }

    // A glob source may require an ancestor's bindings immediately. Queue that
    // ancestor's globs on the same worklist so arbitrary chains use no recursion.
    fn fill_globs(&mut self, work: &mut GuardedVec<'a, (ModId, GuardedVec<'a, blaze_surface::GlobEdge>)>) {
        while let Some((m, globs)) = work.pop() {
            let module = self.modules[idx(m)].key;
            for (i, g) in globs.iter().enumerate() {
                let src = match g.source.kind {
                    crate::DefKind::Enum => self.enum_at(g.source.key),
                    DefKind::Module | DefKind::Macro(_) | DefKind::Other | DefKind::Trait => self.module_with_work(g.source.key, work),
                };
                let Some(src) = src else {
                    self.member_refusal.get_or_insert(edit::MemberRefusal::GlobSource { module, source: g.source.key });
                    break;
                };
                let Ok(index) = u32::try_from(i) else {
                    self.member_refusal.get_or_insert(edit::MemberRefusal::IndexLimit { module });
                    break;
                };
                self.modules[idx(m)].edges.insert(index, (src, g.vis));
                self.fill_record(src, work);
            }
        }
    }

    fn fill_record(&mut self, m: ModId, work: &mut GuardedVec<'a, (ModId, GuardedVec<'a, blaze_surface::GlobEdge>)>) {
        let Some(outside) = self.outside else { return };
        if self.modules[idx(m)].answered != Answered::Pending {
            return;
        }
        let alloc = self.alloc;
        let module = self.modules[idx(m)].key;
        let mut f = Filled {
            bindings: GuardedVec::new_in(alloc),
            globs: GuardedVec::new_in(alloc),
            macro_exports: false,
            textual: None,
            defs: GuardedVec::new_in(alloc),
            marks: GuardedVec::new_in(alloc),
        };
        let globs = match outside.fill(module, &mut f) {
            Ok(Some(globs)) => globs,
            Ok(None) => {
                self.modules[idx(m)].answered = Answered::NoRecord;
                return;
            }
            Err(refusal) => {
                self.modules[idx(m)].answered = Answered::NoRecord;
                self.member_refusal.get_or_insert(refusal);
                return;
            }
        };
        self.modules[idx(m)].answered = Answered::Record(globs);
        if f.macro_exports {
            self.member_refusal.get_or_insert(edit::MemberRefusal::MacroExports { module });
            return;
        }
        for e in f.bindings.iter() {
            if !matches!(e.binding.state, crate::BindingState::Determined) {
                self.member_refusal.get_or_insert(edit::MemberRefusal::Ambiguous { module });
                break;
            }
            if e.binding.def.kind == DefKind::Enum && e.binding.origin == Origin::Declared {
                self.enum_vis.insert(e.binding.def.key, e.binding.vis);
            }
            self.modules[idx(m)].explicit.insert((e.ns, e.name), (e.binding.def, e.binding.vis, e.binding.origin, FragId::MAX));
        }
        if let Some(digest) = f.textual {
            // Anonymous block marks bind no name and cannot carry #[macro_use].
            // A named child written by an expansion still needs a known line.
            let lines = self.modules[idx(m)].lines.as_ref();
            let macro_use = lines.filter(|lines| {
                let mut known: ABTreeSet<'a, ItemKey> = ABTreeSet::new_in(alloc);
                for line in lines.iter() {
                    known.insert(line.0);
                }
                f.bindings.iter().all(|e| {
                    e.binding.origin != Origin::Declared || e.binding.def.kind != DefKind::Module
                        || known.contains(&e.binding.def.key)
                })
            }).map(|lines| {
                let mut out = GuardedVec::new_in(alloc);
                out.extend(lines.iter().filter(|l| l.1).map(|l| l.0));
                out.sort_unstable();
                out
            });
            self.recorded_textual.insert(m, RecTextual { defs: f.defs, marks: f.marks, digest, macro_use });
        }
        for e in f.bindings.iter() {
            let d = e.binding.def;
            // A child the outside places ([`Outside::chain`]: a body solve's finished
            // scopes) is made when a lookup reaches it ([`Cells::reach_outside`]): a body
            // that reads the root makes none of the root's other children.
            if e.binding.origin == crate::Origin::Declared
                && d.kind == crate::DefKind::Module
                && !self.by_key.contains_key(&d.key)
                && outside.chain(d.key).is_none()
            {
                if self.make_recorded_child(m, d.key, e.name).is_none() {
                    return;
                }
            }
        }
        if !f.globs.is_empty() {
            work.push((m, f.globs));
        }
    }

    /// Loads the modules under `tops` not made yet, with their texts: the modules no `mod` line
    /// names (such as a block's module, made beside its body's module). Returns the number
    /// loaded and queues their imports and calls for the next run.
    pub(crate) fn load_more<F: ScopeFacts<Name = N>>(&mut self, facts: &F, tops: &[ItemKey]) -> Result<usize, CellError> {
        self.load_more_at(facts, tops, &|_| None)
    }

    /// [`Cells::load_more`] with each block's place: `place(module)` is where the body whose
    /// block `module` is was written, as the lowering files it (`BodySrc::place`: the fragment's
    /// owner, a module's key for its own text or a call's key for its expansion, and the last
    /// ordered entry's position before the body there). The module's textual scope goes on
    /// outward from that place (Reference `macro.decl.scope.textual`: "When `macro_rules!` is
    /// used to define a macro, the macro enters the scope after the definition (note that it
    /// can still be used recursively, since names are looked up from the invocation site), up
    /// until its surrounding scope, typically a module, is closed."): a body's block is inside
    /// that scope. `None`: a module with no text around it (its textual scope is its own).
    pub(crate) fn load_more_at<F: ScopeFacts<Name = N>>(
        &mut self,
        facts: &F,
        tops: &[ItemKey],
        place: &dyn Fn(ItemKey) -> Option<(ItemKey, u32)>,
    ) -> Result<usize, CellError> {
        let (made, _) = self.load_more_reading(facts, tops, place, &|_| true)?;
        Ok(made)
    }

    /// [`Cells::load_more_at`] reading the text of the modules `read` holds alone (a one-group
    /// solve's members, edit.rs): how many were made, and those made with no text, for the
    /// caller to fill from their records (`switch.rs`, `record_module`).
    pub(crate) fn load_more_reading<F: ScopeFacts<Name = N>>(
        &mut self,
        facts: &F,
        tops: &[ItemKey],
        place: &dyn Fn(ItemKey) -> Option<(ItemKey, u32)>,
        read: &dyn Fn(ItemKey) -> bool,
    ) -> Result<(usize, GuardedVec<'a, ModId>), CellError> {
        let made = self.make_modules(facts, tops)?;
        let mut outside: GuardedVec<'a, ModId> = GuardedVec::new_in(self.alloc);
        for &m in made.iter() {
            if read(self.modules[idx(m)].key) {
                self.read_text(facts, m)?;
            } else {
                outside.push(m);
            }
        }
        // The place is kept as written and found when first read ([`Cells::line_of`]): the
        // body may be written by an expansion of a call of this same batch, read only later.
        for &m in made.iter() {
            if self.plant != CellPlant::BlockHasNoPlace {
                self.modules[idx(m)].block_at = place(self.modules[idx(m)].key);
            }
        }
        Ok((made.len(), outside))
    }

    /// Reads module `m`'s own text.
    fn read_text<F: ScopeFacts<Name = N>>(&mut self, facts: &F, m: ModId) -> Result<(), CellError> {
        let key = self.modules[idx(m)].key;
        if m == self.root {
            // `#[macro_export]` macros are public names of the crate root in the macro namespace
            // (Reference `macros.by-example.export`).
            facts
                .with_crate_root(self.krate, |r| -> Result<(), CellError> {
                    for &(name, def, shapes) in r.macro_exports.iter() {
                        // The root's text fragment is the next one made (`read_fragment` below).
                        let text = FragId::try_from(self.frags.len()).map_err(|_| CellError::Facts {
                            module: key,
                            error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method: "fragment id limit", item: key }),
                        })?;
                        let entry = (Def { key: def, kind: DefKind::Macro(shapes) }, Visibility::Public, Origin::MacroExport, text);
                        self.add_explicit(m, Namespace::Macros, name, entry)?;
                        self.stats.names_declared += 1;
                    }
                    Ok(())
                })
                .map_err(|error| CellError::Facts { module: key, error })??;
            self.read_outer(facts, m)?;
        }
        let f = facts
            .with_decls(key, |d| {
                // All calls directly in a module's text share its source depth.
                // Detached blocks have no parent fragment in this solve.
                let module = &mut self.modules[idx(m)];
                if module.expansion_depth == 0 {
                    if let Some(call) = d.calls.first() {
                        module.expansion_depth = facts.detached_call_depth(call.call);
                    }
                }
                self.read_fragment(m, d, None)
            })
            .map_err(|error| CellError::Facts { module: key, error })??;
        self.modules[idx(m)].text = f;
        Ok(())
    }

    /// The root `m`'s outer scopes (R6, R8) from its crate's root record: read whether or not
    /// the root's text is (a one-group solve whose group the root is not in).
    fn read_outer<F: ScopeFacts<Name = N>>(&mut self, facts: &F, m: ModId) -> Result<(), CellError> {
        let key = self.modules[idx(m)].key;
        let prelude_key = facts
            .with_crate_root(self.krate, |r| {
                // The outer scopes (R6, R8): sorted already by the record's rule.
                self.outer.externs.extend_from_slice(&r.extern_prelude);
                self.outer.macro_use = !r.macro_use.is_empty();
                let alloc = self.alloc;
                for (idx, entry) in r.macro_use.iter().enumerate() {
                    let only = entry.only.map(|names| GuardedVec::from_slice_in(names, alloc));
                    self.macro_use.push(MacroUseSlot {
                        root: entry.root,
                        only,
                        order: None,
                        base_idx: idx,
                    });
                }
                self.edition = r.head.edition;
                r.head.prelude
            })
            .map_err(|error| CellError::Facts { module: key, error })?;
        if let Some(p) = prelude_key {
            // A standard prelude of a dependency is read like any module of it.
            let prelude = match self.by_key.get(&p) {
                Some(&local) => Some(local),
                None => self.foreign(p),
            };
            match prelude {
                Some(m) => self.outer.local = Some(m),
                None => {
                    facts
                        .with_decls(p, |pd| {
                            for it in pd.items.iter() {
                                if matches!(&it.vis, crate::WrittenVis::Pub) {
                                    self.outer.foreign.entry((it.ns, it.name)).or_insert(it.def);
                                }
                            }
                            for c in pd.mods.iter() {
                                if matches!(&c.vis, crate::WrittenVis::Pub) {
                                    self.outer.foreign.entry((Namespace::Types, c.name)).or_insert(Def::module(c.module));
                                }
                            }
                            self.outer.foreign_open = !pd.uses.is_empty() || !pd.calls.is_empty();
                        })
                        .map_err(|error| CellError::Facts { module: p, error })?;
                }
            }
        }
        Ok(())
    }

    /// An explicit entry of `m`; the first of a name stays. A cell of it decided not found is a
    /// bug in when cells decide (finality). A second item of one name (E0428) is not reported
    /// yet: the injected `extern crate` comes last and must yield silently (it is def-site
    /// hygienic: thiserror's `extern crate std as core;` under `#![no_std]`), which the decl
    /// does not mark yet.
    fn add_explicit(&mut self, m: ModId, ns: Namespace, name: N, entry: Entry) -> Result<(), CellError> {
        self.check_final(m, ns, name)?;
        if entry.0.kind == DefKind::Enum && entry.2 == Origin::Declared {
            self.enum_vis.insert(entry.0.key, entry.1);
        }
        self.modules[idx(m)].explicit.entry((ns, name)).or_insert(entry);
        Ok(())
    }

    fn check_final(&self, m: ModId, ns: Namespace, name: N) -> Result<(), CellError> {
        if let Some(&c) = self.cell_ids.get(&(m, cell_slot(ns, Layer::Full), name)) {
            if self.cells[c].value == Some(Value::NotFound) {
                return Err(CellError::DecidedTooEarly { module: self.modules[idx(m)].key, ns });
            }
        }
        Ok(())
    }

    /// Adds one fragment of module `m` (its text, or the expansion of the call at `up`): its
    /// entries, imports, `macro_rules!` and calls. Its child modules are made already.
    fn read_fragment(&mut self, m: ModId, d: &DeclsBuilder<'_, N>, up: Option<(FragId, u32)>) -> Result<FragId, CellError> {
        let alloc = self.alloc;
        let module = self.modules[idx(m)].key;
        let limit = |method: &'static str| CellError::Facts {
            module, error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method, item: module }),
        };
        let fid = match FragId::try_from(self.frags.len()) {
            Ok(id) if id != FragId::MAX => id,
            Ok(_) | Err(_) => return Err(limit("fragment id limit")),
        };
        // Check each table once before using its ordinals, including the
        // aggregate item ids and the one-based live-slot links.
        let items_len = self.items.len().checked_add(d.calls.len()).and_then(|n| n.checked_add(d.uses.len()))
            .ok_or_else(|| limit("fragment item count"))?;
        let slots_len = d.mods.len().checked_add(d.macro_rules.len()).and_then(|n| n.checked_add(d.calls.len()))
            .ok_or_else(|| limit("fragment slot count"))?;
        for count in [d.items.len(), d.extern_crates.len(), items_len, slots_len] {
            u32::try_from(count).map_err(|_| limit("fragment table limit"))?;
        }
        let mut slots: GuardedVec<'a, (u32, Slot<N>)> = GuardedVec::new_in(alloc);
        for (k, it) in (0..u32::MAX).zip(d.items.iter()) {
            self.add_declared(m, it.ns, it.name, it.def, &it.vis, fid, (vis::ORD_ITEM, k))?;
            self.stats.names_declared += 1;
            if up.is_some() {
                self.wrote(m, it.ns, it.name, it.def, fid);
            }
        }
        for (k, c) in (0..u32::MAX).zip(d.mods.iter()) {
            let Some(&child) = self.by_key.get(&c.module) else {
                return Err(CellError::Facts { module: c.module, error: SurfaceError::NoRecord { fact: "ModuleDecls", item: c.module } });
            };
            // Every textual descent into a #[macro_use] child must move down
            // the validated ancestry tree. An unread child has no text to visit.
            let child_module = &self.modules[idx(child)];
            if c.macro_use && !child_module.unread && child_module.parent != Some(m) {
                return Err(limit("macro_use child with inconsistent parent"));
            }
            // A generated block has a textual position but binds no name in its parent.
            if !self.anonymous(child) {
                self.add_declared(m, Namespace::Types, c.name, Def::module(c.module), &c.vis, fid, (vis::ORD_MOD, k))?;
                self.stats.names_declared += 1;
                if up.is_some() {
                    self.wrote(m, Namespace::Types, c.name, Def::module(c.module), fid);
                }
            }
            self.modules[idx(child)].mod_line = Some((fid, c.pos));
            slots.push((c.pos, Slot::Mod(child, c.macro_use)));
        }
        for (k, ec) in (0..u32::MAX).zip(d.extern_crates.iter()) {
            let at = vis::VisAt { module: m, frag: fid, ord: (vis::ORD_EXTERN_CRATE, k) };
            let macro_use = ec.macro_use.as_ref().map(|names| names.as_slice());
            self.extern_crate(ec.target, ec.rename, &ec.vis, macro_use, ec.pos, at, up)?;
        }
        if m == self.root && up.is_none() {
            // Pair root-text `#[macro_use] extern crate` declarations (from the tail so any
            // leading injected `std`/`core` entry keeps `order = None` ahead of all user items)
            // with their exact root-text `pos`, so later macro-expanded `#[macro_use]` items
            // interleave into canonical source order regardless of expansion schedule.
            let mut search_end = self.macro_use.len();
            for ec in d.extern_crates.iter().rev() {
                if ec.macro_use.is_none() {
                    continue;
                }
                let ExternTarget::Dep(written) = ec.target else { continue };
                let Ok(idx) = self.dep_roots.binary_search_by(|dep| dep.0.cmp(&written)) else { continue };
                let Some(&(_, root)) = self.dep_roots.get(idx) else { continue };
                let only = match &ec.macro_use {
                    blaze_surface::MacroUse::None => continue,
                    blaze_surface::MacroUse::All => None,
                    blaze_surface::MacroUse::Only(names) => Some(names.as_slice()),
                };
                let mut matched = None;
                for pos in (0..search_end).rev() {
                    if self.macro_use.get(pos).map_or(false, |slot| slot.order.is_none() && slot.root == root && slot.only.as_deref() == only) {
                        matched = Some(pos);
                        break;
                    }
                }
                let mut order = GuardedVec::with_capacity_in(1, alloc);
                order.push(ec.pos);
                if let Some(pos) = matched {
                    if let Some(slot) = self.macro_use.get_mut(pos) {
                        slot.order = Some(order);
                    }
                    search_end = pos;
                } else {
                    self.insert_macro_use(MacroUseSlot {
                        root,
                        only: only.map(|names| GuardedVec::from_slice_in(names, alloc)),
                        order: Some(order),
                        base_idx: usize::MAX,
                    });
                }
            }
        }
        for r in d.macro_rules.iter() {
            let def = Def { key: r.def, kind: DefKind::Macro(r.shapes) };
            slots.push((r.pos, Slot::Rules(r.name, def, r.export)));
            if r.export {
                // Also a crate-root name in the macro namespace; the root record already holds
                // those of module texts, so the same def adds nothing.
                let root = self.root;
                self.add_explicit(root, Namespace::Macros, r.name, (def, Visibility::Public, Origin::MacroExport, fid))?;
            }
        }
        // The fragment's expansion depth: a call written at the crate's effective
        // `recursion_limit` or deeper is an error, not a call (the old core's `CallState::TooDeep`).
        let depth: u32 = match up {
            Some((u, _)) => self.frags[idx(u)].depth.saturating_add(1),
            None => 0,
        };
        let absolute_depth = self.modules[idx(m)].expansion_depth.saturating_add(depth);
        let deep = absolute_depth >= self.recursion_limit && self.plant != CellPlant::NoRecursionLimit;
        for c in d.calls.iter() {
            // A tool attribute (Reference `attributes.tool`: "The tool attributes are ..
            // `rustfmt` and `clippy`", and `register_tool`'s): inert, no call. The first segment
            // is a tool module only in an attribute's plain path of two segments or more.
            if c.kind == CallShape::Attr
                && c.path.kind == PathKind::Plain
                && c.path.segments.len() >= 2
                && c.path.segments.first().map_or(false, |name| self.tools.contains(name))
                && self.plant != CellPlant::ToolAttrIsACall
            {
                self.stats.tool_attrs += 1;
                continue;
            }
            u32::try_from(c.path.segments.len()).map_err(|_| limit("macro path length"))?;
            let id = ItemId::try_from(self.items.len()).map_err(|_| limit("fragment item id"))?;
            self.items.push(Item {
                module: m,
                index: u32::MAX,
                kind: c.path.kind,
                segments: GuardedVec::from_slice_in(&c.path.segments, alloc),
                glob: false,
                binds: None,
                vis: Visibility::Crate(self.krate),
                outcome: None,
                waiters: GuardedVec::new_in(alloc),
                textual_waiters: GuardedVec::new_in(alloc),
                waits: GuardedVec::new_in(alloc),
                evaluations: 0,
                call: Some(CallAt { key: c.call, frag: fid, pos: c.pos, shape: c.kind }),
                // A call past the recursion limit adds nothing: grown from the start, so a read
                // after it in its fragment (the textual scope) never waits on it.
                grown: deep,
                textual_transparent: false,
                require_textual_transparent: false,
                expansion: None,
                at: fid,
                pos: c.pos,
                of_enum: false,
                types_only: false,
                why: None,
                clamp: None,
                seg: 0,
                deep,
                harness_call: c.role == CallRole::ProcMacroHarness,
                call_on: c.item,
            });
            self.call_ids.insert(c.call, id);
            if let Some(on) = c.item {
                if c.role != CallRole::Call {
                    let calls = self
                        .after_derive_on
                        .entry((fid, on))
                        .or_insert_with(|| AfterDeriveCalls { takers: GuardedVec::new_in(alloc), before_derive: GuardedVec::new_in(alloc), keep: None });
                    match c.role {
                        CallRole::AfterDerive => calls.takers.push(id),
                        CallRole::AfterDeriveBeforeDerive => {
                            calls.takers.push(id);
                            calls.before_derive.push(id);
                        }
                        CallRole::Keep => calls.keep = Some(id),
                        // Never on an item (its `item` is `None`): registered below.
                        CallRole::Call | CallRole::ProcMacroHarness => {}
                    }
                }
                match c.kind {
                    CallShape::Derive => self.derives_on.entry((fid, on)).or_insert_with(|| GuardedVec::new_in(alloc)).push(id),
                    CallShape::Attr if c.path.kind == PathKind::Plain && c.path.segments.len() == 1 => {
                        let last = self.attr_after.entry((fid, on)).or_insert(c.pos);
                        *last = (*last).max(c.pos);
                    }
                    CallShape::Attr | CallShape::FnLike => {}
                }
            }
            slots.push((c.pos, Slot::Call(id)));
            if deep {
                // Never resolved, never waited on: its scope's `RecursionLimit` error.
                self.stats.too_deep += 1;
                continue;
            }
            let module = &mut self.modules[idx(m)];
            module.calls.push(id);
            module.growth += 1;
            self.call_queue.insert(id);
            self.stats.calls += 1;
        }
        // Positions are unique in a fragment: no sort order is left open.
        slots.sort_unstable_by_key(|s| s.0);
        let textual_empty = !slots.iter().any(|(_, s)| !matches!(s, Slot::Mod(_, false)));
        self.frags.push(Frag {
            module: m,
            depth,
            up,
            slots,
            prev_live: GuardedVec::new_in(self.alloc),
            textual_empty,
            guess_skip_epoch: 0,
            guess_prev_live: GuardedVec::new_in(self.alloc),
        });
        for (k, u) in (0..u32::MAX).zip(d.uses.iter()) {
            let at = vis::VisAt { module: m, frag: fid, ord: (vis::ORD_USE, k) };
            u32::try_from(u.path.segments.len()).map_err(|_| limit("import path length"))?;
            let id = ItemId::try_from(self.items.len()).map_err(|_| limit("fragment item id"))?;
            let vis = self.written_vis(at, &u.vis);
            let (glob, binds) = match u.leaf {
                UseForm::Glob => (true, None),
                UseForm::Named { rename, .. } => {
                    let leaf = u.path.segments.last().copied();
                    let binds = match rename {
                        Rename::Same => leaf,
                        Rename::To(to) => Some(to),
                        Rename::Underscore => None,
                    };
                    (false, binds)
                }
            };
            if let Some(n) = binds {
                for ns in NAMESPACES {
                    self.check_final(m, ns, n)?;
                }
            }
            // Imports are numbered through the module's text, then its expansions in the order
            // they are read: the glob edges are ordered by it.
            let index = self.modules[idx(m)].uses;
            self.modules[idx(m)].uses += 1;
            self.item_queue.insert(id);
            self.items.push(Item {
                module: m,
                index,
                kind: u.path.kind,
                segments: GuardedVec::from_slice_in(&u.path.segments, self.alloc),
                glob,
                binds,
                vis,
                outcome: None,
                waiters: GuardedVec::new_in(self.alloc),
                textual_waiters: GuardedVec::new_in(self.alloc),
                waits: GuardedVec::new_in(self.alloc),
                evaluations: 0,
                call: None,
                grown: false,
                textual_transparent: false,
                require_textual_transparent: false,
                expansion: None,
                at: fid,
                pos: u.pos,
                of_enum: false,
                types_only: false,
                why: None,
                clamp: None,
                seg: 0,
                deep: false,
                harness_call: false,
                call_on: None,
            });
            // `use a::b::{self};` binds `b` in the type namespace alone (Reference
            // `items.use.self`: "only the type namespace").
            if matches!(u.leaf, UseForm::Named { types_only: true, .. }) && self.plant != CellPlant::SelfImportBindsAll {
                self.items[idx(id)].types_only = true;
            }
            let module = &mut self.modules[idx(m)];
            if glob {
                module.globs_pending += 1;
                module.glob_items.push(id);
            } else if let Some(n) = binds {
                module.named.entry(n).or_insert_with(|| GuardedVec::new_in(alloc)).push(id);
            }
            self.stats.items += 1;
        }
        Ok(fid)
    }

    /// One `extern crate` item of `m` (Reference `items.extern-crate`: "The external crate is
    /// then bound into the declaring scope as the identifier provided in the extern crate
    /// declaration"; `as _` binds nothing; `extern crate self` binds only with `as name`).
    /// `fid`: the fragment it is written in, `expanded`: an expansion's. One a macro wrote at the crate root also
    /// adds its name to the extern prelude (R8, Reference `names.preludes.extern`), never in
    /// place of a dependency's: `.. as n;` beside a dependency's `n` is R8's error (rustc's
    /// "macro-expanded `extern crate` items cannot shadow names passed with `--extern`"). The
    /// root text's own are in the root record's extern prelude already.
    /// Canonical expanded source-order path `[root_pos, ..., pos]` for an item at `pos` inside a
    /// fragment whose parent call is `up`.
    fn order_for(&self, up: Option<(FragId, u32)>, pos: u32) -> GuardedVec<'a, u32> {
        let mut path = GuardedVec::new_in(self.alloc);
        path.push(pos);
        let mut cur = up;
        while let Some((pf, ppos)) = cur {
            path.push(ppos);
            cur = usize::try_from(pf).ok().and_then(|i| self.frags.get(i)).and_then(|f| f.up);
        }
        path.reverse();
        path
    }

    /// Inserts a `#[macro_use]` entry into `self.macro_use` in canonical expanded source order.
    fn insert_macro_use(&mut self, slot: MacroUseSlot<'a, N>) {
        let at = self.macro_use.partition_point(|existing| existing.cmp_order(&slot) != core::cmp::Ordering::Greater);
        self.macro_use.insert_shift(at, slot);
        self.outer.macro_use = true;
    }

    fn extern_crate(
        &mut self,
        target: ExternTarget<N>,
        rename: Rename<N>,
        restriction: &crate::WrittenVis<crate::Path<'_, N>>,
        macro_use: blaze_surface::MacroUse<&[N]>,
        pos: u32,
        at: vis::VisAt,
        up: Option<(FragId, u32)>,
    ) -> Result<(), CellError> {
        let (m, fid) = (at.module, at.frag);
        let expanded = up.is_some();
        let (root, written) = match target {
            ExternTarget::Dep(name) => (self.dep_roots.binary_search_by(|d| d.0.cmp(&name)).ok().and_then(|k| self.dep_roots.get(k)).map(|d| d.1), Some(name)),
            ExternTarget::SelfCrate => (Some(self.modules[idx(self.root)].key), None),
        };
        let bound = match rename {
            Rename::Same => written,
            Rename::To(name) => Some(name),
            Rename::Underscore => None,
        };
        let vis = self.written_vis(at, restriction);
        let Some(root) = root else {
            if let Some(name) = written {
                self.bad_extern.push((self.modules[idx(m)].key, name));
            }
            return Ok(());
        };
        if written.is_some() {
            let prefix = root.crate_prefix();
            if prefix != self.krate.prefix() && !self.used_externs.contains(&prefix) {
                self.used_externs.push(prefix);
            }
        }
        // A macro-written root `#[macro_use] extern crate dep;` (including `as alias`, `as _`, and
        // selective `#[macro_use(a, b)]`) adds `dep`'s root to the `#[macro_use]` prelude in
        // canonical expanded source order (Reference `names.preludes.macro_use`). Root-text items
        // are already in `self.macro_use` from the crate root record and have their `order`
        // attached in `read_fragment`. Only dependency crates (not `extern crate self`) at the
        // crate root enter this prelude.
        if expanded && m == self.root && written.is_some() {
            let only = match macro_use {
                blaze_surface::MacroUse::None => None,
                blaze_surface::MacroUse::All => Some(None),
                blaze_surface::MacroUse::Only(names) => Some(Some(GuardedVec::from_slice_in(names, self.alloc))),
            };
            if let Some(only) = only {
                let order = self.order_for(up, pos);
                self.insert_macro_use(MacroUseSlot {
                    root,
                    only,
                    order: Some(order),
                    base_idx: usize::MAX,
                });
                self.outer.macro_use_changed = true;
            }
        }
        let Some(name) = bound else { return Ok(()) };
        if self.plant == CellPlant::ExternCrateBindsNothing {
            return Ok(());
        }
        let def = Def::module(root);
        self.add_explicit(m, Namespace::Types, name, (def, vis, Origin::ExternCrate, fid))?;
        self.stats.names_declared += 1;
        if !expanded {
            return Ok(());
        }
        let f = fid;
        self.wrote(m, Namespace::Types, name, def, f);
        if m != self.root || self.plant == CellPlant::R8AddsNothing {
            return Ok(());
        }
        if let Ok(k) = self.outer.externs.binary_search_by(|e| e.0.cmp(&name)) {
            if matches!(rename, Rename::To(_)) {
                let first = Def::module(self.outer.externs[k].1);
                self.r8.push((fid, EarlyAmbiguity { ns: Namespace::Types, name, kind: AmbiguityKind::MoreExpandedVsOuter, first, second: Some(def) }));
                if self.plant == CellPlant::R8MacroReplaces {
                    self.outer.added.insert(name, root);
                }
            }
            return Ok(());
        }
        if self.outer.added.contains_key(&name) {
            return Ok(());
        }
        self.outer.added.insert(name, root);
        // A use that went past the extern prelude for this name while the root could still add it.
        if let Some(ws) = self.extern_watches.get(&name) {
            let ws: GuardedVec<'a, (ItemId, Def)> = GuardedVec::from_slice_in(ws, self.alloc);
            for &(u, od) in ws.iter() {
                if od != def && !self.encloses(f, self.items[idx(u)].at) {
                    let e = EarlyAmbiguity { ns: Namespace::Types, name, kind: AmbiguityKind::MoreExpandedVsOuter, first: od, second: Some(def) };
                    self.r6_error(u, e);
                }
            }
        }
        Ok(())
    }

    /// Expands a deterministic wave of resolved calls `batch` (in ascending `ItemId` order):
    /// first reads any needed derive helpers, then asks `expand_batch` to expand every call in
    /// the wave (in parallel when the driver provides workers), then reads each expansion's
    /// modules and fragment into `Cells` sequentially in exact `batch` order.
    fn expand_calls<F: ScopeFacts<Name = N>>(
        &mut self,
        facts: &F,
        expand_batch: &dyn Fn(&[(ItemKey, Def)]),
        batch: &[ItemId],
    ) -> Result<(), CellError> {
        let mut ready: GuardedVec<'a, (ItemId, ModId, CallAt, Def)> = GuardedVec::with_capacity_in(batch.len(), self.alloc);
        for &i in batch {
            let Some(item) = usize::try_from(i).ok().and_then(|ix| self.items.get(ix)) else {
                continue;
            };
            if let (Some(at), Some(Outcome::Called(def))) = (item.call, item.outcome) {
                ready.push((i, item.module, at, def));
            }
        }
        if ready.is_empty() {
            return Ok(());
        }
        // Runtime soundness proof (Rule 3): any call emitted inside a `textual_transparent`
        // expansion that settles to `Outcome::Called(_)` MUST itself be `textual_transparent`.
        for &(i, _, at, _) in ready.iter() {
            if usize::try_from(i)
                .ok()
                .and_then(|ix| self.items.get(ix))
                .map_or(false, |it| it.require_textual_transparent && !it.textual_transparent)
            {
                return Err(CellError::TextualEffectViolated { call: at.key, why: "nested_call_not_transparent" });
            }
        }
        // Read derive helpers before `grown` wakes waiting attributes ([`Cells::derive_helper`]).
        for &(i, _, at, def) in ready.iter() {
            if at.shape == CallShape::Derive
                && !self.helpers.contains_key(&def.key)
                && self.items[idx(i)].call_on.map_or(false, |on| {
                    self.attr_after.get(&(at.frag, on)).map_or(false, |&last| last > at.pos)
                })
            {
                let mut names: GuardedVec<'a, N> = GuardedVec::new_in(self.alloc);
                facts.derive_helpers(def.key, &mut names).map_err(|error| CellError::Helpers { call: at.key, derive: def.key, error })?;
                names.sort_unstable();
                names.dedup();
                self.helpers.insert(def.key, names);
            }
        }
        let mut requests: GuardedVec<'a, (ItemKey, Def)> = GuardedVec::with_capacity_in(ready.len(), self.alloc);
        for &(_, _, at, def) in ready.iter() {
            requests.push((at.key, def));
        }
        expand_batch(&requests);
        let mut tops: GuardedVec<'a, ItemKey> = GuardedVec::new_in(self.alloc);
        for &(i, m, at, _) in ready.iter() {
            tops.clear();
            match facts.with_expansion(at.key, |opt| {
                let Some(d) = opt else { return false };
                tops.reserve(d.mods.len());
                for c in d.mods.iter() {
                    tops.push(c.module);
                }
                true
            }) {
                Ok(true) => {}
                Ok(false) => return Err(CellError::NotExpanded { call: at.key }),
                Err(error) => return Err(CellError::Expansion { call: at.key, error }),
            }
            let made = self.make_modules(facts, &tops)?;
            let f = match facts.with_expansion(at.key, |opt| opt.map(|d| self.read_fragment(m, d, Some((at.frag, at.pos))))) {
                Ok(Some(res)) => res?,
                Ok(None) => return Err(CellError::NotExpanded { call: at.key }),
                Err(error) => return Err(CellError::Expansion { call: at.key, error }),
            };
            if usize::try_from(i)
                .ok()
                .and_then(|ix| self.items.get(ix))
                .map_or(false, |it| it.textual_transparent)
            {
                self.verify_textual_transparent(at.key, f)?;
            }
            // Every module in this expansion, including its nested modules,
            // inherits the same macro depth. A module boundary adds no call.
            let expansion_depth = self.modules[idx(m)].expansion_depth.saturating_add(self.frags[idx(f)].depth);
            for &n in made.iter() {
                self.modules[idx(n)].expansion_depth = expansion_depth;
                self.read_text(facts, n)?;
            }
            if let Some(item) = usize::try_from(i).ok().and_then(|ix| self.items.get_mut(ix)) {
                item.expansion = Some(f);
            }
            self.stats.expansions += 1;
            self.grown(i);
        }
        Ok(())
    }

    /// Runtime soundness proof (Rule 3) for a `textual_transparent` call's expansion fragment `f`:
    /// verifies `f` contains zero `Slot::Rules` (`macro_rules!`) and zero `Slot::Mod(_, true)`
    /// (`#[macro_use] mod`), and marks any non-builtin-attribute `Slot::Call` inside `f` with
    /// `require_textual_transparent` so that if it ever settles to `Outcome::Called(_)` it must
    /// also be `textual_transparent` (proving transparency inductively across recursive calls).
    fn verify_textual_transparent(&mut self, call: ItemKey, f: FragId) -> Result<(), CellError> {
        let Some(frag_ix) = usize::try_from(f).ok() else {
            return Ok(());
        };
        let len = self.frags.get(frag_ix).map_or(0, |fr| fr.slots.len());
        for k in 0..len {
            let Some(&(_, slot)) = self.frags.get(frag_ix).and_then(|fr| fr.slots.get(k)) else {
                continue;
            };
            match slot {
                Slot::Rules(..) => {
                    return Err(CellError::TextualEffectViolated { call, why: "slot_rules" });
                }
                Slot::Mod(_, true) => {
                    return Err(CellError::TextualEffectViolated { call, why: "macro_use_mod" });
                }
                Slot::Mod(_, false) => {}
                Slot::Call(child) => {
                    // Built-in attribute checks (`#[repr]`, `#[inline]`, `#[allow]`, etc.) from
                    // `Lower::attr_checks` never settle to `Outcome::Called` and never expand.
                    let is_builtin_check = usize::try_from(child)
                        .ok()
                        .and_then(|ix| self.items.get(ix))
                        .map_or(false, |it| {
                            it.call.map_or(false, |cat| {
                                it.kind == PathKind::Plain
                                    && it.segments.len() == 1
                                    && it.segments.first().map_or(false, |&name| self.builtin_attr(cat, name))
                            })
                        });
                    if !is_builtin_check {
                        if let Some(it) = usize::try_from(child).ok().and_then(|ix| self.items.get_mut(ix)).filter(|it| !it.deep) {
                            it.require_textual_transparent = true;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Call `i` has added all it writes: its module's growth falls by one, its waiters wake.
    fn grown(&mut self, i: ItemId) {
        let it = &mut self.items[idx(i)];
        it.grown = true;
        let m = it.module;
        let waiters = core::mem::replace(&mut it.waiters, GuardedVec::new_in(self.alloc));
        let textual_waiters = core::mem::replace(&mut it.textual_waiters, GuardedVec::new_in(self.alloc));
        let module = &mut self.modules[idx(m)];
        module.growth -= 1;
        while module.first_ungrown < module.calls.len() && self.items[idx(module.calls[module.first_ungrown])].grown {
            module.first_ungrown += 1;
        }
        for &w in waiters.iter() {
            self.wake(w);
        }
        for &w in textual_waiters.iter() {
            self.wake(w);
        }
    }

    // -----------------------------------------------------------------------------------------
    // Visibility (R4).

    // A written visibility's walk and its errors: vis.rs.

    /// Whether `m` is a block's module ([`ModuleOrigin::AnonBlock`]): an anonymous
    /// scope, passed over by a written `self` and `super`.
    fn anonymous(&self, m: ModId) -> bool {
        self.modules[idx(m)].origin.is_block()
    }

    /// Extend the parent's index in constant space. A jump spans 2^k - 1
    /// levels. Merge the two preceding equal jumps plus the parent edge.
    fn finish_ancestry(&mut self, m: ModId) {
        let Some(p) = self.modules[idx(m)].parent else {
            self.modules[idx(m)].depth = 1;
            return;
        };
        let parent = &self.modules[idx(p)];
        let jump = parent.jump.and_then(|j| {
            let mid = &self.modules[idx(j)];
            let to = mid.jump?;
            (parent.depth - mid.depth == mid.depth - self.modules[idx(to)].depth).then_some(to)
        });
        let depth = parent.depth + 1;
        let normal = if self.anonymous(m) { parent.normal } else { m };
        let inherited = parent.no_implicit_prelude;
        let md = &mut self.modules[idx(m)];
        md.depth = depth;
        md.jump = Some(jump.unwrap_or(p));
        md.normal = normal;
        md.no_implicit_prelude |= inherited;
    }

    fn ancestor_at(&self, mut m: ModId, depth: usize) -> Option<ModId> {
        while self.modules[idx(m)].depth > depth {
            let md = &self.modules[idx(m)];
            let jump = md.jump?;
            m = if self.modules[idx(jump)].depth >= depth { jump } else { md.parent? };
        }
        (self.modules[idx(m)].depth == depth).then_some(m)
    }

    fn is_ancestor(&self, at: ModId, m: ModId) -> bool {
        self.ancestor_at(m, self.modules[idx(at)].depth) == Some(at)
    }

    /// The module a written `self` names from `m`: `m`, or for a block's module the nearest
    /// module around it that is no block's (the Reference, `paths.qualifiers.mod-self`; a block
    /// is an anonymous scope). A block's module is made under its body's module, which is
    /// loaded first, so its parent is always held and the walk ends at a module that is no
    /// block's.
    fn normal(&self, m: ModId) -> ModId {
        self.modules[idx(m)].normal
    }

    /// The module `super` written `n` times names from `m` (`n == 0`: `self`): [`Cells::normal`]
    /// of `m`, then `n` times its parent's [`Cells::normal`] (the Reference,
    /// `paths.qualifiers.super`). `None`: past the root.
    fn up(&self, m: ModId, n: u8) -> Option<ModId> {
        let mut at = self.normal(m);
        for _ in 0..n {
            at = self.normal(self.modules[idx(at)].parent?);
        }
        Some(at)
    }

    /// Whether import `i` is the `use super::*;` a block's module opens with
    /// ([`crate::expanded_blocks::render`] writes it as the first import of the module's own
    /// text): the block's lexical scope. It reaches the module's own parent (the block around
    /// it, or the body's module), where a written `super` passes over blocks ([`Cells::up`]). A
    /// `use super::*;` the user wrote in the block comes after it and keeps Rust's meaning.
    fn lexical_glob(&self, i: ItemId) -> bool {
        let it = &self.items[idx(i)];
        it.call.is_none()
            && it.glob
            && it.index == 0
            && it.kind == PathKind::Super(1)
            && it.segments.is_empty()
            && it.at == self.modules[idx(it.module)].text
            && self.anonymous(it.module)
    }

    fn visible(&self, v: Visibility, from: ModId) -> bool {
        match v {
            Visibility::Public => true,
            Visibility::Crate(k) => k == self.krate,
            Visibility::Restricted(a) => self.by_key.get(&a).map_or(false, |&at| self.is_ancestor(at, from)),
        }
    }

    /// Larger is narrower seen from `from`; one `from` cannot see is narrowest.
    fn rank(&self, v: Visibility, from: ModId) -> usize {
        match v {
            Visibility::Public => 0,
            Visibility::Crate(_) => 1,
            Visibility::Restricted(a) => match self.by_key.get(&a) {
                Some(&at) if self.is_ancestor(at, from) => 2 + self.modules[idx(at)].depth,
                Some(_) | None => usize::MAX,
            },
        }
    }

    fn narrower(&self, a: Visibility, b: Visibility, from: ModId) -> Visibility {
        if self.rank(b, from) > self.rank(a, from) { b } else { a }
    }

    fn wider(&self, a: Visibility, b: Visibility, from: ModId) -> Visibility {
        if self.rank(b, from) < self.rank(a, from) { b } else { a }
    }

    // -----------------------------------------------------------------------------------------
    // Cells.

    /// The module `key` of this crate, or of a dependency (made here once, its cells decided from
    /// the record); `None` when no dependency read here holds it (its record absent): unknown.
    fn module_at(&mut self, key: ItemKey) -> Option<ModId> {
        let mut work = GuardedVec::new_in(self.alloc);
        let found = self.module_with_work(key, &mut work);
        self.fill_globs(&mut work);
        found
    }

    fn module_with_work(&mut self, key: ItemKey, work: &mut GuardedVec<'a, (ModId, GuardedVec<'a, blaze_surface::GlobEdge>)>) -> Option<ModId> {
        if let Some(&m) = self.by_key.get(&key) {
            return Some(m);
        }
        if let Some(m) = self.reach_outside(key, work) {
            return Some(m);
        }
        let found = self.foreign(key);
        if found.is_none() {
            self.stats.dep_absent += 1;
        }
        found
    }

    /// Module `key` of this crate when the outside places it ([`Outside::chain`]) and it is
    /// not made yet: a body solve's glob of a module an expansion wrote outside the body
    /// (serde_core's every `use crate::lib::*;`, `lib` written by `crate_root!()`; libc's
    /// `use crate::prelude::*;` and the root's `pub use unix::*;` under `cfg_if!`), whose
    /// source no `mod` line of a text read here names. Each ancestor below the deepest one
    /// made here is filled from its finished scope, root side first ([`Cells::fill_pending`]),
    /// which makes the next one as the child its scope declares; the ancestors' scopes are
    /// then reads of the solve, as for any path through them. `None`: no outside places it,
    /// or a filled ancestor does not declare the next (the caller then refuses the module by
    /// name, rule 3). Bounded by the chain's length; each module leaves `Pending` once.
    fn reach_outside(&mut self, key: ItemKey, work: &mut GuardedVec<'a, (ModId, GuardedVec<'a, blaze_surface::GlobEdge>)>) -> Option<ModId> {
        if key.crate_prefix() != self.krate.prefix() {
            return None;
        }
        let outside = self.outside?;
        let chain = outside.chain(key)?;
        // The deepest ancestor made here (the root is always made: `load_reading`'s first).
        let made = chain.iter().position(|k| self.by_key.contains_key(k))?;
        for i in (1..=made).rev() {
            let parent = *self.by_key.get(chain.get(i)?)?;
            let child = *chain.get(i - 1)?;
            self.fill_record(parent, work);
            if self.by_key.contains_key(&child) {
                continue;
            }
            // The parent record must declare the requested child.
            if !matches!(self.modules[idx(parent)].answered, Answered::Record(_)) {
                return None;
            }
            let name = self.modules[idx(parent)].explicit.iter().find(|(_, e)| e.0.key == child && e.0.kind == DefKind::Module && e.2 == Origin::Declared).map(|(&(_, n), _)| n)?;
            self.make_recorded_child(parent, child, name)?;
        }
        self.by_key.get(&key).copied()
    }

    fn foreign(&mut self, key: ItemKey) -> Option<ModId> {
        if let Some(&m) = self.by_key.get(&key) {
            return Some(m);
        }
        let deps = self.deps?;
        if self.plant == CellPlant::DepIsOutside || !deps.has_module(key) {
            return None;
        }
        self.decided_module(key)
    }

    /// The enum `key` as a source of names (its variants), when its variants are held: this
    /// crate's by [`EnumNames`], a dependency's by [`DepNames`]. Reference `items.use.restrictions.variant`
    /// has `use MyEnum::MyVariant;` as the accepted form, and `paths` reads a path's prefix
    /// through an enum to its variants as through a module to its items.
    fn enum_at(&mut self, key: ItemKey) -> Option<ModId> {
        if self.plant == CellPlant::EnumIsOutside {
            return None;
        }
        if let Some(&m) = self.by_key.get(&key) {
            return Some(m);
        }
        let held = if key.crate_prefix() == self.krate.prefix() {
            self.enums.map_or(false, |e| e.holds(key))
        } else {
            self.plant != CellPlant::DepIsOutside && self.deps.map_or(false, |d| d.has_enum(key))
        };
        if !held {
            return None;
        }
        let id = self.decided_module(key)?;
        self.modules[idx(id)].is_enum = true;
        Some(id)
    }

    fn next_module_id(&mut self, key: ItemKey) -> Option<ModId> {
        match ModId::try_from(self.modules.len()) {
            Ok(id) if id != ModId::MAX => Some(id),
            Ok(_) | Err(_) => {
                self.member_refusal.get_or_insert(edit::MemberRefusal::IndexLimit { module: key });
                None
            }
        }
    }

    /// A source of names whose cells are decided when made (a dependency's module, an enum):
    /// no text, items or growth here.
    fn decided_module(&mut self, key: ItemKey) -> Option<ModId> {
        let id = self.next_module_id(key)?;
        let alloc = self.alloc;
        self.by_key.insert(key, id);
        self.modules.push(Module {
            key,
            origin: ModuleOrigin::Named,
            name: None,
            parent: None,
            no_implicit_prelude: false,
            depth: 1,
            expansion_depth: 0,
            jump: None,
            normal: id,
            explicit: ABTreeMap::new_in(alloc),
            named: ABTreeMap::new_in(alloc),
            globs_pending: 0,
            glob_items: GuardedVec::new_in(alloc),
            edges: ABTreeMap::new_in(alloc),
            glob_cells: GuardedVec::new_in(alloc),
            calls: GuardedVec::new_in(alloc),
            first_ungrown: 0,
            growth: 0,
            text: FragId::MAX,
            mod_line: None,
            block_at: None,
            uses: 0,
            foreign: true,
            is_enum: false,
            unread: false,
            answered: Answered::Text,
            lines: None,
        });
        Some(id)
    }

    fn cell(&mut self, m: ModId, ns: Namespace, name: N, layer: Layer) -> CellId {
        let id = self.make_cell(m, ns, name, layer);
        if let Some(log) = self.decide_log.as_mut() {
            log.push(id);
        }
        id
    }

    fn make_cell(&mut self, m: ModId, ns: Namespace, name: N, layer: Layer) -> CellId {
        let key = (m, cell_slot(ns, layer), name);
        if let Some(&c) = self.cell_ids.get(&key) {
            return c;
        }
        // A module outside a one-group solve's members is filled when its first cell is made.
        self.fill_pending(m);
        let id = self.cells.len();
        if self.modules[idx(m)].answered == Answered::NoRecord && self.member_refusal.is_none() {
            // A one-group solve read a module it holds neither the text nor a record of.
            self.member_refusal = Some(edit::MemberRefusal::NoRecord { module: self.modules[idx(m)].key });
        }
        if self.modules[idx(m)].unread || self.modules[idx(m)].answered == Answered::NoRecord {
            // Its text was never read: unknown, decided when made.
            self.cells.push(Cell { module: m, ns, name, layer, queued: false, value: Some(Value::Outside), waiters: GuardedVec::new_in(self.alloc), waiting_on: None });
            self.cell_ids.insert(key, id);
            self.stats.cells += 1;
            self.stats.decisions += 1;
            return id;
        }
        if self.modules[idx(m)].foreign {
            // Decided already (in the dependency, or an enum's variants): read, never waited
            // on. A reader gone since the module was made is unknown, never "not there".
            let of = self.modules[idx(m)].key;
            let answer = if of.crate_prefix() == self.krate.prefix() {
                self.enums.map(|e| e.variant(of, ns, name))
            } else {
                self.stats.dep_reads += 1;
                self.deps.map(|d| d.name_in(of, ns, name))
            };
            let value = answer.map_or(Value::Outside, DepAnswer::value);
            self.cells.push(Cell { module: m, ns, name, layer, queued: false, value: Some(value), waiters: GuardedVec::new_in(self.alloc), waiting_on: None });
            self.cell_ids.insert(key, id);
            self.stats.cells += 1;
            self.stats.decisions += 1;
            return id;
        }
        self.cells.push(Cell { module: m, ns, name, layer, queued: false, value: None, waiters: GuardedVec::new_in(self.alloc), waiting_on: None });
        self.cell_ids.insert(key, id);
        if layer == Layer::Globs {
            self.modules[idx(m)].glob_cells.push(id);
        }
        self.enqueue_cell(id);
        self.stats.cells += 1;
        id
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn enqueue_cell(&mut self, c: CellId) {
        let cell = &mut self.cells[c];
        if !cell.queued {
            cell.queued = true;
            self.cell_queue.push(c);
        }
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn pop_cell(&mut self) -> Option<CellId> {
        let c = *self.cell_queue.get(self.cell_queue_head)?;
        self.cell_queue_head += 1;
        if self.cell_queue_head == self.cell_queue.len() {
            self.cell_queue.clear();
            self.cell_queue_head = 0;
        }
        self.cells[c].queued = false;
        Some(c)
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn cell_queue_len(&self) -> usize {
        self.cell_queue.len() - self.cell_queue_head
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn cell_queue_is_empty(&self) -> bool {
        self.cell_queue_head == self.cell_queue.len()
    }

    #[blaze::max_complexity(O(N))]
    pub(super) fn clear_cell_queue(&mut self) {
        for &c in self.cell_queue.iter().skip(self.cell_queue_head) {
            self.cells[c].queued = false;
        }
        self.cell_queue.clear();
        self.cell_queue_head = 0;
    }

    fn decide(&mut self, c: CellId, v: Value) {
        let cell = &mut self.cells[c];
        #[cfg(test)]
        debug_assert!(cell.value.is_none(), "a cell is decided once");
        cell.value = Some(v);
        cell.waiting_on = None;
        self.stats.decisions += 1;
        let waiters = core::mem::replace(&mut cell.waiters, GuardedVec::new_in(self.alloc));
        for w in waiters.iter() {
            self.wake(*w);
        }
    }

    fn wake(&mut self, n: Node) {
        self.stats.wakes += 1;
        match n {
            Node::Cell(c) => {
                self.enqueue_cell(c);
            }
            Node::Item(i) => {
                self.enqueue_item(i);
            }
        }
    }

    /// `c` waits on `on`: one waiter record, unless it already waits there.
    fn cell_waits(&mut self, c: CellId, on: Node) {
        // A Globs cell with globs pending is woken by its module, not by a waiter record.
        if self.cells[c].waiting_on == Some(on) || on == Node::Cell(c) {
            return;
        }
        self.cells[c].waiting_on = Some(on);
        self.stats.waiters += 1;
        match on {
            Node::Cell(d) => self.cells[d].waiters.push(Node::Cell(c)),
            Node::Item(i) => self.items[idx(i)].waiters.push(Node::Cell(c)),
        }
    }

    /// One try at deciding `c` from its inputs.
    fn step_cell(&mut self, c: CellId) {
        if self.cells[c].value.is_some() {
            return;
        }
        match self.cell_value(c, None, Skip::No) {
            Step::Done(v) => self.decide(c, v),
            Step::Wait(on) => self.cell_waits(c, on),
        }
    }

    /// `c`'s value from its inputs; `guess` gives the current value of the cells of a cycle.
    /// `skip`: a call reading its own module's `Globs` layer, whose own growth it does not wait
    /// on (the asker never waits on itself); the value is then that call's view, never kept.
    fn cell_value(&mut self, c: CellId, guess: Option<&Guess<'a>>, skip: Skip) -> Step<Value> {
        let Cell { module: m, ns, name, layer, .. } = self.cells[c];
        match layer {
            Layer::Full => {
                if self.plant == CellPlant::GlobsShadowExplicit {
                    let g = self.cell(m, ns, name, Layer::Globs);
                    match self.current(g, guess) {
                        Some(v @ (Value::Found(..) | Value::Ambiguous(..) | Value::Outside)) => return Step::Done(v),
                        Some(Value::NotFound) => {}
                        None => return Step::Wait(Node::Cell(g)),
                    }
                }
                match self.own_value(m, ns, name, guess) {
                    Step::Done(Some(v)) => return Step::Done(v),
                    Step::Done(None) => {}
                    Step::Wait(on) => return Step::Wait(on),
                }
                let g = self.cell(m, ns, name, Layer::Globs);
                match self.current(g, guess) {
                    Some(v) => Step::Done(v),
                    None => Step::Wait(Node::Cell(g)),
                }
            }
            Layer::Globs => self.globs_value(c, guess, skip),
        }
    }

    /// The half of `m`'s `Full` cell of `name` its own text decides: an item or `mod` it
    /// declares, else what its named imports of the name bind; `None` when neither binds it (the
    /// cell is then its `Globs` layer). This is the binding cell a group record defines (groups.rs).
    pub(super) fn own_value(&mut self, m: ModId, ns: Namespace, name: N, guess: Option<&Guess<'a>>) -> Step<Option<Value>> {
                if let Some(&(def, vis, ..)) = self.modules[idx(m)].explicit.get(&(ns, name)) {
                    return Step::Done(Some(Value::Found(def, vis)));
                }
                let mut found = None;
                let mut outside = false;
                if let Some(named) = self.modules[idx(m)].named.get(&name) {
                    for &i in named.iter() {
                        let o = match (self.items[idx(i)].outcome, guess.and_then(|g| g.items.get(&i))) {
                            (Some(o), _) => Some(o),
                            // A member of the group: its guess, absent while at the bottom.
                            (None, Some(&o)) => o,
                            (None, None) => return Step::Wait(Node::Item(i)),
                        };
                        match o {
                            None => {}
                            Some(Outcome::Named(b)) => {
                                if found.is_none() {
                                    found = b[ns_at(ns)];
                                }
                            }
                            Some(Outcome::Outside) if ns == Namespace::Macros && self.items[idx(i)].of_enum => {}
                            Some(Outcome::Outside) => outside = self.plant != CellPlant::OutsideIsNotFound,
                            Some(_) => {}
                        }
                    }
                }
                if let Some((def, vis)) = found {
                    return Step::Done(Some(Value::Found(def, vis)));
                }
                Step::Done(outside.then_some(Value::Outside))
    }

    /// `c`'s value, a `Globs` cell: what `m`'s glob imports bring (see [`Cells::cell_value`]).
    fn globs_value(&mut self, c: CellId, guess: Option<&Guess<'a>>, skip: Skip) -> Step<Value> {
        match self.globs_value_from(c, guess, skip) {
            Step::Done((v, _)) => Step::Done(v),
            Step::Wait(n) => Step::Wait(n),
        }
    }

    /// [`Cells::globs_value`] together with whether `m` is a block module with a lexical glob
    /// ([`Cells::lexical_glob`]) and no non-lexical glob of `m` contributed `name` in `ns`.
    fn globs_value_from(&mut self, c: CellId, guess: Option<&Guess<'a>>, skip: Skip) -> Step<(Value, bool)> {
        let Cell { module: m, ns, name, .. } = self.cells[c];
        if self.modules[idx(m)].globs_pending > 0 && guess.is_none() {
            if skip != Skip::No {
                // A call's view waits on one pending glob, which wakes it.
                for &g in self.modules[idx(m)].glob_items.iter() {
                    if self.items[idx(g)].outcome.is_none() {
                        return Step::Wait(Node::Item(g));
                    }
                }
            }
            // Woken again when a glob of the module is decided.
            return Step::Wait(Node::Cell(c));
        }
        // The glob edges by use index: the resolved ones, and under a guess the group's
        // pending globs as guessed (one at the bottom brings nothing yet).
        let mut edges = core::mem::replace(&mut self.scratch.edges, GuardedVec::new_in(self.alloc));
        edges.clear();
        let res = self.globs_value_with(c, m, ns, name, guess, skip, &mut edges);
        self.scratch.edges = edges;
        res
    }

    fn globs_value_with(
        &mut self,
        _c: CellId,
        m: ModId,
        ns: Namespace,
        name: N,
        guess: Option<&Guess<'a>>,
        skip: Skip,
        edges: &mut GuardedVec<'a, (ModId, Visibility, bool)>,
    ) -> Step<(Value, bool)> {
                let has_lexical = self.anonymous(m) && self.modules[idx(m)].glob_items.iter().any(|&g| self.lexical_glob(g));
                {
                    let module = &self.modules[idx(m)];
                    let (mut r, mut p) = (module.edges.iter().peekable(), module.glob_items.iter().peekable());
                    loop {
                        let next_r = r.peek().map(|e| *e.0);
                        let next_p = p.peek().map(|i| self.items[idx(**i)].index);
                        match (next_r, next_p) {
                            (None, None) => break,
                            (Some(k), q) if q.map_or(true, |q| k < q) => {
                                if let Some((&idx, &x)) = r.next() {
                                    edges.push((x.0, x.1, has_lexical && idx == 0));
                                }
                            }
                            (Some(_), _) | (None, Some(_)) => {
                                let Some(&i) = p.next() else { break };
                                let it = &self.items[idx(i)];
                                if it.outcome.is_some() {
                                    continue; // its edge, if any, is in `edges`
                                }
                                match guess.map(|g| g.items.get(&i)) {
                                    Some(Some(Some(Outcome::Glob(src)))) => {
                                        if let Some(&s) = self.by_key.get(src) {
                                            let vis = match it.clamp {
                                                Some(c) if self.plant != CellPlant::EnumGlobNotClamped => self.narrower(it.vis, c, m),
                                                Some(_) | None => it.vis,
                                            };
                                            edges.push((s, vis, has_lexical && it.index == 0));
                                        }
                                    }
                                    Some(Some(_)) => {}
                                    // The weak view: a glob not resolved yet brings nothing now.
                                    Some(None) if skip == Skip::Weak => {}
                                    // A pending glob outside the group: an input not decided.
                                    Some(None) => return Step::Wait(Node::Item(i)),
                                    None => {}
                                }
                            }
                        }
                    }
                }
                // Every source cell is made first, so the quiet point sees each input of this
                // cell (one left unmade would hide a source from a cycle's fixed point).
                let mut waits_on = None;
                for &(src, _, _) in edges.iter() {
                    let s = self.cell(src, ns, name, Layer::Full);
                    if waits_on.is_none() && self.current(s, guess).is_none() {
                        waits_on = Some(s);
                    }
                }
                if let Some(s) = waits_on {
                    return Step::Wait(Node::Cell(s));
                }
                let mut acc: Option<Value> = None;
                // A glob of the module whose path stage 1 does not follow brings what is unknown:
                // decided so, or (a member of the group) guessed so, as its edge is read above.
                let mut outside = false;
                let mut non_lexical = false;
                for &g in self.modules[idx(m)].glob_items.iter() {
                    let it = &self.items[idx(g)];
                    let o = it.outcome.or_else(|| guess.and_then(|gs| gs.items.get(&g).copied().flatten()));
                    if o == Some(Outcome::Outside) && !(ns == Namespace::Macros && it.of_enum) {
                        outside = true;
                        if !(has_lexical && it.index == 0) {
                            non_lexical = true;
                        }
                    }
                }
                for &(src, evis, is_lex) in edges.iter() {
                    let s = self.cell(src, ns, name, Layer::Full);
                    let v = self.current(s, guess).unwrap_or(Value::NotFound);
                    let (def, vis, amb) = match v {
                        Value::NotFound => continue,
                        Value::Outside => {
                            outside = true;
                            if !is_lex {
                                non_lexical = true;
                            }
                            continue;
                        }
                        Value::Found(d, v) => (d, v, false),
                        Value::Ambiguous(d, v) => (d, v, true),
                    };
                    if !self.visible(vis, m) && self.plant != CellPlant::GlobLeaksPrivate {
                        continue;
                    }
                    if !is_lex {
                        non_lexical = true;
                    }
                    let vis = self.narrower(evis, vis, m);
                    if self.plant == CellPlant::FirstGlobWins && acc.is_some() {
                        continue;
                    }
                    acc = Some(match acc {
                        None | Some(Value::NotFound | Value::Outside) => if amb { Value::Ambiguous(def, vis) } else { Value::Found(def, vis) },
                        Some(Value::Found(d, v)) if d == def => {
                            let w = self.wider(v, vis, m);
                            if amb { Value::Ambiguous(d, w) } else { Value::Found(d, w) }
                        }
                        Some(Value::Ambiguous(d, v)) if d == def => Value::Ambiguous(d, self.wider(v, vis, m)),
                        // As in blaze_surface::merge, keep the visibility paired with
                        // the chosen definition regardless of the order of glob edges.
                        Some(Value::Found(d, v) | Value::Ambiguous(d, v)) => {
                            if d < def { Value::Ambiguous(d, v) } else { Value::Ambiguous(def, vis) }
                        }
                    });
                }
                // Growth: a call of the module not expanded yet may still write the name, always
                // outside the macro namespace, and in it while the globs bring nothing (the
                // reference's wait relation). Under a guess a call of the group adds nothing.
                let brought = matches!(acc, Some(Value::Found(..) | Value::Ambiguous(..)));
                if self.plant != CellPlant::CallsNoGrowth && !(ns == Namespace::Macros && brought) {
                    for &j in self.modules[idx(m)].growth_candidates() {
                        if skip == Skip::Call(j) || matches!(skip, Skip::Growth | Skip::Weak) || self.items[idx(j)].grown || guess.map_or(false, |g| g.items.contains_key(&j)) {
                            continue;
                        }
                        return Step::Wait(Node::Item(j));
                    }
                }
                // An unread glob may introduce a second definition or widen a binding.
                let value = if outside { Value::Outside } else { acc.unwrap_or(Value::NotFound) };
                Step::Done((value, has_lexical && !non_lexical))
    }

    /// A cell's value: decided, or a member's guess (the bottom is not found); `None` while it is
    /// undecided and outside the group.
    fn current(&self, c: CellId, guess: Option<&Guess<'a>>) -> Option<Value> {
        match self.cells[c].value {
            Some(v) => Some(v),
            None => guess.and_then(|g| g.cells.get(&c)).map(|v| v.unwrap_or(Value::NotFound)),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Items.

    /// A final read of a cell by item `i`.
    /// Under a guess (a group's fixed point) nothing is decided: the read takes the guess.
    fn read(&mut self, m: ModId, ns: Namespace, name: N, layer: Layer, guess: Option<&Guess<'a>>) -> Read {
        let c = self.cell(m, ns, name, layer);
        if guess.is_none() {
            // A new cell is tried at once, so a read of a decidable cell does not wait.
            self.drain_cells();
        }
        match self.current(c, guess) {
            Some(v) => Read::Ready(v),
            None => Read::Wait(c),
        }
    }

    /// Runs item `i` from the top.
    fn eval(&mut self, i: ItemId, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) {
        if self.items[idx(i)].outcome.is_some() {
            return;
        }
        self.items[idx(i)].evaluations += 1;
        self.stats.evaluations += 1;
        let ev = self.items[idx(i)].evaluations;
        if ev > self.stats.max_evaluations {
            self.stats.max_evaluations = ev;
        }
        self.items[idx(i)].waits.clear();
        self.textual_wait = None;
        match self.try_item(i, None, Hold::Undecided) {
            Step::Done(o) => {
                self.textual_wait = None;
                self.settle_with(i, o, transparent);
            }
            Step::Wait(_) => {
                let textual_wait = self.textual_wait.take();
                let waits = core::mem::replace(&mut self.items[idx(i)].waits, GuardedVec::new_in(self.alloc));
                for &w in waits.iter() {
                    self.stats.waiters += 1;
                    match w {
                        Node::Cell(c) => {
                            if let Some(cell) = self.cells.get_mut(c) {
                                cell.waiters.push(Node::Item(i));
                            }
                        }
                        Node::Item(j) if textual_wait == Some(j) => {
                            if let Some(item) = usize::try_from(j).ok().and_then(|ix| self.items.get_mut(ix)) {
                                item.textual_waiters.push(Node::Item(i));
                            }
                        }
                        Node::Item(j) => {
                            if let Some(item) = usize::try_from(j).ok().and_then(|ix| self.items.get_mut(ix)) {
                                item.waiters.push(Node::Item(i));
                            }
                        }
                    }
                }
                self.items[idx(i)].waits = waits;
            }
        }
    }

    /// Item `i`'s answer from its reads; `hold`: what holds a plain first segment's lookup.
    fn try_item(&mut self, i: ItemId, guess: Option<&Guess<'a>>, hold: Hold) -> Step<Outcome> {
        // A proc-macro crate's harness: no path to read, its expansion its own input.
        let Some(item) = self.items.get(idx(i)) else { return Step::Done(Outcome::Failed(Unresolved::NotFound)) };
        if item.harness_call {
            return Step::Done(Outcome::Called(PROC_MACRO_HARNESS));
        }
        let (m, kind, glob, binds, ivis) = (item.module, item.kind, item.glob, item.binds, item.vis);
        // Reference `items.use.path.edition2018`: "In the 2015 edition, `use` paths are relative
        // to the crate root." and "The 2015 edition does not allow use declarations to reference
        // the extern prelude." So a 2015 import's plain path is `crate::path`: no lexical first
        // segment, no outer scope. A macro call's path stays lexical in every edition.
        let kind = if kind == PathKind::Plain && self.edition == Edition::E2015 && item.call.is_none() && self.plant != CellPlant::Use2015Lexical {
            PathKind::Crate
        } else {
            kind
        };
        // An attribute on an item whose attributes after a derive may take it is first answered
        // by them (rustc's `take_first_attr`, attr-bang-kind-2): once one took the item, every
        // later call on it is that macro's input (inert, never resolved); the keep call is called
        // when none did, its expansion the item itself ([`KEEP_ITEM`]).
        if let Some(at) = item.call.filter(|at| at.shape == CallShape::Attr) {
            match self.item_fate(i, at, guess) {
                Step::Done(Fate::Open) => {}
                Step::Done(Fate::Taken) => return Step::Done(Outcome::Inert),
                Step::Done(Fate::Kept) => return Step::Done(Outcome::Called(KEEP_ITEM)),
                // Only under a group's guess: an answer no stall picks (`stall_with_calls`
                // picks `Called`, `Inert` and `Outside`), so the call waits for the real one.
                Step::Done(Fate::Undecided) => return Step::Done(Outcome::Failed(Unresolved::NotFound)),
                Step::Wait(n) => {
                    self.items[idx(i)].waits.push(n);
                    return Step::Wait(n);
                }
            }
        }
        // A derive's helper (the Reference, "Procedural Macros", "Derive macro helper
        // attributes"): a one-segment attribute after a derive on its item, named in that
        // derive's helpers, is inert. The innermost scope of an attribute (rustc's
        // `Scope::DeriveHelpers`), so read before the textual scope.
        let item = &self.items[idx(i)];
        let plain_call = if let (PathKind::Plain, Some(at), [name]) = (kind, item.call, item.segments.as_slice()) {
            Some((at, *name))
        } else {
            None
        };
        if let Some((at, name)) = plain_call.filter(|(at, _)| at.shape == CallShape::Attr) {
            match self.derive_helper(i, at, name, guess) {
                Step::Done(true) => return Step::Done(Outcome::Inert),
                Step::Done(false) => {}
                Step::Wait(n) => {
                    self.items[idx(i)].waits.push(n);
                    return Step::Wait(n);
                }
            }
        }
        if let Some((at, name)) = plain_call.filter(|_| self.plant != CellPlant::NoTextualScope) {
            // A one-segment call looks in the textual scope first (Reference `macros.by-example.scope`).
            match self.textual(at.frag, at.pos, name, Some(at.shape), guess) {
                // An attribute `macro_rules!` named like a built-in attribute: the textual scope
                // is nearer than the built-in attribute scope, and the two are ambiguous.
                Step::Done(Some(_)) if self.builtin_attr(at, name) => {
                    return Step::Done(Outcome::Failed(Unresolved::Ambiguous(AmbiguityKind::BuiltinAttr)));
                }
                Step::Done(Some(def)) => return Step::Done(self.called(i, at, def)),
                Step::Done(None) => {}
                Step::Wait(n) => {
                    self.items[idx(i)].waits.push(n);
                    return Step::Wait(n);
                }
            }
        }
        let Some(item) = self.items.get_mut(idx(i)) else { return Step::Done(Outcome::Failed(Unresolved::NotFound)) };
        item.clamp = None;
        item.seg = 0;
        // Lower::reject_wildcard preserves the forbidden star as the final
        // segment of a non-binding import. Fail it before resolving the prefix
        // so an unavailable dependency cannot turn it into Outcome::Outside.
        if binds.is_none() && !glob && item.call.is_none()
            && item.segments.last().is_some_and(|name| name.as_ref() == "*")
        {
            let last = item.segments.len().saturating_sub(1);
            let Ok(segment) = u32::try_from(last) else { return self.unfollowed(i, Unfollowed::Through) };
            item.seg = segment;
            return Step::Done(Outcome::Failed(Unresolved::NotFound));
        }
        // The first segment the walk reads (`::dep` reads its crate from the extern prelude).
        let mut first = 0;
        let mut cur = match kind {
            PathKind::Crate => self.root,
            // A block's lexical glob reaches the scope around the block ([`Cells::lexical_glob`]).
            PathKind::Super(1) if self.lexical_glob(i) => match self.modules[idx(m)].parent {
                Some(p) => p,
                None => return Step::Done(Outcome::Failed(Unresolved::NoParent)),
            },
            // A written `self` or `super` passes over blocks' modules ([`Cells::up`]).
            PathKind::SelfMod => self.normal(m),
            PathKind::Super(n) => match self.up(m, n) {
                Some(p) => p,
                None => return Step::Done(Outcome::Failed(Unresolved::NoParent)),
            },
            PathKind::Plain => m,
            // `$crate` names the crate the macro was defined in (Reference `macro.decl.hygiene`).
            PathKind::DollarCrate(k) if k == self.krate || self.plant == CellPlant::DollarCrateIsRoot => self.root,
            PathKind::DollarCrate(k) => match self.deps.and_then(|d| d.crate_root(k)) {
                Some(r) => match self.module_at(r) {
                    Some(r) => r,
                    None => return self.unfollowed(i, Unfollowed::CrateUnread),
                },
                None => {
                    self.stats.dep_absent += 1;
                    return self.unfollowed(i, Unfollowed::DollarCrateUnknown);
                }
            },
            // `::name` from 2018 on: `name` is a crate of the extern prelude (Reference
            // `paths.qualifiers.global-root`); in 2015 the crate root.
            PathKind::Abs if self.edition == Edition::E2015 => self.root,
            PathKind::Abs => {
                let len = self.items[idx(i)].segments.len();
                let Some(&s) = self.items[idx(i)].segments.first() else {
                    return Step::Done(Outcome::Failed(Unresolved::NotFound));
                };
                let named = match self.outer.externs.binary_search_by(|e| e.0.cmp(&s)) {
                    Ok(k) => self.outer.externs.get(k).map(|e| e.1),
                    Err(_) => self.outer.added.get(&s).copied(),
                };
                let Some(named) = named else {
                    // A root call may still write `extern crate .. as s;` (R8).
                    if let Some(j) = self.growing(self.root, i, guess) {
                        self.items[idx(i)].waits.push(Node::Item(j));
                        return Step::Wait(Node::Item(j));
                    }
                    return Step::Done(Outcome::Failed(Unresolved::NotFound));
                };
                if len < 2 && !glob {
                    // `use ::name;` / `use ::name as n;`: the crate itself, bound in the type
                    // namespace at the import's own visibility (Reference
                    // `paths.qualifiers.global-root.intro`: "Paths starting with `::` are
                    // considered to be global paths where the segments of the path start being
                    // resolved from a place which differs based on edition"; from 2018 on "they
                    // must be followed by the name of a crate"; `names.preludes.extern`: the
                    // extern prelude's names are the crates themselves).
                    if self.items[idx(i)].call.is_some() || self.plant == CellPlant::CrateAloneUnknown {
                        return self.unfollowed(i, Unfollowed::CrateAlone);
                    }
                    return Step::Done(Outcome::Named([Some((Def::module(named), ivis)), None, None]));
                }
                first = 1;
                match self.module_at(named) {
                    Some(r) => r,
                    None => return self.unfollowed(i, Unfollowed::CrateUnread),
                }
            }
        };
        let len = self.items[idx(i)].segments.len();
        // `use crate as name;` (and `$crate` alone): the path names the crate root itself, a
        // module, bound in the type namespace at the import's visibility (serde's `pub use
        // crate as serde;`, read by its derives' `use serde::private::serde as _serde;`).
        if len == 0 && !glob && self.items[idx(i)].call.is_none() && matches!(kind, PathKind::Crate | PathKind::DollarCrate(_)) && self.plant != CellPlant::CrateRootImportFails {
            return Step::Done(Outcome::Named([Some((Def::module(self.modules[idx(cur)].key), ivis)), None, None]));
        }
        let steps = if glob { len } else { len.saturating_sub(1) };
        // read_fragment checked that every path length fits the segment field.
        let Ok(steps) = u32::try_from(steps) else { return self.unfollowed(i, Unfollowed::Through) };
        for k in first..steps {
            let Some(&s) = self.items[idx(i)].segments.get(idx(k)) else {
                return self.unfollowed(i, Unfollowed::Through);
            };
            self.items[idx(i)].seg = k;
            // The kind of an ambiguity `first_segment` answers (`GlobVsOuter` where a glob's
            // candidate meets a different outer one); every other ambiguity here is two globs'.
            let mut amb_kind = AmbiguityKind::GlobVsGlob;
            let v = if kind == PathKind::Plain && k == 0 {
                match self.first_segment(m, Namespace::Types, s, i, guess, hold, &mut amb_kind) {
                    Step::Done(v) => v,
                    Step::Wait(n) => {
                        self.items[idx(i)].waits.push(n);
                        return Step::Wait(n);
                    }
                }
            } else {
                match self.read(cur, Namespace::Types, s, Layer::Full, guess) {
                    Read::Ready(v) => v,
                    Read::Wait(c) => {
                        self.items[idx(i)].waits.push(Node::Cell(c));
                        return Step::Wait(Node::Cell(c));
                    }
                }
            };
            match v {
                Value::Outside => return self.unfollowed(i, Unfollowed::Through),
                Value::NotFound => return Step::Done(Outcome::Failed(Unresolved::NotFound)),
                Value::Found(_, vis) | Value::Ambiguous(_, vis) if !self.visible(vis, m) => {
                    return Step::Done(Outcome::Failed(Unresolved::Private));
                }
                Value::Ambiguous(..) => return Step::Done(Outcome::Failed(Unresolved::Ambiguous(amb_kind))),
                Value::Found(def, alias_vis) if def.kind == DefKind::Enum => {
                    // Prefix access was checked above. A dependency's enum can only have
                    // crossed the crate boundary if public, even through a private alias here.
                    let bound = if def.key.crate_prefix() == self.krate.prefix() {
                        // Every loaded declaration is indexed. A partial solve can read
                        // an alias from a finished scope without loading its declaring
                        // module. Use that binding's bound only for this path.
                        self.enum_vis.get(&def.key).copied().or_else(|| self.outside.map(|_| alias_vis))
                    } else {
                        Some(Visibility::Public)
                    };
                    let (Some(e), Some(vis)) = (self.enum_at(def.key), bound) else {
                        // Without the declaration or variants only types and values are unknown.
                        self.items[idx(i)].of_enum = self.plant != CellPlant::EnumHidesMacros;
                        return self.unfollowed(i, Unfollowed::Enum);
                    };
                    cur = e;
                    self.items[idx(i)].clamp = Some(vis);
                }
                Value::Found(def, _) if def.kind != DefKind::Module => {
                    return Step::Done(Outcome::Failed(Unresolved::NotAModule));
                }
                Value::Found(def, _) => match self.module_at(def.key) {
                    Some(next) => cur = next,
                    None => return self.unfollowed(i, Unfollowed::ModuleUnread),
                },
            }
        }
        if glob {
            if cur == m {
                return Step::Done(Outcome::Failed(Unresolved::NotFound));
            }
            return Step::Done(Outcome::Glob(self.modules[idx(cur)].key));
        }
        self.items[idx(i)].seg = steps;
        let Some(&leaf) = self.items[idx(i)].segments.last() else {
            return Step::Done(Outcome::Failed(Unresolved::NotFound));
        };
        if let Some(at) = self.items[idx(i)].call {
            // The path-based scope of a call: the leaf in the macro namespace. In its own module
            // the call reads its own view, which does not wait on its own growth.
            let mut amb_kind = AmbiguityKind::GlobVsGlob;
            let v = if kind == PathKind::Plain && len == 1 {
                // A one-segment call the textual scope missed: lexically, R6.
                self.first_segment(m, Namespace::Macros, leaf, i, guess, hold, &mut amb_kind)
            } else if cur == m {
                match self.own_view(m, Namespace::Macros, leaf, i, Skip::Call(i), guess) {
                    Step::Done((v, _)) => Step::Done(v),
                    Step::Wait(n) => Step::Wait(n),
                }
            } else {
                match self.read(cur, Namespace::Macros, leaf, Layer::Full, guess) {
                    Read::Ready(v) => Step::Done(v),
                    Read::Wait(c) => Step::Wait(Node::Cell(c)),
                }
            };
            // A built-in attribute's name (`outer_of`'s built-in attribute scope): the built-in
            // attribute, inert, when no nearer scope binds an attribute macro of the name; else
            // the nearer one and the built-in are ambiguous (E0659, rustc's
            // `AmbiguityKind::BuiltinAttr`: "built-in attribute vs any other name").
            if kind == PathKind::Plain && len == 1 && self.builtin_attr(at, leaf) {
                if let Step::Done(found) = &v {
                    match *found {
                        Value::Found(d, _) if d == BUILTIN_ATTR => return Step::Done(Outcome::Inert),
                        Value::Found(..) | Value::Ambiguous(..) => {
                            return Step::Done(Outcome::Failed(Unresolved::Ambiguous(AmbiguityKind::BuiltinAttr)));
                        }
                        Value::NotFound | Value::Outside => {}
                    }
                }
            }
            return match v {
                Step::Wait(n) => {
                    self.items[idx(i)].waits.push(n);
                    Step::Wait(n)
                }
                Step::Done(Value::Outside) => self.unfollowed(i, Unfollowed::Leaf),
                Step::Done(Value::NotFound) => Step::Done(Outcome::Failed(Unresolved::NotFound)),
                Step::Done(Value::Found(_, vis) | Value::Ambiguous(_, vis)) if !self.visible(vis, m) => {
                    Step::Done(Outcome::Failed(Unresolved::Private))
                }
                Step::Done(Value::Ambiguous(..)) => Step::Done(Outcome::Failed(Unresolved::Ambiguous(amb_kind))),
                Step::Done(Value::Found(def, _)) => Step::Done(self.called(i, at, def)),
            };
        }
        // An import never justifies itself: of its own name in its own module it reads the globs.
        let layer = if cur == m && binds == Some(leaf) { Layer::Globs } else { Layer::Full };
        let mut out = [None; 3];
        let (mut found, mut hidden, mut amb, mut wait, mut outside) = (false, false, false, None, false);
        let mut amb_kind = AmbiguityKind::GlobVsGlob;
        let lexical = kind == PathKind::Plain && len == 1;
        let mut textual_open = false;
        let types_only = self.items[idx(i)].types_only;
        for ns in NAMESPACES {
            if types_only && ns != Namespace::Types {
                continue;
            }
            let r = if lexical {
                // `use name;` in the macro namespace reads the textual scope at the import
                // first (Reference `macro.decl.scope.path.reexport`: "Macros can be re-exported
                // to give them path-based scope from a module other than the crate root.",
                // its example `macro_rules! m { .. } pub(crate) use m;` "from within `m`'s
                // textual scope"). The binding's own visibility is the macro's (Reference
                // `macro.decl.scope.path-based.visibility`: "Macros have an implicit visibility
                // of `pub(crate)`. `#[macro_export]` changes the implicit visibility to `pub`.").
                let tex = if ns == Namespace::Macros && self.plant != CellPlant::NoTextualImport {
                    let (frag, pos) = (self.items[idx(i)].at, self.items[idx(i)].pos);
                    match self.textual(frag, pos, leaf, None, guess) {
                        Step::Done(d) => d,
                        Step::Wait(n) => {
                            self.items[idx(i)].waits.push(n);
                            wait = wait.or(Some(n));
                            continue;
                        }
                    }
                } else {
                    None
                };
                if self.plant == CellPlant::NoTextualImport && ns == Namespace::Macros && self.has_rules(m, leaf) {
                    textual_open = true;
                }
                match tex {
                    Some(def) => {
                        self.fill_pending(self.root);
                        let exported = self.modules[idx(self.root)].explicit.get(&(Namespace::Macros, leaf)).map_or(false, |e| e.0 == def && e.2 == Origin::MacroExport);
                        Read::Ready(Value::Found(def, if exported { Visibility::Public } else { Visibility::Crate(self.krate) }))
                    }
                    // Else the leaf is a first segment (R6-R8), in each namespace.
                    None => match self.first_segment(m, ns, leaf, i, guess, hold, &mut amb_kind) {
                        Step::Done(v) => Read::Ready(v),
                        Step::Wait(n) => {
                            self.items[idx(i)].waits.push(n);
                            wait = wait.or(Some(n));
                            continue;
                        }
                    },
                }
            } else {
                self.read(cur, ns, leaf, layer, guess)
            };
            match r {
                Read::Wait(c) => {
                    self.items[idx(i)].waits.push(Node::Cell(c));
                    wait = wait.or(Some(Node::Cell(c)));
                }
                Read::Ready(Value::NotFound) => {}
                Read::Ready(Value::Outside) => outside = true,
                Read::Ready(Value::Found(_, vis) | Value::Ambiguous(_, vis)) if !self.visible(vis, m) => hidden = true,
                Read::Ready(Value::Ambiguous(..)) => amb = true,
                Read::Ready(Value::Found(def, vis)) => {
                    found = true;
                    // A binding of an `extern crate` item is re-exported at the `use`'s own
                    // visibility (rustc's `Resolver::import`: `pub use core as core_;` over the
                    // private injected `extern crate core;` is a public re-export, a lint at most).
                    let through = if lexical { m } else { cur };
                    // Only a fully public `use` (rustc's hack tests `import.vis.is_public()`):
                    // a narrower one keeps the binding's own visibility.
                    let of_extern = ns == Namespace::Types
                        && ivis == Visibility::Public
                        && self.plant != CellPlant::ExternReexportNarrowed
                        && self.modules[idx(through)].explicit.get(&(ns, leaf)).map_or(false, |e| e.0 == def && e.2 == Origin::ExternCrate);
                    let mut effective = if of_extern { ivis } else { self.narrower(ivis, vis, m) };
                    if let Some(bound) = self.items[idx(i)].clamp {
                        effective = self.narrower(effective, bound, m);
                    }
                    out[ns_at(ns)] = Some((def, effective));
                }
            }
        }
        if amb {
            // An ambiguous namespace fails the import at once (R2, R7 by its kind).
            return Step::Done(Outcome::Failed(Unresolved::Ambiguous(amb_kind)));
        }
        if let Some(w) = wait {
            return Step::Wait(w);
        }
        // A namespace this core cannot answer leaves the whole import unknown.
        if outside || textual_open {
            return self.unfollowed(i, if outside { Unfollowed::Leaf } else { Unfollowed::TextualImport });
        }
        Step::Done(if found {
            Outcome::Named(out)
        } else if hidden {
            Outcome::Failed(Unresolved::Private)
        } else {
            Outcome::Failed(Unresolved::NotFound)
        })
    }

    /// Item `i` is unknown here, and why, by name.
    fn unfollowed(&mut self, i: ItemId, why: Unfollowed) -> Step<Outcome> {
        self.items[idx(i)].why = Some(why);
        Step::Done(Outcome::Outside)
    }

    /// `name!` in the macro namespace of `m`, read by `m`'s own call `me`: the cell when decided,
    /// else the cell's rule with `me`'s own growth left out (not kept: it is `me`'s view alone).
    /// Module `m`'s own view of `name` in `ns` for item `me`, leaving `skip` out of its growth:
    /// an item or `mod`, else a named import (a pending one is waited for, R7), else the globs.
    /// With the view, where it came from: `Some(fragment)` for an item an expansion wrote,
    /// `Own` for the rest of `m`'s own bindings, `Glob` through a glob.
    fn own_view(&mut self, m: ModId, ns: Namespace, name: N, me: ItemId, skip: Skip, guess: Option<&Guess<'a>>) -> Step<(Value, From)> {
        let c = self.cell(m, ns, name, Layer::Full);
        let whole = matches!(skip, Skip::Growth | Skip::Weak);
        if !whole {
            if let Some(v) = self.current(c, guess) {
                return Step::Done((v, From::Own));
            }
        }
        if let Some(&(def, vis, ..)) = self.modules[idx(m)].explicit.get(&(ns, name)) {
            let from = self.written.get(&(m, ns, name)).map_or(From::Own, |&f| From::Wrote(f));
            return Step::Done((Value::Found(def, vis), from));
        }
        let (mut found, mut outside) = (None, false);
        let named = self.modules[idx(m)].named.get(&name);
        for &j in named.into_iter().flat_map(|ids| ids.iter()) {
            if j == me {
                continue; // an import never justifies itself
            }
            let o = match (self.items[idx(j)].outcome, guess.and_then(|g| g.items.get(&j))) {
                (Some(o), _) => Some(o),
                (None, Some(&o)) => o,
                (None, None) if skip == Skip::Weak && self.plant == CellPlant::StallPassesNamedImport => None,
                // A named import that may still bind the name holds every view of it, the
                // weak one too: what it binds shadows the globs' candidate and any outer one,
                // so nothing is selected before it is decided.
                (None, None) => return Step::Wait(Node::Item(j)),
            };
            match o {
                Some(Outcome::Named(b)) if found.is_none() => found = b[ns_at(ns)],
                Some(Outcome::Outside) => outside = true,
                Some(Outcome::Named(_) | Outcome::Glob(_) | Outcome::Failed(_) | Outcome::Called(_) | Outcome::Inert) | None => {}
            }
        }
        if let Some((def, vis)) = found {
            return Step::Done((Value::Found(def, vis), From::Own));
        }
        if outside {
            return Step::Done((Value::Outside, From::Own));
        }
        let g = self.cell(m, ns, name, Layer::Globs);
        if !whole {
            if let Some(v) = self.current(g, guess) {
                return Step::Done((v, From::Glob));
            }
        }
        match self.globs_value_from(g, guess, skip) {
            Step::Done((v, true)) => Step::Done((v, From::LexicalGlob)),
            Step::Done((v, false)) => Step::Done((v, From::Glob)),
            Step::Wait(n) => Step::Wait(n),
        }
    }

    /// Module `m`'s own view of `name` in `ns` for the stalled call `me`, with every scope that
    /// is only weakly undecided taken as it is now ([`Hold::NamedImport`]): the undecided cells
    /// of `name` its globs reach through resolved glob imports are decided together, as their
    /// least fixed point, with no call's growth and no unresolved glob import adding anything.
    /// A pending named import of `name` in `m` or in a module those globs reach holds the view
    /// (`Step::Wait`): it may bind the name, and nothing is taken before it is decided.
    fn weak_view(&mut self, m: ModId, ns: Namespace, name: N, me: ItemId) -> Step<(Value, From)> {
        let cacheable = self.scratch.weak_cache.active && self.decide_log.is_none();
        if cacheable {
            if let Some(&hit) = self.scratch.weak_cache.views.get(&(m, ns, name)) {
                return hit;
            }
        }
        let mut w = core::mem::replace(&mut self.scratch.weak, WeakScratch::new_in(self.alloc));
        let res = match self.weak_guess_into(m, ns, name, me, &mut w) {
            Step::Done(()) => self.own_view(m, ns, name, me, Skip::Weak, Some(&w.view)),
            Step::Wait(n) => Step::Wait(n),
        };
        self.scratch.weak = w;
        if cacheable && self.weak_error.is_none() {
            self.scratch.weak_cache.views.insert((m, ns, name), res);
        }
        res
    }

    /// What `m`'s globs bring of `name` in `ns` now, by the weak view's rule.
    fn weak_globs(&mut self, m: ModId, ns: Namespace, name: N, me: ItemId) -> Step<Value> {
        let cacheable = self.scratch.weak_cache.active && self.decide_log.is_none();
        if cacheable {
            if let Some(&hit) = self.scratch.weak_cache.globs.get(&(m, ns, name)) {
                return hit;
            }
        }
        let mut w = core::mem::replace(&mut self.scratch.weak, WeakScratch::new_in(self.alloc));
        let res = match self.weak_guess_into(m, ns, name, me, &mut w) {
            Step::Done(()) => {
                let g = self.cell(m, ns, name, Layer::Globs);
                self.cell_value(g, Some(&w.view), Skip::Weak)
            }
            Step::Wait(n) => Step::Wait(n),
        };
        self.scratch.weak = w;
        if cacheable && self.weak_error.is_none() {
            self.scratch.weak_cache.globs.insert((m, ns, name), res);
        }
        res
    }

    /// The weak view's cells: every undecided cell of `name` in `ns` that `m`'s `Globs` cell
    /// reaches through resolved glob imports, each with its value at their least fixed point,
    /// computed inside the reusable scratch `w`.
    fn weak_guess_into(&mut self, m: ModId, ns: Namespace, name: N, me: ItemId, w: &mut WeakScratch<'a>) -> Step<()> {
        w.view.clear();
        w.todo.clear();
        w.srcs.clear();
        w.members.clear();
        w.todo.push(self.cell(m, ns, name, Layer::Globs));
        while let Some(c) = w.todo.pop() {
            if self.cells[c].value.is_some() || w.view.cells.insert(c, None).is_some() {
                continue;
            }
            w.members.push(c);
            let Cell { module, layer, .. } = self.cells[c];
            match layer {
                Layer::Full => w.todo.push(self.cell(module, ns, name, Layer::Globs)),
                Layer::Globs => {
                    w.srcs.clear();
                    w.srcs.extend(self.modules[idx(module)].edges.values().map(|x| x.0));
                    for &src in w.srcs.iter() {
                        w.todo.push(self.cell(src, ns, name, Layer::Full));
                    }
                }
            }
        }
        // Sorted by CellId for deterministic iteration order identical to ABTreeMap::keys().
        w.members.sort_unstable();
        // Each value only rises (as in `fixpoint`), so the rounds are bounded.
        let bound = w.members.len().saturating_mul(4).saturating_add(4);
        let mut rounds = 0;
        loop {
            let mut changed = false;
            for &c in w.members.iter() {
                let v = match self.cell_value(c, Some(&w.view), Skip::Weak) {
                    Step::Done(v) => Some(v).filter(|v| *v != Value::NotFound),
                    Step::Wait(on) => return Step::Wait(on),
                };
                if w.view.cells.insert(c, v) != Some(v) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
            rounds += 1;
            if rounds > bound {
                self.weak_error = Some(CellError::NoFixpoint { module: self.modules[idx(m)].key, cells: w.members.len() });
                return Step::Wait(Node::Item(me));
            }
        }
        Step::Done(())
    }

    /// The first call of `m` not grown yet that may still write (not `me`, not one of a group
    /// under a guess, where a call adds nothing).
    fn growing(&self, m: ModId, me: ItemId, guess: Option<&Guess<'a>>) -> Option<ItemId> {
        self.modules[idx(m)].growth_candidates().iter().copied().find(|&j| {
            j != me && !self.items[idx(j)].grown && !guess.map_or(false, |g| g.items.contains_key(&j))
        })
    }

    /// Compares two `(frag, pos)` locations within one module in canonical expanded source order
    /// without allocating.
    fn cmp_frag_pos(&self, mut a: (FragId, u32), mut b: (FragId, u32)) -> core::cmp::Ordering {
        if a.0 == b.0 {
            return a.1.cmp(&b.1);
        }
        let da = self.frags[idx(a.0)].depth;
        let db = self.frags[idx(b.0)].depth;
        let mut ca = da;
        let mut cb = db;
        while ca > cb {
            let Some(up) = usize::try_from(a.0).ok().and_then(|i| self.frags.get(i)).and_then(|fr| fr.up) else { break };
            a = up;
            ca -= 1;
        }
        while cb > ca {
            let Some(up) = usize::try_from(b.0).ok().and_then(|i| self.frags.get(i)).and_then(|fr| fr.up) else { break };
            b = up;
            cb -= 1;
        }
        while a.0 != b.0 {
            let (Some(ua), Some(ub)) = (
                usize::try_from(a.0).ok().and_then(|i| self.frags.get(i)).and_then(|fr| fr.up),
                usize::try_from(b.0).ok().and_then(|i| self.frags.get(i)).and_then(|fr| fr.up),
            ) else {
                break;
            };
            a = ua;
            b = ub;
        }
        a.1.cmp(&b.1).then_with(|| da.cmp(&db))
    }

    /// A growing crate-root call that must expand before `me` takes an outer macro candidate:
    /// - Outside the crate root (`m != self.root`): any growing crate-root call.
    /// - Inside the crate root (`m == self.root`): any growing crate-root call strictly earlier
    ///   in canonical expanded source order than `me`, so two root calls resolving via outer
    ///   macros expand in deterministic source order instead of mutually deadlocking in a weak
    ///   stall.
    fn growing_root_for(&self, m: ModId, me: ItemId, guess: Option<&Guess<'a>>) -> Option<ItemId> {
        if m != self.root {
            return self.growing(self.root, me, guess);
        }
        let me_pos = usize::try_from(me).ok().and_then(|i| self.items.get(i)).map(|it| (it.at, it.pos))?;
        let root_mod = usize::try_from(self.root).ok().and_then(|i| self.modules.get(i))?;
        root_mod.growth_candidates().iter().copied().find(|&j| {
            if j == me || guess.map_or(false, |g| g.items.contains_key(&j)) {
                return false;
            }
            let Some(it) = usize::try_from(j).ok().and_then(|ix| self.items.get(ix)) else {
                return false;
            };
            !it.grown && self.cmp_frag_pos((it.at, it.pos), me_pos) == core::cmp::Ordering::Less
        })
    }

    /// The outer candidate of `name` in `ns` (R6, R8): the extern prelude (types), the
    /// `#[macro_use]` prelude (macros), the standard prelude. `Some(Value::Outside)` when a scope
    /// of another crate this run cannot see may hold it. Built-in types are a type position's
    /// (R9), not a path's first segment.
    ///
    /// `sub`: a call's shape; a scope's candidate of the wrong sub-namespace is passed over
    /// ([`same_sub`]) and the walk goes on to the next scope.
    fn outer_of(&mut self, module: ModId, ns: Namespace, name: N, sub: Option<CallShape>, guess: Option<&Guess<'a>>) -> Step<Option<Value>> {
        let wrong = |v: Value| matches!(v, Value::Found(d, _) if sub.map_or(false, |s| !same_sub(d, s)));
        let implicit = !self.modules[idx(module)].no_implicit_prelude;
        if implicit && ns == Namespace::Types {
            if self.plant == CellPlant::R8MacroReplaces {
                if let Some(&k) = self.outer.added.get(&name) {
                    return Step::Done(Some(Value::Found(Def::module(k), Visibility::Public)));
                }
            }
            if let Ok(k) = self.outer.externs.binary_search_by(|e| e.0.cmp(&name)) {
                return Step::Done(Some(Value::Found(Def::module(self.outer.externs[k].1), Visibility::Public)));
            }
            if let Some(&k) = self.outer.added.get(&name) {
                return Step::Done(Some(Value::Found(Def::module(k), Visibility::Public)));
            }
        }
        if ns == Namespace::Macros && self.outer.macro_use && (implicit || self.edition == Edition::E2015) {
            // The `#[macro_use]` prelude: the macros each such crate's root exports, later
            // `#[macro_use] extern crate` items shadowing earlier ones (Reference
            // `names.preludes.macro_use`). Macros 2.0 (`pub macro`) are scoped like normal items
            // and never enter this prelude.
            let in_macro_use = |v: Value| match v {
                Value::Found(d, Visibility::Public) | Value::Ambiguous(d, Visibility::Public) => {
                    matches!(d.kind, DefKind::Macro(s) if s.in_macro_use_prelude())
                }
                Value::NotFound | Value::Outside
                | Value::Found(_, Visibility::Crate(_) | Visibility::Restricted(_))
                | Value::Ambiguous(_, Visibility::Crate(_) | Visibility::Restricted(_)) => false,
            };
            // A later import can shadow every earlier one. An unread root therefore
            // prevents choosing any earlier candidate, as in names::lexical.
            for k in (0..self.macro_use.len()).rev() {
                let Some(slot) = self.macro_use.get(k) else { continue };
                if !slot.allows(name) {
                    continue;
                }
                let root = slot.root;
                let Some(r) = self.module_at(root) else {
                    return Step::Done(Some(Value::Outside));
                };
                match self.read(r, ns, name, Layer::Full, guess) {
                    Read::Ready(v) if in_macro_use(v) && !wrong(v) => return Step::Done(Some(v)),
                    Read::Ready(Value::Outside) => return Step::Done(Some(Value::Outside)),
                    Read::Ready(_) => {}
                    Read::Wait(c) => return Step::Wait(Node::Cell(c)),
                }
            }
        }
        if ns == Namespace::Macros
            && sub == Some(CallShape::Attr)
            && self.builtin_attrs.contains(&name)
        {
            // The built-in attribute scope, after the `#[macro_use]` prelude and before the
            // standard prelude (rustc's `Scope::BuiltinAttrs`): an attribute call's name that is
            // a built-in attribute is bound to it here. An import passes no `sub`: never bound.
            return Step::Done(Some(Value::Found(BUILTIN_ATTR, Visibility::Public)));
        }
        if !implicit {
            return Step::Done(self.builtin(ns, name));
        }
        if let Some(p) = self.outer.local {
            // A name the standard prelude lacks goes on to the language prelude.
            return match self.read(p, ns, name, Layer::Full, guess) {
                Read::Wait(c) => Step::Wait(Node::Cell(c)),
                Read::Ready(Value::NotFound) if self.plant != CellPlant::NoLanguagePrelude => Step::Done(self.builtin(ns, name)),
                Read::Ready(Value::NotFound) => Step::Done(None),
                Read::Ready(Value::Found(_, vis) | Value::Ambiguous(_, vis)) if !self.visible(vis, module) => Step::Done(self.builtin(ns, name)),
                // The language prelude after it holds no macro (`builtin`).
                Read::Ready(v) if wrong(v) => Step::Done(None),
                Read::Ready(v) => Step::Done(Some(v)),
            };
        }
        if let Some(&def) = self.outer.foreign.get(&(ns, name)) {
            if !wrong(Value::Found(def, Visibility::Public)) {
                return Step::Done(Some(Value::Found(def, Visibility::Public)));
            }
        }
        if self.outer.foreign_open {
            return Step::Done(Some(Value::Outside));
        }
        Step::Done(self.builtin(ns, name))
    }

    /// The last scope, the language prelude: a built-in type (core's `pub use bool;` in
    /// `core::primitive`). The language's built-in bang macros are not in it: they are items of
    /// `core::macros::builtin`, reached through the standard prelude (Reference, "Preludes").
    fn builtin(&self, ns: Namespace, name: N) -> Option<Value> {
        match ns {
            // Under `#![blaze::arbitrary_ints]` an integer of any width too (`u24`, `i80`).
            Namespace::Types => crate::builtin_type_in(name.as_ref(), self.arbitrary_ints).map(|d| Value::Found(d, Visibility::Public)),
            Namespace::Macros | Namespace::Values => None,
        }
    }

    /// Call `at` is an attribute whose one-segment name `name` is a built-in attribute's.
    fn builtin_attr(&self, at: CallAt, name: N) -> bool {
        at.shape == CallShape::Attr && self.builtin_attrs.contains(&name)
    }

    /// Whether attribute call `i` (one segment, `name`, written at `at`) names a helper of a
    /// derive written before it on the same item of the same fragment: in scope on the item the
    /// derive is applied to, from the derive on (the Reference, "Derive macro helper
    /// attributes"). A derive not grown yet is waited for (its helpers are read as it expands,
    /// [`Cells::expand_call`], before it grows); under a stall's guess its guessed outcome is
    /// taken, and a derive whose helpers are not read yet then gives none. Reads only the
    /// derives of the call's own item (`derives_on`), never the module's calls; then, when the
    /// fragment is the output of an attribute call on an item, the derives written before that
    /// call on that item, and so up the fragments: rustc's `Scope::DeriveHelpers` walks the
    /// parent expansions, so a helper the taking macro wrote back (derive_where's
    /// `#[derive_where(..)]` under its `derive_where_visited`, reth-codecs' `#[reth_codecs(..)]`
    /// under `add_arbitrary_tests`) stays inert in its output.
    fn derive_helper(&self, i: ItemId, at: CallAt, name: N, guess: Option<&Guess<'a>>) -> Step<bool> {
        let Some(on) = self.items[idx(i)].call_on else { return Step::Done(false) };
        let (mut frag, mut on, mut before) = (at.frag, on, at.pos);
        loop {
            for &d in self.derives_on.get(&(frag, on)).map_or(&[][..], |ds| &ds[..]) {
                let it = &self.items[idx(d)];
                if it.pos >= before {
                    continue;
                }
                let outcome = if it.grown {
                    it.outcome
                } else {
                    match guess.and_then(|g| g.items.get(&d)) {
                        Some(&o) => o,
                        None => return Step::Wait(Node::Item(d)),
                    }
                };
                if let Some(Outcome::Called(def)) = outcome {
                    if self.helpers.get(&def.key).map_or(false, |h| h.binary_search(&name).is_ok()) {
                        return Step::Done(true);
                    }
                }
            }
            let Some((up, pos)) = self.frags[idx(frag)].up else { return Step::Done(false) };
            let slots = &self.frags[idx(up)].slots;
            let Ok(k) = slots.binary_search_by_key(&pos, |s| s.0) else { return Step::Done(false) };
            let Some(Slot::Call(call)) = slots.get(k).map(|s| s.1) else { return Step::Done(false) };
            if self.items[idx(call)].call.map_or(true, |c| c.shape != CallShape::Attr) {
                return Step::Done(false);
            }
            let Some(up_on) = self.items[idx(call)].call_on else { return Step::Done(false) };
            (frag, on, before) = (up, up_on, pos);
        }
    }

    /// A plain path's first segment `name` (or a one-segment path's leaf) in `ns` at `m`, asked
    /// by item `me`: R6 (the module first; growth by expansion alone does not hold the lookup,
    /// the outer binding is taken and a watch left), R7 (a pending import is waited for; a glob
    /// candidate beside a different outer one is an ambiguity, the same definition is one, D57),
    /// R8 (an extern-prelude name is final).
    ///
    /// `hold`: what holds the lookup in `m` ([`Hold`]). A stalled call asks with
    /// [`Hold::NamedImport`]: `m`'s view is the weak one ([`Cells::weak_view`]), a candidate its
    /// globs bring now is taken at once, a miss goes outward, and what was taken is left in
    /// `self.taken` for the stall to keep (Reference `names.resolution.expansion.speculation`:
    /// "All name resolution candidates selected during macro expansion are considered
    /// speculative. Once the crate has been fully expanded, all speculative import resolutions
    /// are validated to ensure that macro expansion did not introduce any new ambiguities.").
    ///
    /// `amb_kind`: set to `GlobVsOuter` when the answer is ambiguous because a glob's candidate
    /// meets a different outer one (`...ambiguity.glob-vs-outer`); left as it is otherwise.
    #[expect(clippy::too_many_arguments, reason = "the lookup's inputs, and the ambiguity kind it answers beside its value")]
    fn first_segment(&mut self, mut m: ModId, ns: Namespace, name: N, me: ItemId, guess: Option<&Guess<'a>>, hold: Hold, amb_kind: &mut AmbiguityKind) -> Step<Value> {
        let weak = hold == Hold::NamedImport;
        let (inner, from) = loop {
            let view = if weak { self.weak_view(m, ns, name, me) } else { self.own_view(m, ns, name, me, Skip::Growth, guess) };
            let (inner, from) = match view {
                Step::Done(x) => x,
                Step::Wait(n) => return Step::Wait(n),
            };
            // A block's module that binds `name` nowhere itself and whose non-lexical globs do not
            // contribute `name`: its candidate came solely from its lexical glob
            // ([`Cells::lexical_glob`]), i.e. the scope around the block, not a user glob. The
            // Reference, `names.scopes.block` / "Statements", "Item declarations": a block's names
            // are its own item declarations, and a name it lacks is looked up in the scope around
            // it, lexically; that walk is no glob import, so the glob-vs-outer rule
            // (`names.resolution.expansion.imports.ambiguity.glob-vs-outer`) is the enclosing
            // module's to apply, against its own kind of binding. (`use dep::emits_impl as format;
            // fn g() { use MyEnum::*; format!(); }`: the module's named import shadows the
            // `#[macro_use]` prelude's `format`, even when the block also has an unrelated glob.)
            // When a non-lexical glob of the block does contribute `name`, `from` stays `From::Glob`
            // so real glob-vs-outer ambiguity is still reported.
            if from == From::LexicalGlob && self.anonymous(m) && self.plant != CellPlant::LexicalGlobIsAGlob {
                if let Some(p) = self.modules[idx(m)].parent {
                    m = p;
                    continue;
                }
            }
            let from = if from == From::LexicalGlob { From::Glob } else { from };
            break (inner, from);
        };
        if inner == Value::Outside {
            return Step::Done(Value::Outside);
        }
        // A call's name: a candidate of the wrong sub-namespace is ignored, here and outward.
        let sub = match self.items[idx(me)].call {
            Some(at) if ns == Namespace::Macros && self.plant != CellPlant::SubNamespaceIgnored => Some(at.shape),
            Some(_) | None => None,
        };
        let inner = match inner {
            Value::Found(d, _) if sub.map_or(false, |s| !same_sub(d, s)) => Value::NotFound,
            v => v,
        };
        let caller = self.items[idx(me)].module;
        let outer = match self.outer_of(caller, ns, name, sub, guess) {
            Step::Done(o) => o,
            Step::Wait(n) => return Step::Wait(n),
        };
        let outer_def = match outer {
            Some(Value::Found(d, _) | Value::Ambiguous(d, _)) => Some(d),
            Some(Value::Outside | Value::NotFound) | None => None,
        };
        match inner {
            Value::Found(d, v) | Value::Ambiguous(d, v) => {
                if from == From::Glob && outer_def.map_or(false, |od| od != d) && self.plant != CellPlant::GlobBeatsOuter {
                    // `...ambiguity.glob-vs-outer`: the import fails at its first segment, and
                    // its error names this kind (not two globs').
                    *amb_kind = AmbiguityKind::GlobVsOuter;
                    return Step::Done(Value::Ambiguous(d, v));
                }
                // Every candidate a macro call's path selects is speculative (the rule quoted
                // below): its macro name, and the first segment of `a::m!` in the type namespace.
                let speculative = match ns {
                    Namespace::Macros => self.plant != CellPlant::MacroGlobWaits,
                    Namespace::Types | Namespace::Values => self.items[idx(me)].call.is_some() && self.plant != CellPlant::CallPrefixGlobWaits,
                };
                if matches!(from, From::Wrote(f) if speculative && !self.encloses(f, self.items[idx(me)].at)) {
                    // The speculation rule in the other order: the expansion's definition came
                    // first, beside a different candidate of the module's globs, and does not
                    // enclose this use. The answer is the one every order gives (Reference
                    // `names.resolution.expansion.expansion-order-stability`): the glob's
                    // candidate, with the error (`...macros.ambiguity.more-expanded-vs-outer`).
                    let g = self.cell(m, ns, name, Layer::Globs);
                    let globbed = match self.current(g, guess) {
                        Some(v) => Step::Done(v),
                        None if weak => self.weak_globs(m, ns, name, me),
                        None => self.cell_value(g, guess, Skip::Growth),
                    };
                    let globbed = match globbed {
                        Step::Done(v) => v,
                        Step::Wait(n) => return Step::Wait(n),
                    };
                    if let Value::Found(gd, _) | Value::Ambiguous(gd, _) = globbed {
                        if gd != d {
                            let e = EarlyAmbiguity { ns, name, kind: AmbiguityKind::GlobVsExpanded, first: gd, second: Some(d) };
                            if weak {
                                self.taken.push(Taken::Error(e));
                            } else if guess.is_none() {
                                self.r6_error(me, e);
                            }
                            return Step::Done(globbed);
                        }
                    }
                }
                if matches!(from, From::Wrote(_)) && !weak && guess.is_none() {
                    // GlobVsExpanded (rustc's "forbid expanded shadowing to avoid time travel"):
                    // the name an expansion wrote into `m` shadows a glob candidate this use
                    // would have taken before the expansion (Reference
                    // `names.resolution.expansion.expansion-order-stability`: "names in the
                    // fully expanded AST must resolve to the same definition regardless of the
                    // order in which macros are expanded and imports are resolved"). The
                    // module's globs are read when the run ends (`validate_expanded`), never
                    // waited on here: a glob of `m` may itself wait on this use.
                    let g = self.cell(m, ns, name, Layer::Globs);
                    self.expanded_uses.insert((me, ns), (name, d, g));
                }
                if let (From::Wrote(f), Some(o), Some(od)) = (from, outer, outer_def) {
                    if od != d && !self.encloses(f, self.items[idx(me)].at) {
                        // R6 in the other order: the inner definition came first, from an expansion
                        // that does not enclose the use, beside a different outer binding. The
                        // answer is the one every order gives: the outer binding, with the error at
                        // the expansion's definition (wide seed 8 with calls: the reference's).
                        let e = EarlyAmbiguity { ns, name, kind: AmbiguityKind::MoreExpandedVsOuter, first: od, second: Some(d) };
                        if weak {
                            self.taken.push(Taken::Error(e));
                        } else if guess.is_none() {
                            self.r6_error(me, e);
                        }
                        if self.plant != CellPlant::InnerAfterWrite {
                            return Step::Done(o);
                        }
                    }
                }
                if from == From::Glob && weak {
                    // At a stall the candidate the globs bring now is selected (the rule quoted
                    // below), whatever those globs still wait on: a later write of the name
                    // into `m` is the watch's error, another answer of the globs the
                    // validation's when the run ends.
                    if !speculative || self.plant == CellPlant::StallFailsGlobCall {
                        return Step::Wait(Node::Item(me));
                    }
                    let g = self.cell(m, ns, name, Layer::Globs);
                    self.taken.push(Taken::Watch(m, ns, name, d, AmbiguityKind::GlobVsExpanded));
                    self.taken.push(Taken::Globs(g, d, true));
                } else if from == From::Glob {
                    if let Some(j) = self.growing(m, me, guess) {
                        if !speculative {
                            // A glob candidate may still be shadowed by what a call writes.
                            return Step::Wait(Node::Item(j));
                        }
                        // In the macro namespace the glob's candidate is selected now (Reference
                        // `names.resolution.expansion.speculation`: "All name resolution candidates
                        // selected during macro expansion are considered speculative. Once the
                        // crate has been fully expanded, all speculative import resolutions are
                        // validated to ensure that macro expansion did not introduce any new
                        // ambiguities."): the module's other calls are not waited for (two derives
                        // of one item named through a glob would wait on each other and fail,
                        // against `...unresolved-invocations`: "Every macro invocation resolves to
                        // a valid definition"); a later write of the name by an expansion that
                        // does not enclose this use is the error, by the watch.
                        if guess.is_none() {
                            self.watches.entry((m, ns, name)).or_insert_with(|| GuardedVec::new_in(self.alloc)).push((me, d, AmbiguityKind::GlobVsExpanded));
                        }
                    }
                }
                Step::Done(inner)
            }
            Value::Outside => Step::Done(Value::Outside),
            Value::NotFound => match outer {
                Some(o) if weak => {
                    // The scope binds nothing now and is at most weakly undecided: the lookup
                    // goes on outward and takes the first candidate, speculatively.
                    let refused = match o {
                        Value::Outside => CellPlant::StallFailsOutside,
                        Value::Found(..) | Value::Ambiguous(..) | Value::NotFound => match ns {
                            Namespace::Macros => CellPlant::StallFailsOuterCall,
                            Namespace::Types | Namespace::Values => CellPlant::StallFailsOuterPrefixCall,
                        },
                    };
                    if self.plant == refused {
                        return Step::Wait(Node::Item(me));
                    }
                    if let Some(od) = outer_def {
                        let g = self.cell(m, ns, name, Layer::Globs);
                        self.taken.push(Taken::Watch(m, ns, name, od, AmbiguityKind::MoreExpandedVsOuter));
                        self.taken.push(Taken::Globs(g, od, false));
                        if ns == Namespace::Macros {
                            self.taken.push(Taken::MacroUseWatch(name, od, sub));
                        }
                    }
                    Step::Done(o)
                }
                Some(o) => {
                    if self.plant == CellPlant::OutwardWaits {
                        if let Some(j) = self.growing(m, me, guess) {
                            return Step::Wait(Node::Item(j));
                        }
                    }
                    // Under the planted `R8MacroReplaces` control, wait for root macro calls
                    // before reading the extern prelude so wave-batched lookups observe the
                    // planted replacement `extern crate .. as n;`.
                    if self.plant == CellPlant::R8MacroReplaces && ns == Namespace::Types {
                        if let Some(j) = self.growing(self.root, me, guess) {
                            return Step::Wait(Node::Item(j));
                        }
                    }
                    // A macro lookup taking an outer candidate (from an earlier `#[macro_use]`
                    // crate, built-in attributes, or the standard prelude) waits while an
                    // earlier crate-root call (or any crate-root call for non-root modules) may
                    // still emit `#[macro_use] extern crate ...` that shadows it.
                    if ns == Namespace::Macros {
                        if let Some(j) = self.growing_root_for(m, me, guess) {
                            return Step::Wait(Node::Item(j));
                        }
                    }
                    if guess.is_none() {
                        self.stats.outward += 1;
                        if let Some(od) = outer_def {
                            if self.growing(m, me, None).is_some() {
                                self.watches.entry((m, ns, name)).or_insert_with(|| GuardedVec::new_in(self.alloc)).push((me, od, AmbiguityKind::MoreExpandedVsOuter));
                                let g = self.cell(m, ns, name, Layer::Globs);
                                self.speculated.push((me, g, od, false));
                            }
                            // If a later crate-root call still remains when an outer macro candidate
                            // is taken, revalidate it once crate-root expansion settles.
                            if ns == Namespace::Macros && self.growing(self.root, me, None).is_some() {
                                self.macro_use_watches.push((me, name, od, sub));
                            }
                            // The binding of a scope after the extern prelude, while a root call
                            // may still write `extern crate .. as name;` (R6 for the extern prelude).
                            if ns == Namespace::Types
                                && !self.modules[idx(caller)].no_implicit_prelude
                                && self.outer.externs.binary_search_by(|e| e.0.cmp(&name)).is_err()
                                && !self.outer.added.contains_key(&name)
                                && self.growing(self.root, me, None).is_some()
                            {
                                self.extern_watches.entry(name).or_insert_with(|| GuardedVec::new_in(self.alloc)).push((me, od));
                            }
                        }
                    }
                    Step::Done(o)
                }
                None => {
                    if let Some(j) = self.growing(m, me, guess) {
                        return Step::Wait(Node::Item(j));
                    }
                    // The extern prelude may still grow by a root call's `extern crate .. as`,
                    // and the `#[macro_use]` prelude by a root call's `#[macro_use] extern crate`.
                    if matches!(ns, Namespace::Types | Namespace::Macros) {
                        if let Some(j) = self.growing(self.root, me, guess) {
                            return Step::Wait(Node::Item(j));
                        }
                    }
                    Step::Done(Value::NotFound)
                }
            },
        }
    }

    /// Fragment `e` encloses fragment `f`: `f` is `e` or written by a call inside `e`.
    fn encloses(&self, e: FragId, f: FragId) -> bool {
        let mut at = Some(f);
        while let Some(x) = at {
            if x == e {
                return true;
            }
            at = self.frags[idx(x)].up.map(|u| u.0);
        }
        false
    }

    /// R6's error `e` at item `me` (a use or a call). A second error at one item keeps the
    /// least, so what is written does not depend on which the work met first (rule 25).
    fn r6_error(&mut self, me: ItemId, e: EarlyAmbiguity<N>) {
        let mut new = false;
        let had = self.r6.entry(me).or_insert_with(|| {
            new = true;
            e
        });
        if e < *had {
            *had = e;
        }
        if new {
            self.stats.r6_errors += 1;
        }
    }

    /// Fragment `f`, an expansion, wrote `name` into `m` in `ns`: a use that took an outer
    /// binding of it, and that `f` does not enclose, is R6's error.
    fn wrote(&mut self, m: ModId, ns: Namespace, name: N, def: Def, f: FragId) {
        self.written.entry((m, ns, name)).or_insert(f);
        if self.plant == CellPlant::NoWatch {
            return;
        }
        let Some(ws) = self.watches.get(&(m, ns, name)) else { return };
        let ws: GuardedVec<'a, (ItemId, Def, AmbiguityKind)> = GuardedVec::from_slice_in(ws, self.alloc);
        for &(u, od, kind) in ws.iter() {
            // The outer definition itself is no other candidate (D57).
            if od != def && !self.encloses(f, self.items[idx(u)].at) {
                self.r6_error(u, EarlyAmbiguity { ns, name, kind, first: od, second: Some(def) });
            }
        }
    }

    /// What the calls written after a derive on attribute call `i`'s item (`i` written at `at`)
    /// decided for it (rustc's `take_first_attr`, attr-bang-kind-2): `Taken` when one of them is
    /// called with a macro (only those written before `i` when `i` is one of them); else `Kept`
    /// for the item's keep call, `Open` for any other. A call past the recursion limit (grown
    /// with no outcome) takes nothing. One not decided is waited for; under a group's guess
    /// (d116-decide-4's `fixpoint` and `stall_with_calls`) one of the group is never read from
    /// the guess: the answer is `Undecided`, which no stall picks, so no call on the item (the
    /// keep call, a later taker) is decided before the takers before it really are. Reads only
    /// the calls of the call's own item.
    fn item_fate(&self, i: ItemId, at: CallAt, guess: Option<&Guess<'a>>) -> Step<Fate> {
        let Some(on) = self.items[idx(i)].call_on else { return Step::Done(Fate::Open) };
        let Some(calls) = self.after_derive_on.get(&(at.frag, on)) else { return Step::Done(Fate::Open) };
        for &t in calls.takers.iter() {
            if t == i {
                break;
            }
            let it = &self.items[idx(t)];
            let outcome = if it.outcome.is_some() || it.grown {
                it.outcome
            } else if guess.map_or(false, |g| g.items.contains_key(&t)) {
                return Step::Done(Fate::Undecided);
            } else {
                return Step::Wait(Node::Item(t));
            };
            if matches!(outcome, Some(Outcome::Called(def)) if def != KEEP_ITEM) {
                return Step::Done(Fate::Taken);
            }
        }
        Step::Done(if calls.keep == Some(i) { Fate::Kept } else { Fate::Open })
    }

    /// Whether call `i` (written at `at`) is a [`CallRole::AfterDerive`] call of its item.
    fn is_taker(&self, i: ItemId, at: CallAt) -> bool {
        let Some(on) = self.items[idx(i)].call_on else { return false };
        self.after_derive_on.get(&(at.frag, on)).map_or(false, |calls| calls.takers.contains(&i))
    }

    /// Whether call `i` (written at `at`) is a [`CallRole::AfterDeriveBeforeDerive`] call: a
    /// `#[derive]` is written after it on its item.
    fn derive_follows(&self, i: ItemId, at: CallAt) -> bool {
        let Some(on) = self.items[idx(i)].call_on else { return false };
        self.after_derive_on.get(&(at.frag, on)).map_or(false, |calls| calls.before_derive.contains(&i))
    }

    /// A call written at `at` that selected `def`: called when `def` takes the call's shape;
    /// else refused by name. Its sub-namespace's candidates alone were looked at
    /// ([`same_sub`]), so what is refused here is the other shape of that sub-namespace (an
    /// attribute macro named by `#[derive(..)]`, a derive by `#[..]`) or, for a path of two or
    /// more segments, any macro the path's module holds under that name. Call `i` in a derive
    /// helper's place ([`Cells::after_derive`]) that is no helper and finds an attribute macro:
    /// on the item itself (an after-derive call, [`Cells::is_taker`]) it is called and takes
    /// the item, as rustc's `take_first_attr` expands it after the derives, unless a `#[derive]`
    /// is written after it ([`Cells::derive_follows`]): that derive, sent on the item as
    /// written, would run again on the macro's output, so the call is refused
    /// `DeriveAfterAttrMacro` and the item kept; on a variant or a field (names-attr-4's helper
    /// checks, which have no input) it is refused `WrongMacroKind`, as rustc refuses it
    /// ("expected non-macro attribute, found attribute macro").
    fn called(&self, i: ItemId, at: CallAt, def: Def) -> Outcome {
        match def.kind {
            DefKind::Macro(s) if s.accepts(at.shape) || self.plant == CellPlant::SubNamespaceIgnored => {
                if !self.after_derive(i, at) {
                    Outcome::Called(def)
                } else if !self.is_taker(i, at) {
                    Outcome::Failed(Unresolved::WrongMacroKind)
                } else if self.derive_follows(i, at) {
                    Outcome::Failed(Unresolved::DeriveAfterAttrMacro)
                } else {
                    Outcome::Called(def)
                }
            }
            DefKind::Macro(_) | DefKind::Module | DefKind::Enum | DefKind::Trait | DefKind::Other => Outcome::Failed(Unresolved::WrongMacroKind),
        }
    }

    /// Whether attribute call `i`, written at `at`, follows a derive written on its item in its
    /// fragment: a derive helper's place (the Reference, "Derive macro helper attributes").
    /// Reads only the derives of the call's own item (`derives_on`).
    fn after_derive(&self, i: ItemId, at: CallAt) -> bool {
        if at.shape != CallShape::Attr {
            return false;
        }
        let Some(on) = self.items[idx(i)].call_on else { return false };
        self.derives_on.get(&(at.frag, on)).map_or(false, |derives| derives.iter().any(|&d| self.items[idx(d)].pos < at.pos))
    }

    /// The text of `m` defines a `macro_rules!` named `name`.
    fn has_rules(&self, m: ModId, name: N) -> bool {
        let Some(frag) = self.frags.get(idx(self.modules[idx(m)].text)) else { return false };
        frag.slots.iter().any(|s| matches!(s.1, Slot::Rules(n, ..) if n == name))
    }

    /// Ensures `self.frags[f].prev_live` is initialized for `textual` skip compression.
    #[inline]
    fn ensure_prev_live(&mut self, f: FragId) {
        let Some(frag) = usize::try_from(f).ok().and_then(|ix| self.frags.get_mut(ix)) else {
            return;
        };
        if !frag.prev_live.is_empty() || frag.slots.is_empty() {
            return;
        }
        frag.prev_live.reserve(frag.slots.len());
        let mut last = 0u32;
        for (pos, (_, slot)) in (1u32..=u32::MAX).zip(frag.slots.iter()) {
            if !matches!(slot, Slot::Mod(_, false)) {
                last = pos;
            }
            frag.prev_live.push(last);
        }
        if last == 0 {
            frag.textual_empty = true;
        }
    }

    /// Allocates a fresh non-zero epoch for `Guess::epoch` and `Frag::guess_prev_live`.
    fn next_guess_epoch(&mut self) -> u32 {
        self.guess_epoch = self.guess_epoch.wrapping_add(1);
        if self.guess_epoch == 0 {
            for frag in self.frags.iter_mut() {
                frag.guess_skip_epoch = 0;
            }
            self.guess_epoch = 1;
        }
        self.guess_epoch
    }

    /// Ensures `self.frags[f].guess_prev_live` is synced from `prev_live` for `epoch`.
    #[inline]
    fn ensure_guess_prev_live(&mut self, f: FragId, epoch: u32) {
        self.ensure_prev_live(f);
        let Some(frag) = usize::try_from(f).ok().and_then(|ix| self.frags.get_mut(ix)) else {
            return;
        };
        if frag.guess_skip_epoch != epoch {
            frag.guess_prev_live.clear();
            frag.guess_prev_live.extend_from_slice(&frag.prev_live);
            frag.guess_skip_epoch = epoch;
        }
    }

    /// Marks slot `idx` of `f` skipped in `guess_prev_live` for the active `epoch`.
    #[inline]
    fn mark_guess_slot_dead(&mut self, f: FragId, idx: usize, epoch: u32) {
        let Some(frag) = usize::try_from(f).ok().and_then(|ix| self.frags.get_mut(ix)) else {
            return;
        };
        if frag.guess_skip_epoch != epoch {
            return;
        }
        let before = idx.checked_sub(1).and_then(|j| frag.guess_prev_live.get(j).copied()).unwrap_or(0);
        if let Some(slot) = frag.guess_prev_live.get_mut(idx) {
            *slot = before;
        }
    }

    /// Marks slot `idx` of `f` permanently dead in `prev_live` (e.g. a grown `Slot::Call` whose
    /// expansion is absent or `textual_empty`), and mirrors the skip into `guess_prev_live` if active.
    #[inline]
    fn mark_slot_dead(&mut self, f: FragId, idx: usize) {
        let Some(frag) = usize::try_from(f).ok().and_then(|ix| self.frags.get_mut(ix)) else {
            return;
        };
        let before = idx.checked_sub(1).and_then(|j| frag.prev_live.get(j).copied()).unwrap_or(0);
        if let Some(slot) = frag.prev_live.get_mut(idx) {
            *slot = before;
        }
        if frag.guess_skip_epoch != 0 && frag.guess_prev_live.len() == frag.prev_live.len() {
            let gbefore = idx.checked_sub(1).and_then(|j| frag.guess_prev_live.get(j).copied()).unwrap_or(0);
            if let Some(slot) = frag.guess_prev_live.get_mut(idx) {
                *slot = gbefore;
            }
        }
    }

    /// `name!` by the textual scope just before `pos` of fragment `frag` (Reference
    /// `macros.by-example.scope`): backward through the text, the latest definition first, into
    /// `#[macro_use]` modules and expansions met on the way, then out to the enclosing text at
    /// each call and `mod` line. A call met that has not grown yet may still define the name:
    /// the walk waits on it (under a guess a call of the group adds nothing). `sub`: a call's
    /// shape, whose wrong sub-namespace's definitions are passed over ([`same_sub`]); `None`
    /// for an import, which takes any.
    fn textual(&mut self, frag: FragId, pos: u32, name: N, sub: Option<CallShape>, guess: Option<&Guess<'a>>) -> Step<Option<Def>> {
        self.stats.textual_reads += 1;
        let guess_epoch = guess.map_or(0, |g| g.epoch);
        let (mut f, mut end) = (frag, pos);
        self.textual_stack.clear();
        // Each outward step leaves one expansion or module. Malformed block
        // placements can form a cycle even with a valid module parent tree.
        for _ in 0..self.frags.len() {
            // Every fragment the walk reads, its slots before the cut or all of them (one it
            // finds empty there is read too): groups.rs's textual cells.
            if let Some(log) = self.textual_log.as_mut() {
                log.push(f);
            }
            if let Some(cur) = usize::try_from(f).ok().and_then(|ix| self.frags.get(ix)).filter(|cur| !cur.textual_empty) {
                let below = cur.slots.partition_point(|s| s.0 < end);
                if below > 0 {
                    if guess_epoch != 0 {
                        self.ensure_guess_prev_live(f, guess_epoch);
                    } else {
                        self.ensure_prev_live(f);
                    }
                    self.textual_stack.push((f, below));
                }
            }
            while let Some(&(top_f, cursor)) = self.textual_stack.last() {
                let top_ix = usize::try_from(top_f).unwrap_or(usize::MAX);
                let next_k = match self.frags.get_mut(top_ix) {
                    Some(cur) if !cur.textual_empty => {
                        if guess_epoch != 0 && cur.guess_skip_epoch == guess_epoch {
                            live_at(&mut cur.guess_prev_live, cursor)
                        } else {
                            live_at(&mut cur.prev_live, cursor)
                        }
                    }
                    Some(_) | None => 0,
                };
                if next_k == 0 {
                    self.textual_stack.pop();
                    // If we scanned the entire fragment down to 0 and its last slot is dead,
                    // every slot in `top_f` is permanently dead.
                    if let Some(cur) = self.frags.get_mut(top_ix) {
                        let len = cur.slots.len();
                        if len > 0 && !cur.textual_empty && live_at(&mut cur.prev_live, len) == 0 {
                            cur.textual_empty = true;
                        }
                    }
                    continue;
                }
                let top_i = next_k - 1;
                if let Some(top) = self.textual_stack.last_mut() {
                    top.1 = top_i;
                }
                let Some(&(_, slot)) = self.frags.get(top_ix).and_then(|cur| cur.slots.get(top_i)) else {
                    continue;
                };
                match slot {
                    Slot::Rules(n, def, _) if n == name && (self.plant == CellPlant::SubNamespaceIgnored || sub.map_or(true, |s| same_sub(def, s))) => {
                        return Step::Done(Some(def));
                    }
                    Slot::Rules(..) => {}
                    Slot::Mod(_, false) => {
                        self.mark_slot_dead(top_f, top_i);
                    }
                    Slot::Mod(child, true) => {
                        let Some(t) = usize::try_from(child).ok().and_then(|ix| self.modules.get(ix)).map(|m| m.text) else {
                            continue;
                        };
                        if t == FragId::MAX {
                            // A `#[macro_use]` child outside the group: its textual sequence
                            // from its record; one not held is refused (rule 3: never skipped).
                            match self.textual_recorded(child, Cut::Whole, name, sub) {
                                Ok(Some(def)) => return Step::Done(Some(def)),
                                Ok(None) => {}
                                Err(module) => {
                                    let refusal = self.textual_refusal(module);
                                    self.member_refusal.get_or_insert(refusal);
                                }
                            }
                            continue;
                        }
                        if let Some(log) = self.textual_log.as_mut() {
                            log.push(t);
                        }
                        if let Some(target) = usize::try_from(t).ok().and_then(|ix| self.frags.get(ix)).filter(|target| !target.textual_empty) {
                            let len = target.slots.len();
                            if guess_epoch != 0 {
                                self.ensure_guess_prev_live(t, guess_epoch);
                            } else {
                                self.ensure_prev_live(t);
                            }
                            self.textual_stack.push((t, len));
                        }
                    }
                    Slot::Call(j) => {
                        let Some(it) = usize::try_from(j).ok().and_then(|ix| self.items.get(ix)) else {
                            continue;
                        };
                        if it.grown {
                            match it.expansion {
                                None => {
                                    self.mark_slot_dead(top_f, top_i);
                                }
                                Some(x) => {
                                    let exp_info = usize::try_from(x).ok().and_then(|ix| self.frags.get(ix)).map(|fr| (fr.textual_empty, fr.slots.len()));
                                    match exp_info {
                                        Some((true, _)) | None => {
                                            self.mark_slot_dead(top_f, top_i);
                                        }
                                        Some((false, len)) => {
                                            if let Some(log) = self.textual_log.as_mut() {
                                                log.push(x);
                                            }
                                            if guess_epoch != 0 {
                                                self.ensure_guess_prev_live(x, guess_epoch);
                                            } else {
                                                self.ensure_prev_live(x);
                                            }
                                            self.textual_stack.push((x, len));
                                        }
                                    }
                                }
                            }
                        } else if it.textual_transparent && self.textual_log.is_none() {
                            self.mark_slot_dead(top_f, top_i);
                        } else if !guess.map_or(false, |g| g.items.contains_key(&j)) {
                            if guess.is_none() {
                                self.textual_wait = Some(j);
                            }
                            return Step::Wait(Node::Item(j));
                        } else if guess_epoch != 0 {
                            self.mark_guess_slot_dead(top_f, top_i, guess_epoch);
                        }
                    }
                }
            }
            let (up, module) = (self.frags[idx(f)].up, self.frags[idx(f)].module);
            let out = match up {
                Some(u) => Some(u),
                None => {
                    // Out through each parent outside a one-group solve's members, its
                    // sequence before this `mod` line read from its record, up to the first
                    // parent whose text is read here (or the root). The chain bounds it.
                    let mut at = module;
                    for _ in 0..self.modules[idx(module)].depth {
                        let Some(p) = self.modules[idx(at)].parent else { break };
                        self.fill_pending(p);
                        // A body solve's outermost block (body.rs): out of the body, the scope is
                        // the crate's FINISHED textual scope at the body's place, an input fixed
                        // outside (D189): its module's flattened sequence before the place, then
                        // each ancestor's before its child's mark ([`Cells::textual_finished`]).
                        if let Some(&len) = self.body_cuts.get(&self.modules[idx(at)].key) {
                            if matches!(self.modules[idx(p)].answered, Answered::Record(_)) {
                                match self.textual_finished(p, len, name, sub) {
                                    Ok(found) => return Step::Done(found),
                                    Err(module) => {
                                        let refusal = self.textual_refusal(module);
                                        self.member_refusal.get_or_insert(refusal);
                                        return Step::Done(None);
                                    }
                                }
                            }
                        }
                        let md = &self.modules[idx(at)];
                        if md.mod_line.is_some() || !matches!(self.modules[idx(p)].answered, Answered::Record(_)) {
                            break;
                        }
                        let child = md.key;
                        match self.textual_recorded(p, Cut::Child(child), name, sub) {
                            Ok(Some(def)) => return Step::Done(Some(def)),
                            Ok(None) => at = p,
                            Err(module) => {
                                let refusal = self.textual_refusal(module);
                                self.member_refusal.get_or_insert(refusal);
                                return Step::Done(None);
                            }
                        }
                    }
                    match self.line_of(at, guess) {
                        Step::Done(l) => l,
                        Step::Wait(n) => return Step::Wait(n),
                    }
                }
            };
            match out {
                Some((p, at)) => {
                    f = p;
                    end = at;
                }
                None => return Step::Done(None),
            }
        }
        let module = self.modules[idx(self.frags[idx(frag)].module)].key;
        self.member_refusal.get_or_insert(edit::MemberRefusal::Textual { module });
        Step::Done(None)
    }

    /// `name!` by the textual sequence of module `p` as its record holds it (a module outside a
    /// one-group solve's members): before a child's `mod` line ([`Cut::Child`]) or in the whole
    /// of it ([`Cut::Whole`], a
    /// `#[macro_use]` child walked into), the latest definition first. The walk over text
    /// ([`Cells::textual`]) would read `p`'s fragments and each `#[macro_use]` child's met on
    /// the way back to the definition found, or all of them: those are logged
    /// (`textual_rec_log`), each from its own record, so the group's reads are the whole
    /// solve's. `Err(module)`: a module the walk reads whose sequence is not held here.
    fn textual_recorded(&mut self, p: ModId, cut: Cut, name: N, sub: Option<CallShape>) -> Result<Option<Def>, ItemKey> {
        let alloc = self.alloc;
        let key = self.modules[idx(p)].key;
        self.fill_pending(p);
        let Some(r) = self.recorded_textual.get(&p) else { return Err(key) };
        let mut found: Option<(usize, Def)> = None;
        let end = match cut {
            Cut::Whole => r.defs.len(),
            Cut::Child(c) => r.before(c).ok_or(key)?,
        };
        let prefix = r.defs.get(..end).ok_or(key)?;
        for (i, d) in prefix.iter().enumerate() {
            let def = Def { key: d.def, kind: DefKind::Macro(d.shapes) };
            if d.name == name && (self.plant == CellPlant::SubNamespaceIgnored || sub.map_or(true, |s| same_sub(def, s))) {
                found = Some((i, def));
            }
        }
        // The modules the walk reads: `p` (before `cut`), then each `#[macro_use]` child it
        // meets going back to the definition, with where that definition is inside it. Each
        // module once (the tree), so the list ends within the crate's modules (rule 18).
        let mut todo: GuardedVec<'a, (ModId, Cut, Option<usize>)> = GuardedVec::new_in(alloc);
        todo.push((p, cut, found.map(|(i, _)| i)));
        let mut steps = 0usize;
        while let Some((t, cut, at)) = todo.pop() {
            steps += 1;
            let tkey = self.modules[idx(t)].key;
            if steps > self.modules.len() {
                return Err(tkey);
            }
            self.fill_pending(t);
            // Its `#[macro_use]` children, whose sequences are flattened into its own.
            let kids = self.recorded_textual.get(&t).and_then(|r| r.macro_use.as_ref()).map(|m| GuardedVec::from_iter_in(m.iter().filter_map(|k| self.by_key.get(k).copied()), alloc));
            for &c in kids.iter().flatten() {
                self.fill_pending(c);
            }
            let Some(r) = self.recorded_textual.get(&t) else { return Err(tkey) };
            let Some(macro_use) = r.macro_use.as_ref() else { return Err(tkey) };
            let mut met: GuardedVec<'a, (ModId, Option<usize>)> = GuardedVec::new_in(alloc);
            for k in r.marks.iter() {
                // Marks are sorted by key, not in source order. Only their
                // offsets say which children contributed to the prefix.
                // An empty child before the cut can share its offset. Keep
                // that dependency even if its first definition is added later.
                if matches!(cut, Cut::Child(c) if c == k.child || idx(k.len) > end) {
                    continue;
                }
                if macro_use.binary_search(&k.child).is_err() {
                    continue;
                }
                let Some(&c) = self.by_key.get(&k.child) else { return Err(k.child) };
                let Some(flat) = self.recorded_textual.get(&c).map(|r| r.defs.len()) else { return Err(k.child) };
                let from = idx(k.len);
                let to = from.checked_add(flat).ok_or(tkey)?;
                if matches!(cut, Cut::Child(_)) && to > end {
                    continue;
                }
                // Met going back from the end (or the cut) to the definition at `i`: the
                // child's sequence ends after it, and the definition is inside it or before.
                match at {
                    None => met.push((c, None)),
                    Some(i) if to > i => met.push((c, (i >= from).then(|| i - from))),
                    Some(_) => {}
                }
            }
            if let Some(log) = self.textual_rec_log.as_mut() {
                log.push(t);
            }
            todo.extend(met.iter().map(|&(c, at)| (c, Cut::Whole, at)));
        }
        Ok(found.map(|(_, def)| def))
    }

    /// `name!` out of a body (a body solve, D189): the crate's finished textual scope at the
    /// body's place, which the crate solve fixed before the body is solved. Module `p` (the
    /// body's module) is read in its finished sequence before `len` definitions (the body's
    /// cut, `HeldBody::cut`); then each module up the tree in its finished sequence before its
    /// child's mark, to the root (Reference `macro.decl.scope.textual`: a `macro_rules!` is in
    /// scope after its definition, into child modules, and out of a `#[macro_use]` module).
    /// Each sequence is the scope's own `textual` as write.rs flattened it (its `#[macro_use]`
    /// children's and its expansions' definitions in place, every `mod` line's mark, a
    /// macro-written `mod` too), so the walk never needs a module's `mod` lines: the case
    /// [`Cells::textual_recorded`] refuses for a parent whose `mod` an expansion wrote
    /// (`cfg_if! { mod soft; }`), which refused every body of such a crate that calls a name no
    /// nearer sequence defines (`vec!`, `format!`: a one-segment call asks the textual scope
    /// first). Every module read is filled through the solve's [`Outside`], so the body's read
    /// list holds its scope (crate::body_scope `reads_digest`). `Err(module)`: a module the walk
    /// needs whose finished sequence is not held, or that marks no place for the child it came
    /// up from (rule 3: refused, never taken as the end of the scope).
    fn textual_finished(&mut self, p: ModId, len: u32, name: N, sub: Option<CallShape>) -> Result<Option<Def>, ItemKey> {
        let plant = self.plant;
        let mut at = p;
        let mut child: Option<ItemKey> = None;
        // The tree bounds the walk (rule 18): one step per module of `p`'s chain.
        for _ in 0..=self.modules[idx(p)].depth {
            self.fill_pending(at);
            let key = self.modules[idx(at)].key;
            let Some(r) = self.recorded_textual.get(&at) else { return Err(key) };
            let end = match child {
                None => idx(len),
                Some(c) => match r.before(c) {
                    Some(len) => len,
                    // A module with no `macro_rules!` at all shows nothing before any line.
                    None if r.defs.is_empty() => 0,
                    None => return Err(key),
                },
            };
            if end > r.defs.len() {
                return Err(key);
            }
            let hit = r.defs[..end].iter().rev().find(|d| {
                let def = Def { key: d.def, kind: DefKind::Macro(d.shapes) };
                d.name == name && (plant == CellPlant::SubNamespaceIgnored || sub.map_or(true, |s| same_sub(def, s)))
            });
            if let Some(d) = hit {
                return Ok(Some(Def { key: d.def, kind: DefKind::Macro(d.shapes) }));
            }
            let Some(parent) = self.modules[idx(at)].parent else { return Ok(None) };
            child = Some(key);
            at = parent;
        }
        Err(self.modules[idx(p)].key)
    }

    /// The refusal of a textual walk that needs the sequence of `module`, outside a one-group
    /// solve's members, and was not given it: `NoRecord` when no record holds the module (the
    /// lazy driver demands its group and asks again, lazy.rs; the edit driver solves whole),
    /// `Textual` when its record holds it but not the sequence the walk needs.
    fn textual_refusal(&mut self, module: ItemKey) -> edit::MemberRefusal {
        let Some(&m) = self.by_key.get(&module) else { return edit::MemberRefusal::Textual { module } };
        self.fill_pending(m);
        match self.modules[idx(m)].answered {
            Answered::NoRecord => edit::MemberRefusal::NoRecord { module },
            Answered::Pending | Answered::Text | Answered::Record(_) => edit::MemberRefusal::Textual { module },
        }
    }

    /// Where module `m`'s own text stands in the text around it: its `mod` line, or, for a
    /// block's module, the place of its body (every entry at or before the body's place is
    /// before the block). A body an expansion writes is found once its call has grown: until
    /// then the read waits on that call. `None`: the root, or a block whose body no fragment
    /// held here holds (its call did not resolve here): nothing outside is in its scope.
    fn line_of(&mut self, m: ModId, guess: Option<&Guess<'a>>) -> Step<Option<(FragId, u32)>> {
        if let Some(l) = self.modules[idx(m)].mod_line {
            return Step::Done(Some(l));
        }
        if let Some(p) = self.modules[idx(m)].parent {
            if self.modules[idx(p)].text == FragId::MAX {
                // The walk goes out into a parent whose text is not read here and whose record did
                // not answer its sequence before this line ([`Cells::textual`] read it from its
                // record where one holds it): a parent with no record is demanded (`NoRecord`,
                // lazy.rs), one whose record does not give it refused (rule 3: never taken as the
                // end of the scope).
                let module = self.modules[idx(p)].key;
                let refusal = self.textual_refusal(module);
                self.member_refusal.get_or_insert(refusal);
                return Step::Done(None);
            }
        }
        let Some((owner, pos)) = self.modules[idx(m)].block_at else { return Step::Done(None) };
        if let Some(&o) = self.by_key.get(&owner) {
            self.fill_pending(o);
        }
        let frag = match self.by_key.get(&owner) {
            // A recorded parent must already have answered by its mark above.
            // Its original fragment cannot be reconstructed from the record.
            Some(&o) if matches!(self.modules[idx(o)].answered, Answered::Record(_)) => {
                let module = self.modules[idx(o)].key;
                self.member_refusal.get_or_insert(edit::MemberRefusal::Textual { module });
                return Step::Done(None);
            }
            Some(&o) => Some(self.modules[idx(o)].text).filter(|&t| t != FragId::MAX),
            None => match self.call_ids.get(&owner) {
                Some(&j) if self.items[idx(j)].grown => self.items[idx(j)].expansion,
                Some(&j) if !guess.map_or(false, |g| g.items.contains_key(&j)) => return Step::Wait(Node::Item(j)),
                Some(_) | None => None,
            },
        };
        let Some(f) = frag else { return Step::Done(None) };
        let Some(end) = pos.checked_add(1) else {
            let module = self.modules[idx(m)].key;
            self.member_refusal.get_or_insert(edit::MemberRefusal::Textual { module });
            return Step::Done(None);
        };
        self.modules[idx(m)].mod_line = Some((f, end));
        Step::Done(Some((f, end)))
    }

    /// Item `i` is decided: its growth ends.
    fn settle(&mut self, i: ItemId, o: Outcome) {
        self.settle_with(i, o, &|_, _| false);
    }

    /// Item `i` is decided: if it is a macro call settling to `Outcome::Called(def)` and
    /// `transparent(call, def)` holds (with `textual_log` unarmed), marks it `textual_transparent`
    /// and immediately wakes all `textual_waiters` so subsequent calls in the same fragment
    /// resolve into one parallel expansion wave.
    fn settle_with(&mut self, i: ItemId, o: Outcome, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) {
        let Some(ix) = usize::try_from(i).ok() else {
            return;
        };
        if let Some((at, module)) = self.items.get(ix).and_then(|it| it.call.map(|at| (at, it.module))) {
            if let Some(it) = self.items.get_mut(ix) {
                it.outcome = Some(o);
                it.waits.clear();
            }
            match o {
                // Its expansion is read next; its non-textual waiters wake once it has grown.
                // Never mark calls in block modules (`self.anonymous(module)`) transparent:
                // `statements_as_items` lifts macro calls out of statement/expression bodies
                // (not just item position), so item-position `TextualEffect` does not apply there.
                Outcome::Called(def) => {
                    if self.textual_log.is_none() && !self.anonymous(module) && transparent(at.key, def.key) {
                        let textual_waiters = if let Some(it) = self.items.get_mut(ix) {
                            it.textual_transparent = true;
                            core::mem::replace(&mut it.textual_waiters, GuardedVec::new_in(self.alloc))
                        } else {
                            GuardedVec::new_in(self.alloc)
                        };
                        for &w in textual_waiters.iter() {
                            self.wake(w);
                        }
                    }
                    self.expand_queue.insert(i);
                }
                Outcome::Named(_) | Outcome::Glob(_) | Outcome::Failed(_) | Outcome::Outside | Outcome::Inert => self.grown(i),
            }
            return;
        }
        let it = &mut self.items[idx(i)];
        it.outcome = Some(o);
        it.waits.clear();
        let (m, index, glob) = (it.module, it.index, it.glob);
        let waiters = core::mem::replace(&mut it.waiters, GuardedVec::new_in(self.alloc));
        for &w in waiters.iter() {
            self.wake(w);
        }
        if glob {
            let module = &mut self.modules[idx(m)];
            module.globs_pending -= 1;
            if let Outcome::Glob(src) = o {
                if let Some(&s) = self.by_key.get(&src) {
                    if !(self.modules[idx(s)].foreign && self.plant == CellPlant::DepGlobEmpty) {
                        // A glob of an enum brings its variants at most as widely as declared
                        // (Reference `vis.default`: "Enum variants in a pub enum are also public by
                        // default": a variant is as visible as its enum, never wider).
                        let vis = match self.items[idx(i)].clamp {
                            Some(c) if self.plant != CellPlant::EnumGlobNotClamped => self.narrower(self.items[idx(i)].vis, c, m),
                            Some(_) | None => self.items[idx(i)].vis,
                        };
                        self.modules[idx(m)].edges.insert(index, (s, vis));
                        // The scopes' writing enumerates every name of a glob's source.
                        self.fill_pending(s);
                    }
                }
            }
            if self.modules[idx(m)].globs_pending == 0 {
                for k in 0..self.modules[idx(m)].glob_cells.len() {
                    let c = self.modules[idx(m)].glob_cells[k];
                    self.wake(Node::Cell(c));
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // The loop.

    fn drain_cells(&mut self) {
        while let Some(c) = self.pop_cell() {
            self.step_cell(c);
        }
    }

    /// Runs every import of the crate to its decision. `order` is the order items are first
    /// pushed in: it changes nothing, which the tests check.
    /// The floor's unit, measured on this run's own cell keys: every key probed in a hash map of
    /// them, in a scattered order, `ROUNDS` times. Hundredths of a nanosecond per probe; `now` is
    /// the passed clock in nanoseconds.
    pub(crate) fn probe_cost(&self, now: &dyn Fn() -> u64) -> u64 {
        const ROUNDS: usize = 50;
        let mut map: blaze_hash::HashMap<(ModId, u8, N), CellId, Alloc<'a>> = blaze_hash::HashMap::new_in(self.alloc);
        let mut keys: GuardedVec<'a, (ModId, u8, N)> = GuardedVec::new_in(self.alloc);
        for (id, c) in self.cells.iter().enumerate() {
            let k = (c.module, cell_slot(c.ns, c.layer), c.name);
            map.insert(k, id);
            keys.push(k);
        }
        let n = keys.len();
        if n == 0 {
            return 0;
        }
        // A step coprime with any count below 2^32 that is not a multiple of it.
        let step = if n % 7_919 == 0 { 1 } else { 7_919 };
        let mut sum = 0u64;
        let at = now();
        for r in 0..ROUNDS {
            for j in 0..n {
                let k = &keys[j.wrapping_mul(step).wrapping_add(r) % n];
                sum = sum.wrapping_add(map.get(k).copied().unwrap_or(0).widen_to::<u64>());
            }
        }
        let spent = now().saturating_sub(at);
        core::hint::black_box(sum);
        spent.saturating_mul(100) / n.widen_to::<u64>().saturating_mul(ROUNDS.widen_to::<u64>())
    }

    /// Runs every import and call of the crate to its decision; `expand` is the driver's hook that
    /// expands a resolved call, whose expansion `facts` then hands back.
    pub(crate) fn run<F: ScopeFacts<Name = N>>(&mut self, facts: &F, expand: &dyn Fn(ItemKey, Def), order: &[u32]) -> Result<(), CellError> {
        let expand_batch = |batch: &[(ItemKey, Def)]| {
            for &(call, def) in batch {
                expand(call, def);
            }
        };
        self.run_batched(facts, &expand_batch, order)
    }

    fn enqueue_item(&mut self, i: ItemId) {
        if usize::try_from(i).ok().and_then(|ix| self.items.get(ix)).map_or(false, |it| it.call.is_some()) {
            self.call_queue.insert(i);
        } else {
            self.item_queue.insert(i);
        }
    }

    fn pop_next_item(&mut self) -> Option<ItemId> {
        if self.backward {
            match (self.item_queue.last().copied(), self.call_queue.last().copied()) {
                (Some(a), Some(b)) if b >= a => self.call_queue.pop_last(),
                (Some(_), _) => self.item_queue.pop_last(),
                (None, Some(_)) => self.call_queue.pop_last(),
                (None, None) => None,
            }
        } else {
            match (self.item_queue.first().copied(), self.call_queue.first().copied()) {
                (Some(a), Some(b)) if b <= a => self.call_queue.pop_first(),
                (Some(_), _) => self.item_queue.pop_first(),
                (None, Some(_)) => self.call_queue.pop_first(),
                (None, None) => None,
            }
        }
    }

    /// Runs every import and call of the crate to its decision, handing each wave of
    /// simultaneously-ready resolved macro calls to `expand_batch`.
    pub(crate) fn run_batched<F: ScopeFacts<Name = N>>(
        &mut self,
        facts: &F,
        expand_batch: &dyn Fn(&[(ItemKey, Def)]),
        order: &[u32],
    ) -> Result<(), CellError> {
        // read_fragment queues every import and non-deep call as it is created.
        // Waiters re-enter through wake. Explicit test seeds share the same ordered
        // sets, so pop_next_item still breaks ties by item id in either direction.
        for &i in order {
            if self.is_undecided_node(Node::Item(i), self.cells.len(), self.items.len()) {
                self.enqueue_item(i);
            }
        }
        let transparent = |call: ItemKey, def: ItemKey| facts.call_textual_transparent(call, def);
        self.turn(&transparent, &mut |c: &mut Cells<'a, N>, batch: &[ItemId]| c.expand_calls(facts, expand_batch, batch))
    }

    /// The loop: drain all ready cells and non-blocking `use`/item + macro-call steps across
    /// `item_queue` and `call_queue` before firing `expand_batch`, coalescing simultaneously-ready
    /// macro expansions across modules into wide deterministic parallel waves (Rule 25). Under
    /// `CellPlant::InnerAfterWrite`, flush pending expansions before `item_queue` to preserve the
    /// planted-bug ordering control. At a quiet point decide sinks.
    fn turn(
        &mut self,
        transparent: &dyn Fn(ItemKey, ItemKey) -> bool,
        expand: &mut dyn FnMut(&mut Cells<'a, N>, &[ItemId]) -> Result<(), CellError>,
    ) -> Result<(), CellError> {
        let mut batch: GuardedVec<'a, ItemId> = GuardedVec::new_in(self.alloc);
        loop {
            self.drain_cells();
            if self.plant == CellPlant::InnerAfterWrite && !self.expand_queue.is_empty() {
                while let Some(i) = if self.backward { self.call_queue.pop_last() } else { self.call_queue.pop_first() } {
                    if usize::try_from(i).ok().and_then(|ix| self.items.get(ix)).map_or(false, |it| !it.deep) {
                        self.eval(i, transparent);
                    }
                    self.drain_cells();
                }
                batch.clear();
                while let Some(i) = if self.backward { self.expand_queue.pop_last() } else { self.expand_queue.pop_first() } {
                    batch.push(i);
                }
                expand(self, &batch)?;
                continue;
            }
            if let Some(i) = self.pop_next_item() {
                // A call past the recursion limit is never evaluated (its error is written).
                if usize::try_from(i).ok().and_then(|ix| self.items.get(ix)).map_or(false, |it| !it.deep) {
                    self.eval(i, transparent);
                }
                continue;
            }
            if !self.expand_queue.is_empty() {
                batch.clear();
                while let Some(i) = if self.backward { self.expand_queue.pop_last() } else { self.expand_queue.pop_first() } {
                    batch.push(i);
                }
                expand(self, &batch)?;
                continue;
            }
            if !self.quiet_point(transparent)? {
                self.validate_speculated();
                self.validate_macro_use();
                self.validate_expanded();
                return Ok(());
            }
        }
    }

    /// Asks for a cell after the run (a later reader): decided by the same rules. Every call is
    /// decided by then, so none is left to expand.
    pub(crate) fn ask(&mut self, module: ItemKey, ns: Namespace, name: N) -> Result<Option<Value>, CellError> {
        let Some(&m) = self.by_key.get(&module) else { return Ok(None) };
        let c = self.cell(m, ns, name, Layer::Full);
        self.turn(&|_, _| false, &mut |c: &mut Cells<'a, N>, batch: &[ItemId]| {
            let call = batch
                .first()
                .copied()
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|ix| c.items.get(ix))
                .and_then(|it| it.call)
                .map_or_else(
                    || usize::try_from(c.root).ok().and_then(|r| c.modules.get(r)).map_or(module, |md| md.key),
                    |at| at.key,
                );
            Err(CellError::NotExpanded { call })
        })?;
        Ok(self.cells.get(c).and_then(|cell| cell.value))
    }

    /// Import `index` of fragment `frag`: a module's own text (by the module's key) or a call's
    /// expansion (by the call's key), numbered in that fragment's text, as the seam keys them.
    pub(crate) fn outcome(&self, frag: ItemKey, index: u32) -> Option<Outcome> {
        self.items.get(idx(self.import_at(frag, index)?))?.outcome
    }

    /// The item of import `index` of fragment `frag` (keyed as in `outcome`).
    fn import_at(&self, frag: ItemKey, index: u32) -> Option<ItemId> {
        let f = match self.by_key.get(&frag) {
            Some(&m) => self.modules.get(idx(m))?.text,
            None => self.items.iter().find(|it| it.call.map_or(false, |at| at.key == frag))?.expansion?,
        };
        let found = self.items.iter().enumerate().filter(|(_, it)| it.at == f && it.call.is_none()).nth(idx(index));
        found.and_then(|(i, _)| ItemId::try_from(i).ok())
    }

    /// An R6 error is reported for import `index` of fragment `frag` (keyed as in `outcome`).
    pub(crate) fn import_has_r6(&self, frag: ItemKey, index: u32) -> bool {
        self.import_at(frag, index).map_or(false, |i| self.r6.contains_key(&i))
    }

    /// A call's outcome, by its key.
    pub(crate) fn call_outcome(&self, call: ItemKey) -> Option<Outcome> {
        self.items.iter().find(|it| it.call.map_or(false, |at| at.key == call)).and_then(|it| it.outcome)
    }

    /// Every import's and macro call's answer, in item order: what a caller comparing two
    /// cores on one crate reads.
    pub(crate) fn results(&self) -> impl Iterator<Item = ItemResult<'_, N>> {
        self.items.iter().map(|it| ItemResult {
            module: self.modules[idx(it.module)].key,
            call: it.call.map(|at| at.key),
            kind: it.kind,
            segments: &it.segments,
            glob: it.glob,
            binds: it.binds,
            outcome: it.outcome,
            why: it.why,
        })
    }

    // -----------------------------------------------------------------------------------------
    // Quiet points: cycles (R3) and stalls (R5).

    /// The undecided nodes `n` reads, in a stated order.
    /// `n`'s undecided-or-not inputs in the wait graph. A `Globs` cell's growth (every call of
    /// its module not grown yet) is not listed: `growth` is set to its module instead, whose
    /// one hub node stands for those calls (one edge per cell, not one per cell and call).
    /// `extra` edges are added by the caller.
    fn inputs(&mut self, n: Node, out: &mut GuardedVec<'a, Node>, srcs: &mut GuardedVec<'a, ModId>, growth: &mut Option<ModId>) {
        out.clear();
        *growth = None;
        match n {
            Node::Item(i) => out.extend_from_slice(&self.items[idx(i)].waits),
            Node::Cell(c) => {
                let Cell { module: m, ns, name, layer, .. } = self.cells[c];
                match layer {
                    Layer::Full => {
                        if let Some(named) = self.modules[idx(m)].named.get(&name) {
                            for &i in named.iter() {
                                if self.items[idx(i)].outcome.is_none() {
                                    out.push(Node::Item(i));
                                }
                            }
                        }
                        if out.is_empty() && !self.modules[idx(m)].explicit.contains_key(&(ns, name)) {
                            let g = self.cell(m, ns, name, Layer::Globs);
                            if self.cells[g].value.is_none() {
                                out.push(Node::Cell(g));
                            }
                        }
                    }
                    Layer::Globs => {
                        for &i in self.modules[idx(m)].glob_items.iter() {
                            if self.items[idx(i)].outcome.is_none() {
                                out.push(Node::Item(i));
                            }
                        }
                        // Growth: the module's calls not grown yet, through its hub.
                        if self.plant != CellPlant::CallsNoGrowth {
                            *growth = Some(m);
                        }
                        srcs.clear();
                        srcs.extend(self.modules[idx(m)].edges.values().map(|x| x.0));
                        for &src in srcs.iter() {
                            let s = self.cell(src, ns, name, Layer::Full);
                            if self.cells[s].value.is_none() {
                                out.push(Node::Cell(s));
                            }
                        }
                    }
                }
            }
        }
    }

    /// Condenses the undecided nodes; decides the sinks of cells alone (glob cycles), else
    /// fails the items of the sinks (stalls). `false` when nothing is undecided.
    fn quiet_point(&mut self, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) -> Result<bool, CellError> {
        let mut q = core::mem::replace(&mut self.scratch.quiet, QuietScratch::new_in(self.alloc));
        let res = self.run_quiet_point(&mut q, transparent);
        self.scratch.quiet = q;
        res
    }

    #[inline]
    fn vertex_id(v: QuietVertex, cells_len: usize, items_len: usize) -> Option<usize> {
        match v {
            QuietVertex::Node(Node::Cell(c)) => (c < cells_len).then_some(c),
            QuietVertex::Node(Node::Item(i)) => usize::try_from(i).ok().filter(|&x| x < items_len).map(|x| cells_len + x),
            QuietVertex::Hub(m) => usize::try_from(m).ok().map(|x| cells_len + items_len + x),
        }
    }

    #[inline]
    fn is_undecided_node(&self, n: Node, cells_len: usize, items_len: usize) -> bool {
        match n {
            Node::Cell(c) => c < cells_len && self.cells[c].value.is_none(),
            Node::Item(i) => usize::try_from(i).ok().map_or(false, |x| x < items_len && self.items[x].outcome.is_none() && !self.items[x].deep),
        }
    }

    /// Records an outside dependency `(from, on)` discovered while probing a candidate sink SCC
    /// and registers `from` as a waiter on `on`.
    fn record_extra(&mut self, from: Node, on: Node) {
        let list = self.extra.entry(from).or_insert_with(|| GuardedVec::new_in(self.alloc));
        if let Err(at) = list.binary_search(&on) {
            list.insert_shift(at, on);
            match on {
                Node::Cell(d) => {
                    if let Some(cell) = usize::try_from(d).ok().and_then(|ix| self.cells.get_mut(ix)) {
                        self.stats.waiters += 1;
                        cell.waiters.push(from);
                    }
                }
                Node::Item(j) => {
                    if let Some(item) = usize::try_from(j).ok().and_then(|ix| self.items.get_mut(ix)) {
                        self.stats.waiters += 1;
                        item.waiters.push(from);
                    }
                }
            }
        }
    }

    /// Visits `v` in the on-demand Tarjan walk, pushing its frame and undecided outgoing edges
    /// into `q`. Returns `true` when `self.inputs` created a new cell in `cell_queue` (the caller
    /// yields back to `turn()` so `drain_cells()` decides it first).
    fn visit_quiet_vertex(
        &mut self,
        v: QuietVertex,
        vid: usize,
        epoch: u32,
        next_idx: &mut usize,
        cells_len: usize,
        items_len: usize,
        q: &mut QuietScratch<'a>,
    ) -> bool {
        q.visited_gen[vid] = epoch;
        let idx = *next_idx;
        *next_idx = idx.saturating_add(1);
        q.index[vid] = idx;
        q.low[vid] = idx;
        q.on_stack_gen[vid] = epoch;
        let stack_pos = q.stack.len();
        q.stack.push(v);
        let edge_start = q.adj.len();
        match v {
            QuietVertex::Node(n) => {
                self.stats.quiet_nodes += 1;
                let mut growth = None;
                self.inputs(n, &mut q.buf, &mut q.srcs, &mut growth);
                if !self.cell_queue_is_empty() {
                    return true;
                }
                for &x in q.buf.iter() {
                    if self.is_undecided_node(x, cells_len, items_len) {
                        q.adj.push(QuietVertex::Node(x));
                    }
                }
                if let Some(more) = self.extra.get(&n) {
                    for &x in more.iter() {
                        if self.is_undecided_node(x, cells_len, items_len) {
                            q.adj.push(QuietVertex::Node(x));
                        }
                    }
                }
                if let Some(m) = growth {
                    if let Some(module) = usize::try_from(m).ok().and_then(|mi| self.modules.get(mi)) {
                        let has_call = module.growth_candidates().iter().any(|&j| {
                            usize::try_from(j).ok().map_or(false, |ix| {
                                ix < items_len && !self.items[ix].grown && self.items[ix].outcome.is_none() && !self.items[ix].deep
                            })
                        });
                        if has_call {
                            q.adj.push(QuietVertex::Hub(m));
                        }
                    }
                }
            }
            QuietVertex::Hub(m) => {
                if let Some(module) = usize::try_from(m).ok().and_then(|mi| self.modules.get(mi)) {
                    for &j in module.growth_candidates() {
                        if usize::try_from(j).ok().map_or(false, |ix| {
                            ix < items_len && !self.items[ix].grown && self.items[ix].outcome.is_none() && !self.items[ix].deep
                        }) {
                            q.adj.push(QuietVertex::Node(Node::Item(j)));
                        }
                    }
                }
            }
        }
        let edge_end = q.adj.len();
        q.frames.push(QuietFrame { vid, stack_pos, edge_cursor: edge_start, edge_end });
        false
    }

    /// Finds the next undecided cell or item using `q`'s monotonic cursors.
    fn next_undecided(&self, q: &mut QuietScratch<'a>) -> Option<Node> {
        while q.scan_cell < self.cells.len() {
            let at = q.scan_cell;
            if self.cells[at].value.is_none() {
                return Some(Node::Cell(at));
            }
            q.scan_cell += 1;
        }
        while q.scan_item < self.items.len() {
            let at = q.scan_item;
            if self.items[at].outcome.is_none() && !self.items[at].deep {
                return u32::try_from(at).ok().map(Node::Item);
            }
            q.scan_item += 1;
        }
        None
    }

    /// Ensures `q.base_guess` contains every real node of `q.stack[stack_pos..]` mapped to `None`,
    /// reusing existing entries when the active SCC grows monotonically.
    fn sync_base_guess(&mut self, q: &mut QuietScratch<'a>, stack_pos: usize) {
        let end = q.stack.len();
        let insert_range = |guess: &mut Guess<'a>, slice: &[QuietVertex]| {
            for &v in slice {
                match v {
                    QuietVertex::Node(Node::Cell(c)) => {
                        guess.cells.insert(c, None);
                    }
                    QuietVertex::Node(Node::Item(i)) => {
                        guess.items.insert(i, None);
                    }
                    QuietVertex::Hub(_) => {}
                }
            }
        };
        match q.guess_start {
            Some(prev) if prev == stack_pos && q.guess_end <= end => {
                insert_range(&mut q.base_guess, &q.stack[q.guess_end..end]);
            }
            Some(prev) if stack_pos < prev && q.guess_end <= end => {
                insert_range(&mut q.base_guess, &q.stack[stack_pos..prev]);
                insert_range(&mut q.base_guess, &q.stack[q.guess_end..end]);
            }
            Some(_) | None => {
                q.base_guess.clear();
                insert_range(&mut q.base_guess, &q.stack[stack_pos..end]);
            }
        }
        if q.base_guess.epoch == 0 {
            q.base_guess.epoch = self.next_guess_epoch();
        }
        q.guess_start = Some(stack_pos);
        q.guess_end = end;
    }

    /// Feeds newly discovered outside waits (`q.discovered`) back into the live Tarjan frame `vid`,
    /// avoiding any restart of the quiet point. Returns:
    /// - `Ok(Feed::Yield)` when a wait refers to a newly created or already-decided node,
    /// - `Ok(Feed::Explore)` when unvisited neighbors were queued on the top frame,
    /// - `Ok(Feed::Ancestors)` when all waits were ancestors already on the Tarjan stack (`low < index`),
    /// - `Err(NoFixpoint)` defensively if a wait somehow pointed back inside the active SCC.
    fn feed_discovered(
        &self,
        vid: usize,
        epoch: u32,
        cells_len: usize,
        items_len: usize,
        stack_pos: usize,
        q: &mut QuietScratch<'a>,
    ) -> Result<FeedOutcome, CellError> {
        let new_start = q.adj.len();
        for &on in q.discovered.iter() {
            if !self.is_undecided_node(on, cells_len, items_len) {
                q.discovered.clear();
                return Ok(FeedOutcome::Yield);
            }
            let on_v = QuietVertex::Node(on);
            let Some(on_vid) = Self::vertex_id(on_v, cells_len, items_len) else {
                q.discovered.clear();
                return Ok(FeedOutcome::Yield);
            };
            if q.visited_gen[on_vid] != epoch {
                q.adj.push(on_v);
            } else if q.on_stack_gen[on_vid] == epoch {
                q.low[vid] = q.low[vid].min(q.index[on_vid]);
            }
        }
        q.discovered.clear();
        let new_end = q.adj.len();
        if new_end > new_start {
            if let Some(frame) = q.frames.last_mut() {
                frame.edge_cursor = new_start;
                frame.edge_end = new_end;
            }
            return Ok(FeedOutcome::Explore);
        }
        if q.low[vid] == q.index[vid] {
            let module = q.stack[stack_pos..].iter().find_map(|v| match *v {
                QuietVertex::Node(Node::Cell(c)) => self.cells.get(c).map(|c| self.modules[idx(c.module)].key),
                QuietVertex::Node(Node::Item(i)) => usize::try_from(i).ok().and_then(|x| self.items.get(x)).map(|it| self.modules[idx(it.module)].key),
                QuietVertex::Hub(m) => usize::try_from(m).ok().and_then(|x| self.modules.get(x)).map(|md| md.key),
            }).unwrap_or_else(|| self.modules[idx(self.root)].key);
            return Err(CellError::NoFixpoint { module, cells: q.stack.len().saturating_sub(stack_pos) });
        }
        Ok(FeedOutcome::Ancestors)
    }

    fn run_quiet_point(&mut self, q: &mut QuietScratch<'a>, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) -> Result<bool, CellError> {
        let Some(start) = self.next_undecided(q) else {
            return Ok(false);
        };
        self.stats.quiet_points += 1;
        let cells_len = self.cells.len();
        let items_len = self.items.len();
        // Cell and item vertices use the snapshot lengths checked by vertex_id.
        // Hubs are existing modules with live calls. All five scratch columns
        // are grown together by next_epoch before any DFS visit.
        let total_verts = cells_len.checked_add(items_len).and_then(|n| n.checked_add(self.modules.len())).ok_or_else(|| {
            let module = self.modules[idx(self.root)].key;
            CellError::Facts { module, error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method: "quiet vertex count", item: module }) }
        })?;
        let epoch = q.next_epoch(total_verts);
        q.stack.clear();
        q.frames.clear();
        q.adj.clear();
        q.discovered.clear();
        q.sink_members.clear();
        q.guess_start = None;
        q.guess_end = 0;

        let start_v = QuietVertex::Node(start);
        let Some(start_vid) = Self::vertex_id(start_v, cells_len, items_len) else {
            return Ok(false);
        };
        let mut next_idx = 0usize;
        if self.visit_quiet_vertex(start_v, start_vid, epoch, &mut next_idx, cells_len, items_len, q) {
            return Ok(true);
        }

        while let Some(top) = q.frames.last_mut() {
            if top.edge_cursor < top.edge_end {
                let cursor = top.edge_cursor;
                top.edge_cursor += 1;
                let cur_vid = top.vid;
                let Some(&w) = q.adj.get(cursor) else { continue };
                let Some(w_vid) = Self::vertex_id(w, cells_len, items_len) else { continue };
                if q.visited_gen[w_vid] != epoch {
                    if self.visit_quiet_vertex(w, w_vid, epoch, &mut next_idx, cells_len, items_len, q) {
                        return Ok(true);
                    }
                } else if q.on_stack_gen[w_vid] == epoch {
                    q.low[cur_vid] = q.low[cur_vid].min(q.index[w_vid]);
                }
                continue;
            }
            let vid = top.vid;
            let stack_pos = top.stack_pos;
            if q.low[vid] == q.index[vid] {
                // Candidate sink SCC: because no SCC has been popped yet in this quiet point, every
                // visited vertex is still on `q.stack`, so any newly discovered outside wait is
                // either unvisited or an ancestor already on `q.stack`.
                //
                // Phase A: incremental Round-1 closure check at bottom (`None`). A node that
                // passed Round 1 on `S` read nothing outside `S` and stays closed for any superset
                // `S' >= S` at bottom `None`, so each node is checked at most once per quiet point.
                self.sync_base_guess(q, stack_pos);
                q.discovered.clear();
                for idx in stack_pos..q.stack.len() {
                    let QuietVertex::Node(n) = q.stack[idx] else { continue };
                    let Some(n_vid) = Self::vertex_id(QuietVertex::Node(n), cells_len, items_len) else { continue };
                    if q.passed_r1_gen[n_vid] == epoch {
                        continue;
                    }
                    match self.member_step(n, &q.base_guess) {
                        Step::Done(_) => {
                            if !self.cell_queue_is_empty() {
                                return Ok(true);
                            }
                            q.passed_r1_gen[n_vid] = epoch;
                        }
                        Step::Wait(on) => {
                            self.record_extra(n, on);
                            if !self.cell_queue_is_empty() {
                                return Ok(true);
                            }
                            q.discovered.push(on);
                        }
                    }
                }
                if !q.discovered.is_empty() {
                    match self.feed_discovered(vid, epoch, cells_len, items_len, stack_pos, q)? {
                        FeedOutcome::Yield => return Ok(true),
                        FeedOutcome::Explore => continue,
                        FeedOutcome::Ancestors => {}
                    }
                } else {
                    // Phase B: all nodes in this candidate sink SCC passed Round 1 with zero
                    // outside waits. Run the full least fixed point and conclude.
                    q.sink_members.clear();
                    for &v in &q.stack[stack_pos..] {
                        if let QuietVertex::Node(n) = v {
                            q.sink_members.push(n);
                        }
                    }
                    if q.sink_members.is_empty() {
                        q.frames.pop();
                        continue;
                    }
                    if self.plant == CellPlant::StallFailsAll
                        && q.sink_members.iter().any(|n| matches!(n, Node::Item(_)))
                    {
                        // The planted R5 bug: a stall fails every undecided item.
                        self.stats.stalls += 1;
                        for i in 0..self.items.len() {
                            if self.items[i].outcome.is_none() && !self.items[i].deep {
                                if let Ok(id) = u32::try_from(i) {
                                    self.stats.stalled_items += 1;
                                    self.settle(id, Outcome::Failed(Unresolved::NotFound));
                                }
                            }
                        }
                        return Ok(true);
                    }
                    let mut guess = core::mem::replace(&mut self.scratch.fixpoint, Guess::new_in(self.alloc));
                    let fp = self.fixpoint_step(&q.sink_members, &mut guess);
                    let res = match fp {
                        Ok(FixpointStep::Converged) => {
                            let concluded = self.conclude_with(&q.sink_members, &guess, transparent);
                            self.scratch.fixpoint = guess;
                            concluded?;
                            return Ok(true);
                        }
                        Ok(FixpointStep::Outside(n, on)) => {
                            self.scratch.fixpoint = guess;
                            self.record_extra(n, on);
                            if !self.cell_queue_is_empty() {
                                return Ok(true);
                            }
                            q.discovered.clear();
                            q.discovered.push(on);
                            self.feed_discovered(vid, epoch, cells_len, items_len, stack_pos, q)
                        }
                        Err(e) => {
                            self.scratch.fixpoint = guess;
                            return Err(e);
                        }
                    }?;
                    match res {
                        FeedOutcome::Yield => return Ok(true),
                        FeedOutcome::Explore => continue,
                        FeedOutcome::Ancestors => {}
                    }
                }
            }
            q.frames.pop();
            if let Some(parent) = q.frames.last() {
                let p_vid = parent.vid;
                q.low[p_vid] = q.low[p_vid].min(q.low[vid]);
            }
        }
        Ok(true)
    }

    /// One evaluation of `n` under `guess` (a group's member, or a node on D116's walk): the
    /// value it takes as a guess (not found as the bottom), or the undecided node it read.
    fn member_step(&mut self, n: Node, guess: &Guess<'a>) -> Step<GuessStep> {
        match n {
            Node::Cell(c) => match self.cell_value(c, Some(guess), Skip::No) {
                Step::Done(v) => Step::Done(GuessStep::Cell(Some(v).filter(|v| *v != Value::NotFound))),
                Step::Wait(on) => Step::Wait(on),
            },
            Node::Item(i) => match self.try_item(i, Some(guess), Hold::Undecided) {
                Step::Done(o) => Step::Done(GuessStep::Item(Some(o))),
                Step::Wait(on) => Step::Wait(on),
            },
        }
    }

    /// Computes the least fixed point of `members` inside `guess`, stopping immediately if a
    /// member reads an undecided node outside `members` (e.g. a glob edge that rose in round 2+).
    fn fixpoint_step(&mut self, members: &[Node], guess: &mut Guess<'a>) -> Result<FixpointStep, CellError> {
        guess.clear();
        for &n in members {
            match n {
                Node::Cell(c) => {
                    guess.cells.insert(c, None);
                }
                Node::Item(i) => {
                    guess.items.insert(i, None);
                }
            }
        }
        guess.epoch = self.next_guess_epoch();
        // Each value only rises (nothing, found with a wider visibility, ambiguous), so the
        // rounds are bounded by a few per member.
        let bound = members.len().saturating_mul(4).saturating_add(4);
        let mut rounds = 0;
        loop {
            let mut changed = false;
            for &n in members {
                let step = self.member_step(n, guess);
                let on = match step {
                    Step::Wait(on) => on,
                    Step::Done(GuessStep::Cell(v)) => {
                        if let Node::Cell(c) = n {
                            if guess.cells.insert(c, v) != Some(v) {
                                changed = true;
                            }
                        }
                        continue;
                    }
                    Step::Done(GuessStep::Item(o)) => {
                        if let Node::Item(i) = n {
                            if guess.items.insert(i, o) != Some(o) {
                                changed = true;
                            }
                        }
                        continue;
                    }
                };
                return Ok(FixpointStep::Outside(n, on));
            }
            if !changed {
                return Ok(FixpointStep::Converged);
            }
            rounds += 1;
            if rounds > bound {
                let Some(&first) = members.first() else { return Ok(FixpointStep::Converged) };
                let module = match first {
                    Node::Cell(c) => self.modules[idx(self.cells[c].module)].key,
                    Node::Item(i) => self.modules[idx(self.items[idx(i)].module)].key,
                };
                return Err(CellError::NoFixpoint { module, cells: members.len() });
            }
        }
    }

    /// A group at its least fixed point `guess` is decided: a stall with calls, or every member
    /// (shared by the quiet point and D116's walk). R5's "only the members that resolved are
    /// decided that round" needs no round here: `guess` is the group's least fixed point, so
    /// what the resolved members bring is already read by the rest (d116-decide-4: without the
    /// round, 0 differences on std's 12 crates and tempo's 506).
    fn conclude(&mut self, members: &[Node], guess: &Guess<'a>) -> Result<(), CellError> {
        self.conclude_with(members, guess, &|_, _| false)
    }

    fn conclude_with(&mut self, members: &[Node], guess: &Guess<'a>, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) -> Result<(), CellError> {
        let has_call = members.iter().any(|&n| matches!(n, Node::Item(i) if self.items[idx(i)].call.is_some()));
        if has_call {
            return self.stall_with_calls(members, guess, transparent);
        }
        // Decided: a group holding an import is a stall (R5), one of cells alone a glob cycle.
        if guess.items.is_empty() {
            self.stats.cycle_passes += 1;
            self.stats.cycle_cells += members.len().widen_to::<u64>();
            self.stats.largest_cycle = self.stats.largest_cycle.max(members.len().widen_to::<u64>());
        } else {
            self.stats.stalls += 1;
        }
        for &n in members {
            match n {
                Node::Cell(c) => {
                    let v = guess.cells.get(&c).copied().flatten().unwrap_or(Value::NotFound);
                    let v = if self.plant == CellPlant::CycleNotFound { Value::NotFound } else { v };
                    self.decide(c, v);
                }
                Node::Item(_) => {}
            }
        }
        for &n in members {
            if let Node::Item(i) = n {
                let o = guess.items.get(&i).copied().flatten().unwrap_or(Outcome::Failed(Unresolved::NotFound));
                if o == Outcome::Failed(Unresolved::NotFound) {
                    self.stats.stalled_items += 1;
                }
                self.settle(i, o);
            }
        }
        Ok(())
    }

    /// Reference `names.resolution.expansion.speculation`: "Once the crate has been fully
    /// expanded, all speculative import resolutions are validated to ensure that macro
    /// expansion did not introduce any new ambiguities." What each stalled call took while its
    /// module's globs were weakly undecided is read again in the module's `Globs` cell: a
    /// candidate the globs brought must be their answer still; beside an outer scope's the
    /// globs bring nothing, or that same definition (D57). Anything else is the error at the
    /// call (`...ambiguity.glob-vs-outer`).
    fn validate_speculated(&mut self) {
        if self.plant == CellPlant::SpeculationUnchecked {
            return;
        }
        for k in 0..self.speculated.len() {
            let (i, g, def, globbed) = self.speculated[k];
            match self.cells[g].value {
                Some(Value::Found(d, _)) if d == def => {}
                Some(Value::NotFound) if !globbed => {}
                // Unknown here, or not decided: no other answer is shown.
                Some(Value::Outside) | None => {}
                Some(v @ (Value::Found(..) | Value::Ambiguous(..) | Value::NotFound)) => {
                    // The globs' answer now: another definition beside the one taken, or none
                    // (the candidate the stall took is gone, no second definition to name).
                    let second = match v {
                        Value::Found(d, _) | Value::Ambiguous(d, _) => Some(d),
                        Value::NotFound | Value::Outside => None,
                    };
                    let c = &self.cells[g];
                    let e = EarlyAmbiguity { ns: c.ns, name: c.name, kind: AmbiguityKind::GlobVsOuter, first: def, second };
                    self.r6_error(i, e);
                }
            }
        }
    }

    /// Revalidates speculative outer-macro selections (from a weak stall or an earlier crate-root
    /// call) once crate-root macro expansion has settled: if a macro-expanded `#[macro_use] extern
    /// crate` now resolves `name` to a different outer macro definition, records an R6 ambiguity
    /// rather than silently keeping the stale candidate.
    fn validate_macro_use(&mut self) {
        if !self.outer.macro_use_changed || self.macro_use_watches.is_empty() {
            return;
        }
        for k in 0..self.macro_use_watches.len() {
            let Some(&(u, name, od, sub)) = self.macro_use_watches.get(k) else { continue };
            let caller = self.items[idx(u)].module;
            if let Step::Done(Some(Value::Found(new_def, _) | Value::Ambiguous(new_def, _))) = self.outer_of(caller, Namespace::Macros, name, sub, None) {
                if new_def != od {
                    self.r6_error(u, EarlyAmbiguity {
                        ns: Namespace::Macros,
                        name,
                        kind: AmbiguityKind::MoreExpandedVsOuter,
                        first: od,
                        second: Some(new_def),
                    });
                }
            }
        }
    }

    /// GlobVsExpanded, when the run ends: each use whose plain first segment took a name an
    /// expansion wrote into its module ([`Cells::first_segment`] records it) is the error where
    /// the module's globs, decided now, bring a different definition of the name (the Reference
    /// `names.resolution.expansion.expansion-order-stability`, quoted there). Globs bringing
    /// nothing or the same definition are no other candidate (D57); a `Globs` cell unknown here
    /// (`Outside`) or not decided shows nothing. Idempotent: `ask` runs the loop's end again.
    fn validate_expanded(&mut self) {
        for (&key, &(name, def, g)) in self.expanded_uses.iter() {
            match self.cells[g].value {
                Some(Value::Found(gd, _) | Value::Ambiguous(gd, _)) if gd != def => {
                    self.glob_vs_expanded.insert(key, (name, def, gd));
                }
                Some(Value::Found(..) | Value::Ambiguous(..) | Value::NotFound | Value::Outside) | None => {}
            }
        }
    }

    /// A stalled call's answer with a weakly undecided scope not holding its lookup
    /// ([`Hold::NamedImport`]): `calls`, the stalled group's calls, add nothing (a call of the
    /// group before it in the text is weak too); every other read is of a decided cell. What
    /// the lookup took is left in `self.taken`. The call's own wait list is put back.
    fn stalled_call(&mut self, i: ItemId, calls: &Guess<'a>) -> Step<Outcome> {
        self.taken.clear();
        let waits = core::mem::replace(&mut self.items[idx(i)].waits, GuardedVec::new_in(self.alloc));
        let step = self.try_item(i, Some(calls), Hold::NamedImport);
        self.items[idx(i)].waits = waits;
        step
    }

    /// R5 over a sink holding a macro call, its least fixed point `guess` computed with the
    /// group's calls adding nothing. Imports the guess resolves are decided first, alone (what
    /// they bring may answer the rest); else the stall: every call fails as not found (none is
    /// decided by a guess) but one whose textual read waits on a call of the group (spared this
    /// round: the earlier call fails first), every import takes its guess,
    /// and the cells are decided only when no call was spared (a spared call may still write).
    fn stall_with_calls(&mut self, members: &[Node], guess: &Guess<'a>, transparent: &dyn Fn(ItemKey, ItemKey) -> bool) -> Result<(), CellError> {
        let mut s = core::mem::replace(&mut self.scratch.stall, StallScratch::new_in(self.alloc));
        let res = self.stall_with_calls_in(members, guess, &mut s, transparent);
        self.scratch.stall = s;
        res
    }

    fn stall_with_calls_in(
        &mut self,
        members: &[Node],
        guess: &Guess<'a>,
        s: &mut StallScratch<'a, N>,
        transparent: &dyn Fn(ItemKey, ItemKey) -> bool,
    ) -> Result<(), CellError> {
        let alloc = self.alloc;
        // Calls are never decided from a guess: R5 fails them (the reference's sinks), and one
        // resolving under the guess would expand before an earlier call failed.
        s.picked.clear();
        // The group's calls, adding nothing: what a stalled call is asked under.
        s.calls.clear();
        for &n in members {
            if let Node::Item(i) = n {
                if self.items[idx(i)].call.is_some() {
                    s.calls.items.insert(i, None);
                }
            }
        }
        s.calls.epoch = self.next_guess_epoch();
        // What the picked calls took: kept with them (`taken` is one call's at a time).
        s.kept.clear();
        let queued = self.cell_queue_len();
        self.scratch.weak_cache.begin();
        for &n in members {
            let Node::Item(i) = n else { continue };
            if self.items[idx(i)].call.is_none() {
                // An import: R5 as in `fixpoint`, its guess when the guess resolves it.
                if let Some(&Some(o @ (Outcome::Named(_) | Outcome::Glob(_) | Outcome::Outside))) = guess.items.get(&i) {
                    s.picked.push((i, o));
                }
                continue;
            }
            // A call: the one rule of `first_segment` under `Hold::NamedImport`. A scope that is
            // only weakly undecided does not hold its lookup (core's `core_arch`: a
            // `#[derive(Clone)]` in a module whose globs wait on its own derives takes the
            // standard prelude's; `cfg_select!` there is unknown, never failed), and nothing
            // else is guessed: every later segment is read from a decided cell.
            if let Step::Done(o @ (Outcome::Called(_) | Outcome::Inert | Outcome::Outside)) = self.stalled_call(i, &s.calls) {
                s.picked.push((i, o));
                for &taken in self.taken.iter() {
                    s.kept.push((i, taken));
                }
            }
        }
        self.scratch.weak_cache.end();
        self.taken.clear();
        if let Some(e) = self.weak_error.take() {
            return Err(e);
        }
        if !s.picked.is_empty() {
            self.stats.stalls += 1;
            for &(i, t) in s.kept.iter() {
                match t {
                    Taken::Watch(m, ns, name, def, kind) => self.watches.entry((m, ns, name)).or_insert_with(|| GuardedVec::new_in(alloc)).push((i, def, kind)),
                    Taken::Globs(g, def, globbed) => self.speculated.push((i, g, def, globbed)),
                    Taken::MacroUseWatch(name, def, sub) => self.macro_use_watches.push((i, name, def, sub)),
                    Taken::Error(e) => self.r6_error(i, e),
                }
            }
            for &(i, o) in s.picked.iter() {
                self.settle_with(i, o, transparent);
            }
            return Ok(());
        }
        if self.cell_queue_len() != queued {
            // A stalled call's lookup made a cell no evaluation had made yet: it is tried
            // first, and the group is asked again (a cell is made once, so this ends).
            return Ok(());
        }
        s.spared.clear();
        s.spared_set.clear();
        s.blocking.clear();
        if self.plant != CellPlant::StallSparesNone {
            for &n in members {
                let Node::Item(i) = n else { continue };
                let Some(at) = self.items[idx(i)].call else { continue };
                let it = &self.items[idx(i)];
                let (PathKind::Plain, [name]) = (it.kind, it.segments.as_slice()) else { continue };
                let name = *name;
                if let Step::Wait(w) = self.textual(at.frag, at.pos, name, Some(at.shape), None) {
                    let in_members = match w {
                        Node::Item(j) => guess.items.contains_key(&j),
                        Node::Cell(c) => guess.cells.contains_key(&c),
                    };
                    if in_members {
                        s.spared.push(i);
                        s.spared_set.insert(i, ());
                        if let Node::Item(j) = w {
                            s.blocking.push(j);
                        }
                    }
                }
            }
        }
        // R5 (2026-11-16): a round that spares a call fails only the calls the spared calls'
        // textual reads wait on; every other member is tried again with the facts.
        if !s.spared.is_empty() {
            s.blocking.retain(|j| !s.spared_set.contains_key(j));
            s.blocking.sort_unstable();
            s.blocking.dedup();
            if !s.blocking.is_empty() {
                self.stats.stalls += 1;
                self.stats.spared += s.spared.len().widen_to::<u64>();
                for &j in s.blocking.iter() {
                    self.stats.stalled_items += 1;
                    self.settle(j, Outcome::Failed(Unresolved::NotFound));
                }
                return Ok(());
            }
        }
        let failing = members.iter().filter(|n| matches!(n, Node::Item(i) if !s.spared_set.contains_key(i))).count();
        if failing == 0 {
            let Some(&first) = members.first() else { return Ok(()) };
            let module = match first {
                Node::Cell(c) => self.modules[idx(self.cells[c].module)].key,
                Node::Item(i) => self.modules[idx(self.items[idx(i)].module)].key,
            };
            return Err(CellError::AllSpared { module });
        }
        self.stats.stalls += 1;
        self.stats.spared += s.spared.len().widen_to::<u64>();
        if s.spared.is_empty() {
            for &n in members {
                if let Node::Cell(c) = n {
                    let v = guess.cells.get(&c).copied().flatten().unwrap_or(Value::NotFound);
                    self.decide(c, v);
                }
            }
        }
        for &n in members {
            let Node::Item(i) = n else { continue };
            if s.spared_set.contains_key(&i) {
                continue;
            }
            let o = if self.items[idx(i)].call.is_some() {
                Outcome::Failed(Unresolved::NotFound)
            } else {
                guess.items.get(&i).copied().flatten().unwrap_or(Outcome::Failed(Unresolved::NotFound))
            };
            if o == Outcome::Failed(Unresolved::NotFound) {
                self.stats.stalled_items += 1;
            }
            self.settle(i, o);
        }
        Ok(())
    }
}

/// Outcome of feeding newly discovered outside waits back into the live Tarjan walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FeedOutcome {
    Yield,
    Explore,
    Ancestors,
}

/// Outcome of [`Cells::fixpoint_step`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FixpointStep {
    Converged,
    Outside(Node, Node),
}

#[cfg(test)]
mod textual_transparency_tests {
    use core::cell::RefCell;

    use blaze_id::{CrateItemKey, ItemKey};
    use crate::guarded::GuardedVec;
    use blaze_surface::{CrateRootBuilder, DeclsBuilder, ExpandedDecls, ModuleInfo, SurfaceError};

    use super::{CellError, Cells, Outcome};
    use crate::facts::ScopeFacts;
    use crate::tests::{N, V, World};
    use crate::{CallShape, Def, Edition, Namespace};

    /// Wraps [`World`] and overrides [`ScopeFacts::call_textual_transparent`] via `allow`.
    struct TransparentFacts<'w, F: Fn(ItemKey, ItemKey) -> bool> {
        world: &'w World,
        allow: F,
    }

    impl<F: Fn(ItemKey, ItemKey) -> bool> ScopeFacts for TransparentFacts<'_, F> {
        type Name = N;

        fn module(&self, module: ItemKey) -> Result<ModuleInfo<N>, SurfaceError> {
            ScopeFacts::module(self.world, module)
        }

        fn module_with_origin(&self, module: ItemKey) -> Result<(ModuleInfo<N>, crate::blocks::ModuleOrigin), SurfaceError> {
            self.world.module_with_origin(module)
        }

        fn with_decls<R>(&self, module: ItemKey, f: impl FnOnce(&DeclsBuilder<'_, N>) -> R) -> Result<R, SurfaceError> {
            self.world.with_decls(module, f)
        }

        fn with_crate_root<R>(&self, krate: CrateItemKey, f: impl FnOnce(&CrateRootBuilder<'_, N>) -> R) -> Result<R, SurfaceError> {
            self.world.with_crate_root(krate, f)
        }

        fn with_expansion<R>(&self, call: ItemKey, f: impl FnOnce(Option<&ExpandedDecls<'_, N>>) -> R) -> Result<R, SurfaceError> {
            self.world.with_expansion(call, f)
        }

        fn derive_helpers(&self, derive: ItemKey, out: &mut GuardedVec<'_, N>) -> Result<(), SurfaceError> {
            self.world.derive_helpers(derive, out)
        }

        fn call_textual_transparent(&self, call: ItemKey, def: ItemKey) -> bool {
            (self.allow)(call, def)
        }
    }

    /// (a) 12 consecutive `rgtest!`-style macro calls resolve & expand in ONE wave (`batch.len() == 12`),
    /// both in forward and backward evaluation order.
    #[test]
    fn consecutive_transparent_calls_batch_into_single_wave() {
        let heap = blaze_own::testing::heap();
        let mut w = World::new();
        let root = w.root(1, Edition::E2021);
        let rgtest = w.rules(root, "rgtest");
        let names = ["t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8", "t9", "t10", "t11"];
        let mut fns = GuardedVec::new_in(heap.alloc());
        for name in names {
            let call = w.call(root, "rgtest", CallShape::FnLike);
            fns.push(w.fun(call, name, V::Priv));
        }

        for backward in [false, true] {
            w.expanded.borrow_mut().clear();
            let facts = TransparentFacts { world: &w, allow: |_, def| def == rgtest };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            cells.backward = backward;
            let wave_sizes: RefCell<GuardedVec<'_, usize>> = RefCell::new(GuardedVec::new_in(heap.alloc()));
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                wave_sizes.borrow_mut().push(batch.len());
                for &(call, _) in batch {
                    w.expanded.borrow_mut().insert(call);
                }
            };
            cells.run_batched(&facts, &expand_batch, &[]).expect("run_batched");
            assert_eq!(
                wave_sizes.borrow().as_slice(),
                &[12],
                "backward={backward}: all 12 transparent calls must expand in 1 wave"
            );
            for (name, expected_fn) in names.iter().zip(fns.iter().copied()) {
                let got = cells.ask(root, Namespace::Values, name).expect("ask");
                assert!(
                    matches!(got, Some(super::Value::Found(d, _)) if d.key == expected_fn),
                    "backward={backward}: expected {name} to resolve to {expected_fn:?}, got {got:?}"
                );
            }
        }
    }

    /// (b) A `macro_rules!`-emitting macro is NOT transparent: it serializes properly so the
    /// shadowed `macro_rules!` it emits is seen by later calls identically to serial resolution.
    #[test]
    fn rules_emitting_macro_serializes_and_shadows_later_calls() {
        let mut w = World::new();
        let root = w.root(1, Edition::E2021);
        let old_m = w.rules(root, "m");
        let redef = w.rules(root, "redefine_m");

        // Call 1 (transparent): calls `m!` -> resolves to `old_m`.
        let c1 = w.call(root, "m", CallShape::FnLike);
        let f1 = w.fun(c1, "from_old", V::Priv);
        // Call 2 (NOT transparent): calls `redefine_m!` -> emits a new `macro_rules! m` (`new_m`).
        let c2 = w.call(root, "redefine_m", CallShape::FnLike);
        let new_m = w.rules(c2, "m");
        // Call 3 (transparent): calls `m!` -> MUST wait for `c2` to expand and resolve to `new_m`!
        let c3 = w.call(root, "m", CallShape::FnLike);
        let f3 = w.fun(c3, "from_new", V::Priv);

        let heap = blaze_own::testing::heap();
        for backward in [false, true] {
            w.expanded.borrow_mut().clear();
            let facts = TransparentFacts {
                world: &w,
                allow: |_, def| def == old_m || def == new_m,
            };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            cells.backward = backward;
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(call, _) in batch {
                    w.expanded.borrow_mut().insert(call);
                }
            };
            cells.run_batched(&facts, &expand_batch, &[]).expect("run_batched");
            assert!(
                matches!(cells.call_outcome(c1), Some(Outcome::Called(d)) if d.key == old_m),
                "backward={backward}: c1 must call old_m"
            );
            assert!(
                matches!(cells.call_outcome(c2), Some(Outcome::Called(d)) if d.key == redef),
                "backward={backward}: c2 must call redefine_m"
            );
            assert!(
                matches!(cells.call_outcome(c3), Some(Outcome::Called(d)) if d.key == new_m),
                "backward={backward}: c3 must see shadowed new_m emitted by c2"
            );
            assert!(matches!(cells.ask(root, Namespace::Values, "from_old").expect("ask"), Some(super::Value::Found(d, _)) if d.key == f1));
            assert!(matches!(cells.ask(root, Namespace::Values, "from_new").expect("ask"), Some(super::Value::Found(d, _)) if d.key == f3));
        }
    }

    /// (c) Runtime soundness proof (Rule 3): if a lie is injected claiming a call is
    /// `textual_transparent` when its expansion emits `Slot::Rules`, `Slot::Mod(_, true)`, or a
    /// non-transparent `Slot::Call`, `Cells::run_batched` fails with `CellError::TextualEffectViolated`.
    #[test]
    fn textual_effect_violated_fires_on_injected_lies() {
        let heap = blaze_own::testing::heap();
        // Case 1: Lie claims a macro emitting `Slot::Rules` is transparent.
        {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            let liar = w.rules(root, "liar");
            let call = w.call(root, "liar", CallShape::FnLike);
            let _sneaky = w.rules(call, "sneaky");
            let facts = TransparentFacts { world: &w, allow: |_, def| def == liar };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            let err = cells.run_batched(&facts, &expand_batch, &[]).expect_err("must detect Slot::Rules violation");
            assert!(matches!(err, CellError::TextualEffectViolated { call: got, why: "slot_rules" } if got == call), "{err}");
        }

        // Case 2: Lie claims a macro emitting `#[macro_use] mod` (`Slot::Mod(_, true)`) is transparent.
        {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            let liar = w.rules(root, "liar");
            let call = w.call(root, "liar", CallShape::FnLike);
            let _child = w.module_with(call, "sub", V::Priv, true, false);
            let facts = TransparentFacts { world: &w, allow: |_, def| def == liar };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            let err = cells.run_batched(&facts, &expand_batch, &[]).expect_err("must detect #[macro_use] mod violation");
            assert!(matches!(err, CellError::TextualEffectViolated { call: got, why: "macro_use_mod" } if got == call), "{err}");
        }

        // Case 3: Lie claims a macro emitting a non-transparent `Slot::Call` is transparent.
        {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            let liar = w.rules(root, "liar");
            let _opaque = w.rules(root, "opaque");
            let call = w.call(root, "liar", CallShape::FnLike);
            let nested_call = w.call(call, "opaque", CallShape::FnLike);
            let _sneaky = w.rules(nested_call, "sneaky");
            let facts = TransparentFacts { world: &w, allow: |_, def| def == liar };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            let err = cells.run_batched(&facts, &expand_batch, &[]).expect_err("must detect non-transparent nested Slot::Call violation");
            assert!(
                matches!(err, CellError::TextualEffectViolated { call: got, why: "nested_call_not_transparent" } if got == nested_call),
                "{err}"
            );
        }
    }

    /// (d) Block-module (`__blaze_block_*`) calls are NEVER marked `textual_transparent`, even if
    /// `call_textual_transparent` returns `true` (e.g. a macro whose item-position analysis skipped
    /// a `BodyBrace` that `statements_as_items` lifts in a block module): no false
    /// `TextualEffectViolated` fires and later calls still serialize properly.
    #[test]
    fn block_module_calls_are_never_textual_transparent() {
        let heap = blaze_own::testing::heap();
        let mut w = World::new();
        let root = w.root(1, Edition::E2021);
        let stmt_mac = w.rules(root, "stmt_mac");
        let _inner_opaque = w.rules(root, "inner_opaque");
        let blk = w.block(root, "__blaze_block_0");
        let call = w.call(blk, "stmt_mac", CallShape::FnLike);
        let nested_call = w.call(call, "inner_opaque", CallShape::FnLike);
        let _sneaky = w.rules(nested_call, "sneaky");
        // Even though `allow` claims `stmt_mac` is transparent, `call` lives in `__blaze_block_0`.
        let facts = TransparentFacts { world: &w, allow: |_, def| def == stmt_mac };
        let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
        let expand_batch = |batch: &[(ItemKey, Def)]| {
            for &(c, _) in batch {
                w.expanded.borrow_mut().insert(c);
            }
        };
        cells.run_batched(&facts, &expand_batch, &[]).expect("block-module call must not violate transparency");
        assert!(w.expanded.borrow().contains(&call), "outer block-module call must expand");
        assert!(w.expanded.borrow().contains(&nested_call), "nested call in block module must expand without violation");
    }

    /// (e) `KEEP_ITEM` (`CallRole::Keep`) emitted inside a `textual_transparent` expansion
    /// succeeds when `call_textual_transparent(_, KEEP_ITEM.key)` returns `true`, and still checks
    /// `KEEP_ITEM`'s own expansion fragment inductively.
    #[test]
    fn keep_item_inside_transparent_expansion_is_accepted_and_checked() {
        let heap = blaze_own::testing::heap();
        let push_keep = |w: &mut World, at: ItemKey, item: u32| -> ItemKey {
            let k = w.call_on(at, "derive", CallShape::Attr, Some(item));
            if let Some(last) = w.decls.get_mut(&at).and_then(|d| d.0.calls.last_mut()) {
                last.role = blaze_surface::CallRole::Keep;
            }
            k
        };
        // Clean `KEEP_ITEM` expansion succeeds.
        {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            let s_mac = w.rules(root, "s");
            let call = w.call(root, "s", CallShape::FnLike);
            let keep = push_keep(&mut w, call, 0);
            let kept_struct = w.item(keep, "Foo", Namespace::Types, crate::DefKind::Other, V::Pub);
            let facts = TransparentFacts {
                world: &w,
                allow: |_, def| def == s_mac || def == super::KEEP_ITEM.key,
            };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            cells.run_batched(&facts, &expand_batch, &[]).expect("clean KEEP_ITEM must succeed");
            assert!(
                matches!(cells.ask(root, Namespace::Types, "Foo").expect("ask"), Some(super::Value::Found(d, _)) if d.key == kept_struct)
            );
        }
        // If `KEEP_ITEM`'s expansion somehow emitted `Slot::Rules`, inductive verification catches it.
        {
            let mut w = World::new();
            let root = w.root(1, Edition::E2021);
            let s_mac = w.rules(root, "s");
            let call = w.call(root, "s", CallShape::FnLike);
            let keep = push_keep(&mut w, call, 0);
            let _bad = w.rules(keep, "sneaky");
            let facts = TransparentFacts {
                world: &w,
                allow: |_, def| def == s_mac || def == super::KEEP_ITEM.key,
            };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            let err = cells.run_batched(&facts, &expand_batch, &[]).expect_err("KEEP_ITEM emitting Slot::Rules must fail");
            assert!(matches!(err, CellError::TextualEffectViolated { call: got, why: "slot_rules" } if got == keep), "{err}");
        }
    }

    /// Coalescing ready macro expansions across non-blocking `use` imports in `Cells::turn`:
    /// two independent modules each have a `use` import that unblocks a macro call; both calls
    /// must coalesce into ONE parallel `expand_batch` wave (`wave_sizes == &[2]`) rather than
    /// firing as two serial batch-1 waves.
    #[test]
    fn turn_coalesces_macro_calls_across_non_blocking_use_steps() {
        let heap = blaze_own::testing::heap();
        let mut w = World::new();
        let root = w.root(1, Edition::E2021);
        let defs = w.module_with(root, "defs", V::Pub, false, false);
        let m1 = w.item(defs, "m1", Namespace::Macros, crate::DefKind::Macro(crate::MacroShapes::FN_LIKE), V::Pub);
        let m2 = w.item(defs, "m2", Namespace::Macros, crate::DefKind::Macro(crate::MacroShapes::FN_LIKE), V::Pub);
        let mod_a = w.module_with(root, "a", V::Pub, false, false);
        let mod_b = w.module_with(root, "b", V::Pub, false, false);
        w.use_(mod_a, "crate::defs::m1", V::Priv);
        let call_a = w.call(mod_a, "m1", CallShape::FnLike);
        let fn_a = w.fun(call_a, "from_a", V::Pub);
        w.use_(mod_b, "crate::defs::m2", V::Priv);
        let call_b = w.call(mod_b, "m2", CallShape::FnLike);
        let fn_b = w.fun(call_b, "from_b", V::Pub);

        for backward in [false, true] {
            w.expanded.borrow_mut().clear();
            let facts = TransparentFacts { world: &w, allow: |_, _| false };
            let mut cells = Cells::load(&facts, root, heap.alloc()).expect("load");
            cells.backward = backward;
            let wave_sizes: RefCell<GuardedVec<'_, usize>> = RefCell::new(GuardedVec::new_in(heap.alloc()));
            let expand_batch = |batch: &[(ItemKey, Def)]| {
                wave_sizes.borrow_mut().push(batch.len());
                for &(c, _) in batch {
                    w.expanded.borrow_mut().insert(c);
                }
            };
            cells.run_batched(&facts, &expand_batch, &[]).expect("run_batched");
            assert_eq!(
                wave_sizes.borrow().as_slice(),
                &[2],
                "backward={backward}: both use-unblocked calls must coalesce into 1 wave"
            );
            assert!(matches!(cells.call_outcome(call_a), Some(Outcome::Called(d)) if d.key == m1));
            assert!(matches!(cells.call_outcome(call_b), Some(Outcome::Called(d)) if d.key == m2));
            assert!(matches!(cells.ask(mod_a, Namespace::Values, "from_a").expect("ask"), Some(super::Value::Found(d, _)) if d.key == fn_a));
            assert!(matches!(cells.ask(mod_b, Namespace::Values, "from_b").expect("ask"), Some(super::Value::Found(d, _)) if d.key == fn_b));
        }
    }
}
